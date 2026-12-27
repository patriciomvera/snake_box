import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2753261 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 98966650126366) (lf 57349) (lf 57349)) (lf 128104447385737) (lf 102762974726246480931749908) (lf 8389566517)) (node (node (lf 113810124955783) (lf 1966192) (lf 113810124955783) (lf 113810124955783)) (lf 12550840499) (lf 68725718605909) (lf 141303956250849)) (node (lf 87421443301523) (lf 139100905971869) (lf 12986944728738600517712) (lf 3522881)) (node (lf 86441664369572614550765582) (lf 7315497029) (lf 139104127590573) (lf 3506547))) (node (node (node (lf 11074084997) (lf 136350717116456) (lf 11074084997) (lf 11074084997)) (lf 7315365933) (lf 999917878962176198) (lf 140754200363224)) (node (lf 1812127763) (lf 99517749035156) (lf 139103322218715) (lf 3383707)) (node (lf 7896026205551422750854) (lf 105015642808479) (lf 1876069) (lf 3391829)) (node (lf 2214846489) (lf 5302181903) (lf 62129856946281) (lf 3539325))) (node (node (node (lf 13355835527) (lf 125356540198966) (lf 13355835527) (lf 13355835527)) (lf 7449485359) (lf 66526963769429) (lf 14020088513050138345532)) (node (lf 46732801122309) (lf 434201) (lf 69825498701915) (lf 3277083)) (node (lf 17044376608787) (lf 6778560517) (lf 1062975421309026468) (lf 3318163)) (node (lf 123705863954585) (lf 62128917192781) (lf 9445818464107210014928) (lf 1179664))) (node (node (node (lf 92919001325701) (lf 1753174) (lf 92919001325701) (lf 92919001325701)) (lf 3288670225) (lf 136904298930329) (lf 14093884496544365527102)) (node (lf 117108525670533) (lf 4094124061) (lf 123710025195679) (lf 3309867)) (node (lf 51131384569877) (lf 5973352517) (lf 131957033566376) (lf 3260777)) (node (lf 125906229502117) (lf 5704933395) (lf 811091) (lf 138548666662936)))) (node (node (node (node (lf 1204359) (lf 123155906297886) (lf 1204359) (lf 1204359)) (lf 1044931881915957384) (lf 972894631594852500) (lf 8523817079)) (node (node (lf 44531361898505) (lf 136355548954736) (lf 44531361898505) (lf 44531361898505)) (lf 12550824083) (lf 68725987057749) (lf 3187075)) (node (lf 100615985504407) (lf 1564735) (lf 12986944727638820388896) (lf 3424585)) (node (lf 122608365609119) (lf 14027432133) (lf 1135037413527748780) (lf 3424633))) (node (node (node (lf 13221666949) (lf 116560312827956) (lf 13221666949) (lf 13221666949)) (lf 12685025453) (lf 999917328870719638) (lf 8389615675)) (node (lf 10403111059) (lf 100617327796375) (lf 139103322218709) (lf 3178773)) (node (lf 88520954929301) (lf 860289795624386718) (lf 107598678076773038304280644) (lf 3539285)) (node (lf 6509830175) (lf 14966989007) (lf 62129856716849) (lf 3441023))) (node (node (node (lf 7305658333200028598407) (lf 138550679928886) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12819243183) (lf 8120967257) (lf 141304224522429)) (node (lf 99516071190675) (lf 991257) (lf 69825498701903) (lf 3359007)) (node (lf 10404369013426366930962) (lf 117111747289221) (lf 7584161893) (lf 3473761)) (node (lf 123705863938193) (lf 62128917192721) (lf 9445818463007429755056) (lf 85772107743256))) (node (node (node (lf 86321394720901) (lf 139652339056726) (lf 86321394720901) (lf 86321394720901)) (lf 91882494582086001678942224) (lf 6241869851) (lf 1153061709118554302)) (node (lf 7822122132367603810436) (lf 4094074909) (lf 123710025097375) (lf 3195187)) (node (lf 103914654638235) (lf 12101532535098593296392) (lf 62129722662989) (lf 3244399)) (node (lf 1368103) (lf 14295916691) (lf 2056403) (lf 98966515908636)))) (node (node (node (node (lf 1409359877) (lf 136350046027806) (lf 1409359877) (lf 1409359877)) (lf 1532077) (lf 103367511432038939215151174) (lf 7986667575)) (node (node (lf 7674638247921714299016) (lf 139654620758136) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 33538661834773) (lf 68725987057693) (lf 3293443)) (node (lf 118209782161559) (lf 8523341871) (lf 141302345474209) (lf 3195211)) (node (lf 8191210140627843104918) (lf 15906480325) (lf 1648379043718479918) (lf 3539321))) (node (node (node (lf 1543577607) (lf 1474612) (lf 1543577607) (lf 1543577607)) (lf 15906218149) (lf 66526426882133) (lf 16980599003)) (node (lf 29139004465171) (lf 100617260679318) (lf 139103322218653) (lf 3227927)) (node (lf 119307817394325) (lf 499761) (lf 107598678076773038304034852) (lf 3473751)) (node (lf 6509830173) (lf 16040845519) (lf 13577312605488242360368) (lf 85771570872336))) (node (node (node (lf 1677795333) (lf 125358553464916) (lf 1677795333) (lf 1677795333)) (lf 11745419407) (lf 136903762043093) (lf 1153060609606779068)) (node (lf 117110136283283) (lf 12685107379) (lf 52232909938719) (lf 3195173)) (node (lf 102814874558611) (lf 1630279) (lf 8121098345) (lf 3228003)) (node (lf 55528894341157) (lf 132506252353741) (lf 958547) (lf 100065759117336))) (node (node (node (lf 918828892453707908) (lf 136354475212896) (lf 918828892453707908) (lf 918828892453707908)) (lf 97318390276241) (lf 14832853147) (lf 141304359002361)) (node (lf 47832447000599) (lf 8389107741) (lf 140202699579599) (lf 3522869)) (node (lf 8117288054694580748428) (lf 1695949) (lf 68726792429613) (lf 3342703)) (node (lf 100617059360903) (lf 1744981) (lf 1728691) (lf 123155772080156)))) (node (node (node (node (lf 2483200005) (lf 100066832859176) (lf 2483200005) (lf 2483200005)) (lf 3288703013) (lf 103367511432038939215052822) (lf 140754200363224)) (node (lf 1204243) (lf 93091568025196665124454420) (lf 68725718491165) (lf 3416479)) (node (lf 100615985488007) (lf 69823216672799) (lf 9445746397715736690848) (lf 3342667)) (node (lf 1318945) (lf 5436465223) (lf 132507191861423) (lf 3391869))) (node (node (node (lf 10134560903) (lf 139650057355316) (lf 10134560903) (lf 10134560903)) (lf 8707709976289488437388) (lf 53332287348761) (lf 68726792364093)) (node (lf 46732801155093) (lf 450585) (lf 8265136760400524181660) (lf 3408153)) (node (lf 972865490711134356) (lf 5704884293) (lf 128108474179749) (lf 3440987)) (node (lf 88521357631641) (lf 7583965263) (lf 132507057856721) (lf 116557896908816))) (node (node (node (lf 92918464454791) (lf 138552693194836) (lf 92918464454791) (lf 92918464454791)) (lf 16040452239) (lf 136903762043033) (lf 69827243663455)) (node (lf 99516071190661) (lf 16845889723) (lf 69825364418591) (lf 3162411)) (node (lf 1286173) (lf 14362984647) (lf 132506789388457) (lf 3424613)) (node (lf 125905692598437) (lf 1080978823360118928) (lf 974899) (lf 125354526933016))) (node (node (node (lf 87420906365063) (lf 131956697071716) (lf 87420906365063) (lf 87420906365063)) (lf 1080961229026328720) (lf 1810525) (lf 141304358969569)) (node (lf 47832447049751) (lf 139100906021045) (lf 9371954918371161194702) (lf 3408193)) (node (lf 1302559) (lf 5436448837) (lf 139104396091621) (lf 3457393)) (node (lf 3288670245) (lf 102762974726248130400632900) (lf 8121131093) (lf 136349911810076))))) (node (node (node (node (node (lf 141838207991812) (lf 100066161770526) (lf 141838207991812) (lf 141838207991812)) (lf 792726454291169416) (lf 102762974726248130400518164) (lf 7852564565)) (node (node (lf 113811198828687) (lf 2031736) (lf 113811198828687) (lf 113811198828687)) (lf 12148170899) (lf 51133398294557) (lf 1157564759124345056)) (node (lf 100615582834835) (lf 139100905906333) (lf 12986944728738600517664) (lf 3547567)) (node (lf 88521357615255) (lf 7315628109) (lf 139104127393965) (lf 3252619))) (node (node (node (lf 13221568645) (lf 138549740404776) (lf 13221568645) (lf 13221568645)) (lf 7315234829) (lf 999917878962176150) (lf 2056315)) (node (lf 10134659219) (lf 103366241058964) (lf 123709890977949) (lf 3178765)) (node (lf 1253401) (lf 140200551833775) (lf 59930162520101) (lf 3424597)) (node (lf 53328528793625) (lf 7449731087) (lf 62129856946257) (lf 3359103))) (node (node (node (lf 11208417415) (lf 1490998) (lf 11208417415) (lf 11208417415)) (lf 7449600047) (lf 53332287332377) (lf 114852565098911132447113276)) (node (lf 83417800140907063963435012) (lf 991285) (lf 53332690001999) (lf 3293467)) (node (lf 32437673631771) (lf 55531042086981) (lf 1062977070777794724) (lf 3375457)) (node (lf 123705863954577) (lf 7584096337) (lf 8892402629997261095088) (lf 131951059927056))) (node (node (node (lf 92919001391241) (lf 131955757547606) (lf 92919001391241) (lf 92919001391241)) (lf 7583703081) (lf 1117015867454570708) (lf 14093884494345342271550)) (node (lf 117110136348821) (lf 8389107771) (lf 123710025162959) (lf 3326251)) (node (lf 85837127663781805736280084) (lf 12101532535098593296452) (lf 136355080077480) (lf 3178861)) (node (lf 125906229436549) (lf 5839151123) (lf 811059) (lf 139648178307096)))) (node (node (node (node (lf 9798992004) (lf 125354929586206) (lf 9798992004) (lf 9798992004)) (lf 1044931881915941000) (lf 990909030104334484) (lf 8121147479)) (node (node (lf 82209907429036952849072140) (lf 138554572243056) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 837769598330101906) (lf 53332555767837) (lf 3195139)) (node (lf 118208171548823) (lf 8523341883) (lf 141302345490653) (lf 3457353)) (node (lf 87421577519247) (lf 14832771277) (lf 1957999) (lf 3449251))) (node (node (node (lf 13221798021) (lf 117659824472116) (lf 13221798021) (lf 13221798021)) (lf 15906250925) (lf 1777753) (lf 8523833435)) (node (lf 14161207443) (lf 105015642742935) (lf 123709890928797) (lf 3227925)) (node (lf 119307280507029) (lf 1144019321196232862) (lf 107598678076773038304280612) (lf 3359063)) (node (lf 2214830105) (lf 14027448463) (lf 62129722499121) (lf 3506559))) (node (node (node (lf 1122313) (lf 139650191573046) (lf 1122313) (lf 1122313)) (lf 11879702671) (lf 6510288921) (lf 139104127525053)) (node (lf 117108257235091) (lf 11511308763640348606488) (lf 53332689936415) (lf 3408159)) (node (lf 87421711769747) (lf 125908377182341) (lf 8121032805) (lf 3490145)) (node (lf 123705863905425) (lf 132506252353743) (lf 974965) (lf 86871619387416))) (node (node (node (lf 95118293082253) (lf 125359358771296) (lf 95118293082253) (lf 95118293082253)) (lf 97318524493969) (lf 6376087579) (lf 1153061709118423230)) (node (lf 1237015) (lf 8389107765) (lf 140202833862815) (lf 3391797)) (node (lf 103914386186381) (lf 12101532535098593280008) (lf 62129722662957) (lf 3260783)) (node (lf 100617059377319) (lf 14698602707) (lf 2056371) (lf 100066027552796)))) (node (node (node (node (lf 2483101701) (lf 138549069316126) (lf 2483101701) (lf 2483101701)) (lf 1532079) (lf 103366625961301253300994070) (lf 2039929)) (node (node (lf 7674638256168252850316) (lf 139654889193596) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 4094074917) (lf 68725718556749) (lf 3318163)) (node (lf 100615985488019) (lf 8523341855) (lf 141302345441489) (lf 3244363)) (node (lf 8191210140627843104910) (lf 13758931085) (lf 1648386740299874350) (lf 3187075))) (node (node (node (lf 4764803079) (lf 131953475846196) (lf 4764803079) (lf 4764803079)) (lf 12684992653) (lf 48934106603545) (lf 16980598971)) (node (lf 46731190509587) (lf 104465886920854) (lf 139103053717709) (lf 3277079)) (node (lf 119307280490633) (lf 499745) (lf 128108474425509) (lf 3490135)) (node (lf 2214797329) (lf 16040714383) (lf 13577312604388730732592) (lf 86871082516496))) (node (node (node (lf 1677860873) (lf 1736788) (lf 1677860873) (lf 1677860873)) (lf 16040452263) (lf 119311441764505) (lf 1139548160517701820)) (node (lf 86321931657349) (lf 12685107355) (lf 69825364451359) (lf 3309861)) (node (lf 837756402579759250) (lf 5839118407) (lf 7584161833) (lf 3309923)) (node (lf 55528894275589) (lf 123709085556881) (lf 1007735) (lf 116558433779736))) (node (node (node (lf 25840603766799) (lf 138553498501216) (lf 25840603766799) (lf 25840603766799)) (lf 132503030833321) (lf 14967070931) (lf 141304359002353)) (node (lf 47830836371475) (lf 68723570810925) (lf 122609976598687) (lf 3227961)) (node (lf 8117414157133615939732) (lf 1794253) (lf 13429734148748914294828) (lf 3375473)) (node (lf 95668787273862) (lf 51133264076821) (lf 137454121795762) (lf 125354795368476)))) (node (node (node (node (lf 4630683653) (lf 116559507521576) (lf 4630683653) (lf 4630683653)) (lf 3288702989) (lf 103367511432038389123694614) (lf 17181909224)) (node (lf 1543675923) (lf 103915996881045) (lf 105181121531399715726917660) (lf 3449251)) (node (lf 118209782210711) (lf 105015911309471) (lf 9445746396616225063072) (lf 3391821)) (node (lf 18144022470673) (lf 6376005711) (lf 131957436039342) (lf 3416479))) (node (node (node (lf 11208302727) (lf 116560447045686) (lf 11208302727) (lf 11208302727)) (lf 1433647) (lf 8120901719) (lf 14020088513050675347548)) (node (lf 29139004465157) (lf 991287) (lf 9298167940976811278492) (lf 3522841)) (node (lf 972861642219094152) (lf 6778626117) (lf 130307497435301) (lf 3490139)) (node (lf 88521357631633) (lf 62128917192783) (lf 141303419347121) (lf 117657408552976))) (node (node (node (lf 92919001325703) (lf 139652204838996) (lf 92919001325703) (lf 92919001325703)) (lf 1450033) (lf 136904298930389) (lf 14093884496544902529118)) (node (lf 117108257235077) (lf 9224227824150620029082) (lf 69825364353055) (lf 3195179)) (node (lf 15944730714125) (lf 13826056326) (lf 136904835899561) (lf 3457381)) (node (lf 99517145063557) (lf 1728595) (lf 1007715) (lf 1245208))) (node (node (node (lf 113809185431687) (lf 136354743648356) (lf 113809185431687) (lf 113809185431687)) (lf 3691405331) (lf 53332555817045) (lf 141304224751857)) (node (lf 47832446984199) (lf 139100906021021) (lf 8265145767599913156766) (lf 3440961)) (node (lf 52228882915351) (lf 6241787981) (lf 132507057823917) (lf 3482023)) (node (lf 89464347790445215167578120) (lf 102762089264516544363790356) (lf 8121131061) (lf 138548935098396))))) (node (node (node (node (node (lf 1106053) (lf 116558836432926) (lf 1106053) (lf 1106053)) (lf 1044931881915957412) (lf 990910679573217476) (lf 7852564533)) (node (node (lf 927837190414786694) (lf 2064508) (lf 927837190414786694) (lf 927837190414786694)) (lf 12550856883) (lf 68725718605853) (lf 1157564758855909600)) (node (lf 118207768879251) (lf 851282596235411612) (lf 12986944728738600452128) (lf 3375433)) (node (lf 105014166282391) (lf 7315496973) (lf 1080994217999302828) (lf 3375481))) (node (node (node (lf 11074117765) (lf 139649252048936) (lf 11074117765) (lf 11074117765)) (lf 90673421238059478307602444) (lf 972895731106496662) (lf 8523849851)) (node (lf 10403094675) (lf 1499191) (lf 139103053766869) (lf 3326223)) (node (lf 18143619768341) (lf 140200551833759) (lf 55531981545509) (lf 3473749)) (node (lf 2214846481) (lf 100949364644900102929432590) (lf 62129856946225) (lf 3383707))) (node (node (node (lf 13355901063) (lf 131953610063926) (lf 13355901063) (lf 13355901063)) (lf 7449468943) (lf 8120901717) (lf 14020088509751603462204)) (node (lf 83418980732527781374738436) (lf 335897) (lf 69825498701911) (lf 3326235)) (node (lf 50029859676187) (lf 55531042021381) (lf 1908841) (lf 3408225)) (node (lf 88521223381137) (lf 6510223377) (lf 9445818464107209818288) (lf 136349106503696))) (node (node (node (lf 42333143965709) (lf 136353804124246) (lf 42333143965709) (lf 42333143965709)) (lf 62125695639569) (lf 1008925627905638552) (lf 141304358756543)) (node (lf 117110136283269) (lf 68723570860085) (lf 140202833862871) (lf 3391789)) (node (lf 85837127663781805736230924) (lf 12101460473105837752328) (lf 1941613) (lf 3309933)) (node (lf 1026915284316102788) (lf 14430150867) (lf 111830139851395718072385586) (lf 86871887822876)))) (node (node (node (node (lf 1089541) (lf 1294366) (lf 1089541) (lf 1089541)) (lf 163831125229612) (lf 990910679573102740) (lf 8523800663)) (node (node (lf 6493974569610265067656) (lf 139654083887216) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1482805) (lf 68725987057741) (lf 3227907)) (node (lf 100615582834823) (lf 4228309023) (lf 123710025113761) (lf 3490121)) (node (lf 7010483411371519295630) (lf 15906513101) (lf 69826572574799) (lf 3473785))) (node (node (node (lf 7231862348606289805445) (lf 123157382692916) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12684992677) (lf 53332287348821) (lf 8523833403)) (node (lf 7748434236364146507923) (lf 104465887019174) (lf 139103322218701) (lf 3326229)) (node (lf 119307817394327) (lf 4228358177) (lf 107598678058756990325784612) (lf 3408215)) (node (lf 53328528777241) (lf 14966972615) (lf 13577312605488510992464) (lf 3539327))) (node (node (node (lf 1140924423) (lf 117661971955796) (lf 1140924423) (lf 1140924423)) (lf 16040468655) (lf 8120901657) (lf 1153060609606910172)) (node (lf 99516339626131) (lf 4228358203) (lf 69825498701855) (lf 3440927)) (node (lf 102815008792731) (lf 116561924366468) (lf 66527500738601) (lf 3514795)) (node (lf 1008894837821505680) (lf 123709085573265) (lf 1007733) (lf 92369177608216))) (node (node (node (lf 112710479126669) (lf 1835104) (lf 112710479126669) (lf 112710479126669)) (lf 132503030849705) (lf 104576584825608357357961242) (lf 1153061708313116862)) (node (lf 47830433718291) (lf 4094009373) (lf 140202699612375) (lf 3473717)) (node (lf 121508719763613) (lf 745549) (lf 68727060930605) (lf 3285391)) (node (lf 96218610196615) (lf 14430134419) (lf 1859795) (lf 116558702215196)))) (node (node (node (node (lf 4630585349) (lf 139648580960286) (lf 4630585349) (lf 4630585349)) (lf 12483674284) (lf 103367511432038939215151126) (lf 13872496543863466164312)) (node (lf 7674638256168252850312) (lf 4094074901) (lf 51132995575837) (lf 3326211)) (node (lf 118208171532435) (lf 69823216705567) (lf 9445746397716005191888) (lf 3260747)) (node (lf 8191210140627843072142) (lf 15906611405) (lf 140203907735759) (lf 3219847))) (node (node (node (lf 1543626759) (lf 136351522422836) (lf 1543626759) (lf 1543626759)) (lf 15906349229) (lf 6510288983) (lf 17114816699)) (node (lf 46732801122323) (lf 450613) (lf 139103053717661) (lf 3293463)) (node (lf 720660063086346376) (lf 1441185969645944864) (lf 130307766132933) (lf 3539287)) (node (lf 6509830169) (lf 1712209) (lf 132507192107241) (lf 98965710602256))) (node (node (node (lf 2751602697) (lf 131955623329876) (lf 2751602697) (lf 2751602697)) (lf 12819226767) (lf 136904298930391) (lf 1153060608667254972)) (node (lf 99516339658901) (lf 16845873339) (lf 69825364418639) (lf 3326245)) (node (lf 981886983818403986) (lf 5839052807) (lf 13282196226605860028456) (lf 3342691)) (node (lf 10773132750418941878276) (lf 132506252353681) (lf 974947) (lf 117657945423896))) (node (node (node (lf 43432789811215) (lf 139653010145376) (lf 43432789811215) (lf 43432789811215)) (lf 132503030800529) (lf 14967070875) (lf 141304359002337)) (node (lf 47832446984211) (lf 68723570810909) (lf 140202699579551) (lf 3350935)) (node (lf 8117414157133615939724) (lf 1794255) (lf 13429788193594314162220) (lf 3408241)) (node (lf 100067236438150) (lf 48933972254741) (lf 8389599349) (lf 1277980)))) (node (node (node (node (lf 9463472261) (lf 123156577386536) (lf 9463472261) (lf 9463472261)) (lf 7315267629) (lf 119311441748119) (lf 17181909208)) (node (lf 1812111379) (lf 103366241173668) (lf 105181121517887267174711324) (lf 3482023)) (node (lf 118209782145159) (lf 140200551866551) (lf 23757357155) (lf 3359055)) (node (lf 2214846493) (lf 7449747535) (lf 139654017433774) (lf 3441021))) (node (node (node (lf 13355786375) (lf 117659958689846) (lf 13355786375) (lf 13355786375)) (lf 4228259887) (lf 5973401625) (lf 14020088513050675347516)) (node (lf 46731190509573) (lf 8120623129) (lf 1826911) (lf 3162395)) (node (lf 972865490711134344) (lf 6778691653) (lf 1062977070778040484) (lf 3178845)) (node (lf 123705863954589) (lf 53331750412305) (lf 132507057660081) (lf 123154966773776))) (node (node (node (lf 84122371432581) (lf 123159664394326) (lf 84122371432581) (lf 84122371432581)) (lf 7583703087) (lf 123709622493337) (lf 14093884496544902529086)) (node (lf 117110136316053) (lf 1548349) (lf 123710025195735) (lf 3244331)) (node (lf 33537051025429) (lf 5436399685) (lf 136905372803241) (lf 3506533)) (node (lf 125906229469349) (lf 5839167571) (lf 1007699) (lf 131951596797976))) (node (node (node (lf 96217938927759) (lf 138553766936676) (lf 96217938927759) (lf 96217938927759)) (lf 11289668611578937106450) (lf 68725987057755) (lf 141304224751841)) (node (lf 84022336846697872777953286) (lf 103915996946589) (lf 9371954918371161129118) (lf 3473729)) (node (lf 86441664369572614550798358) (lf 7315529805) (lf 139104396091597) (lf 3359091)) (node (lf 128104447402149) (lf 102762974726248130400632852) (lf 8389566565) (lf 139648446742556))))) (node (node (node (node (node (lf 1204357) (lf 117658348077086) (lf 1204357) (lf 1204357)) (lf 1044928033423917192) (lf 990910679573217428) (lf 7852433461)) (node (node (lf 927837191354310790) (lf 2080894) (lf 927837191354310790) (lf 927837191354310790)) (lf 12282388627) (lf 53332555767885) (lf 3162371)) (node (lf 87421443301511) (lf 1135011022429847708) (lf 12986944728738332016672) (lf 3408201)) (node (lf 122606352326807) (lf 100344827939109294114897932) (lf 1135039063399170220) (lf 3408249))) (node (node (node (lf 11074183301) (lf 100067638165556) (lf 11074183301) (lf 11074183301)) (lf 11879686309) (lf 999917878962077846) (lf 8389615707)) (node (lf 14161191059) (lf 34638307680279) (lf 139103053766813) (lf 3522833)) (node (lf 84628054144109948558278664) (lf 140200551768223) (lf 59930162274341) (lf 3490133)) (node (lf 53328528793617) (lf 14027448519) (lf 62129856913457) (lf 3408255))) (node (node (node (lf 13356032135) (lf 136351656640566) (lf 13356032135) (lf 13356032135)) (lf 11879702695) (lf 5973385241) (lf 141304224653501)) (node (lf 86321931657363) (lf 991273) (lf 53332690001951) (lf 3522845)) (node (lf 10404224882845128286226) (lf 125908377247941) (lf 66528037642341) (lf 3440993)) (node (lf 123705863938201) (lf 7583965201) (lf 9445818464106941382832) (lf 139647641436176))) (node (node (node (lf 9887797121270329483268) (lf 138552827412566) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7583703057) (lf 8255152219) (lf 1153061709118554334)) (node (lf 6641530511650192507012) (lf 4094074925) (lf 123710025162911) (lf 3211569)) (node (lf 88521223397525) (lf 12101532535097922191368) (lf 68727060930661) (lf 3211631)) (node (lf 1026919682631049348) (lf 14698586323) (lf 2056419) (lf 92369446043676)))) (node (node (node (node (lf 872488965) (lf 131951999451166) (lf 872488965) (lf 872488965)) (lf 1433773) (lf 1761367) (lf 8523800631)) (node (node (lf 7674566190327676371080) (lf 138555109113976) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3557187621) (lf 53332555702301) (lf 3252619)) (node (lf 118207768879239) (lf 8523341879) (lf 141302345490593) (lf 3162443)) (node (lf 8191075032088930599054) (lf 14832738501) (lf 69826572574767) (lf 3506553))) (node (node (node (lf 1105927) (lf 125356405981236) (lf 1105927) (lf 1105927)) (lf 11611185293) (lf 5973401685) (lf 17114833147)) (node (lf 1220629) (lf 104465887019158) (lf 123709890863261) (lf 3211543)) (node (lf 119307280507017) (lf 516129) (lf 107598678076771388835266596) (lf 3424599)) (node (lf 2214830097) (lf 16040714439) (lf 13577312605488510992432) (lf 83572547584016))) (node (node (node (lf 1677795335) (lf 123159530176596) (lf 1677795335) (lf 1677795335)) (lf 12819226791) (lf 123709622509781) (lf 1153060609606910140)) (node (lf 117108525670547) (lf 12819341499) (lf 69825364451415) (lf 3522847)) (node (lf 120407194837147) (lf 125358017388676) (lf 7047258153) (lf 3539297)) (node (lf 1351717) (lf 132505178595473) (lf 958563) (lf 98966247473176))) (node (node (node (lf 918828891648401540) (lf 131956428636256) (lf 918828891648401540) (lf 918828891648401540)) (lf 132503030849681) (lf 14967087323) (lf 1148555359906676926)) (node (lf 47830836387863) (lf 8389107757) (lf 122610245099679) (lf 3506485)) (node (lf 6936696433977169445004) (lf 181425459019852) (lf 68726792429645) (lf 3309935)) (node (lf 100616656707719) (lf 981902380739747986) (lf 1859763) (lf 117658213859356)))) (node (node (node (node (lf 1409392645) (lf 98967321215016) (lf 1409392645) (lf 1409392645)) (lf 1417261) (lf 103367511405016791359471638) (lf 141303956185305)) (node (lf 7674638256168252833928) (lf 3557072917) (lf 68725718556701) (lf 3350935)) (node (lf 118209782145171) (lf 69823216672815) (lf 9445746397716005191840) (lf 3293515)) (node (lf 8191210140077751713934) (lf 15906480269) (lf 140203907735727) (lf 3375485))) (node (node (node (lf 4764917767) (lf 138550545711156) (lf 4764917767) (lf 4764917767)) (lf 15906218125) (lf 66526963769431) (lf 2072701)) (node (lf 46731190542357) (lf 450601) (lf 139103053652125) (lf 3326231)) (node (lf 7969714099905612644488) (lf 1613893) (lf 130307766132901) (lf 3391835)) (node (lf 6509830161) (lf 6510223439) (lf 141303419347177) (lf 100065222246416))) (node (node (node (lf 84122371432583) (lf 136353669906516) (lf 84122371432583) (lf 84122371432583)) (lf 16040583343) (lf 123709622509721) (lf 2089087)) (node (lf 117108525703317) (lf 12819325083) (lf 52232641437727) (lf 3375401)) (node (lf 981886983952621714) (lf 118211393151111) (lf 136905372803301) (lf 3391845)) (node (lf 99517413531813) (lf 1080987069898670284) (lf 974931) (lf 123155503644696))) (node (node (node (lf 9961593105863934074886) (lf 1867876) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1080961229026328744) (lf 9224371956933029675162) (lf 141304358969585)) (node (lf 47830836371463) (lf 103916399665309) (lf 140202699514015) (lf 3375425)) (node (lf 8117414157133615890572) (lf 14631420108) (lf 13429788191944442740780) (lf 3441009)) (node (lf 1384489) (lf 51132995510293) (lf 8121131109) (lf 131951865233436)))) (node (node (node (node (lf 10000343173) (lf 1376296) (lf 10000343173) (lf 10000343173)) (lf 7315234853) (lf 122610110881943) (lf 16712007896)) (node (lf 3422724115) (lf 103366241173652) (lf 123709890978005) (lf 3547567)) (node (lf 7895918115861830975622) (lf 140200551866527) (lf 1868003) (lf 3375445)) (node (lf 53328528793629) (lf 7449731143) (lf 1974385) (lf 3506557))) (node (node (node (lf 11208351879) (lf 123157516910646) (lf 11208351879) (lf 11208351879)) (lf 3288719375) (lf 6510288981) (lf 14020088513050675216444)) (node (lf 46732801187861) (lf 434217) (lf 53332690034775) (lf 3244315)) (node (lf 972865490711117960) (lf 5704818693) (lf 1044961022799544484) (lf 3277149)) (node (lf 88521357598865) (lf 6510223437) (lf 141303419314385) (lf 125353990062096))) (node (node (node (lf 92918464454789) (lf 125358687682646) (lf 92918464454789) (lf 92918464454789)) (lf 7583703085) (lf 136903762026649) (lf 14093884496544902398014)) (node (lf 99516339626117) (lf 4094124085) (lf 140202833862875) (lf 3260715)) (node (lf 51129237069845) (lf 7047012421) (lf 136355549880548) (lf 3539301)) (node (lf 99517413499013) (lf 6107603027) (lf 1007667) (lf 136349643374616))) (node (node (node (lf 113810124972175) (lf 139653278580836) (lf 113810124972175) (lf 113810124972175)) (lf 12282405043) (lf 53332555816989) (lf 141304224686305)) (node (lf 84023517546404981246148614) (lf 139100905971885) (lf 1843297) (lf 3506497)) (node (lf 86441664369572614550798350) (lf 6241755205) (lf 139104396091565) (lf 3391859)) (node (lf 128104447402121) (lf 102762974708232082422267924) (lf 8389566549) (lf 92369580261406))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22564268437109d 0x2254220843110b9 0x15c02e800a912b 0x77c17e82a2912f) (w 0x9fc15741df81be 0x37c0ed82a29133 0x2276312865e9137 0x105244fc60f0632)) (q (w 0x17741fc48a187ba 0x1e7439288a38c76 0x1d643ad869b0d3a 0x159c19e85490a62) (w 0x175c2ee865e8d3b 0x229e3cd8756914b 0x104e20c85d70825 0x1c1420cc7a50e55))) (q (q (w 0x22ae3cd87989153 0x22be31d88ad8e8a 0x96404248b18a06 0x1c403d80909167) (w 0xa41a7407b86ee 0x193420284070af2 0x54a45ac3e70c62 0x55a052c167014a)) (q (w 0x59e0b8817705a6 0x22de32685e9080d 0xff245cc62f0c99 0x2a45dc3dd085e) (w 0x22fe06488bd81b2 0x1e5c460c7a50f45 0x136431f865f1187 0x2a462c6250c1a)))) (q (q (q (w 0x1dd2463c101020e 0x19c445c48c99156 0x23360e0813c9197 0x233e3d187a50f09) (w 0x1c7a468c0dd080d 0x1c42469c72b0f4a 0x18bc32847118f2a 0x235e3d2874291ab)) (q (w 0x236e28388d98f46 0x1df6350877d0bc9 0x194246ec4370a0d 0x237e33a862f05fe) (w 0x1872470c3250565 0x178429648e38cee 0x239e19282ae91cb 0x1d14474c79b0e41))) (q (q (w 0x23b647387e291d7 0x104446bc8d70e55 0x1d2e3a6874a91df 0x23c619a85070dfe) (w 0x1c8a476c8ed0fa1 0x177432d48f38f16 0x18bc32748f58822 0x23e60eb821491ef)) (q (w 0x235247dc30f0cbd 0x1abc07e48fd8cea 0x1fa406e87ec91ff 0x240e0dc818e9203) (w 0x194a482c3970ca5 0x20ea483c4790aca 0x215a484c82701ba 0x14b2485c83501ba))))) (q (q (q (q (w 0x1a4c35a490d8bb6 0x1ad62f5864e8d27 0x243e41c80dd10b5 0x244641980dd10a9) (w 0xdbc37087410e2d 0x7bc1584913841a 0x245e141829e922b 0x344005491981a2)) (q (w 0xe841d188f49237 0x23d60eb82a28743 0xfee1fd85d10805 0x1b8e10686970dc5) (w 0xaca48ec3e5080d 0x1d14284491f83de 0x248e0f780489243 0x4da492c3010ca1))) (q (q (w 0x1e0c35841378372 0x35406b88288d63 0x12d420348299202 0x249e13f829e9203) (w 0x85235bc6970d6d 0x1e6c3754929844e 0x24ae2be86548dd7 0x24b63ad877b0e49)) (q (w 0x24c6296892f87fe 0xa7a499c8eb0a11 0x7ac15949358602 0xc7618e8214926f) (w 0x1c9a201c9330805 0x19c430d47278e9a 0x71c0dc88089273 0x24f63c587889277)))) (q (q (q (w 0x109a49fc8e90f0d 0x18ac32f494189ce 0x25162f882b09287 0x14524a3c63108ed) (w 0x1b841064949895a 0x252e25889248dc3 0x10524a6c93f0c29 0x414005494f914a)) (q (w 0x9fc49a4951821e 0x254e081800a926b 0x255e4258955821a 0x246a4acc78b0f39) (w 0x124431f491b81ca 0x257621f885892b7 0x23ea4afc5d30c7d 0x2586312860f1186))) (q (q (w 0x1f4a4b1c8c30c79 0x10fc40d4965887e 0x259e057813a9037 0x161a4b4c0d3027d) (w 0x10ac30f496b8722 0x11d623a84f892db 0x1d9a27cc1a90f95 0x1c462c8836f0e22)) (q (w 0x1ea44b7c78b0e5d 0x1c263c5870892e3 0x141c1b489738e8e 0x199e317866692eb) (w 0x1b744bbc7830d19 0x8c410549798006 0x8522c3c5870456 0x1924205497b85fe)))))) (q (q (q (q (q (w 0x25f615082a30be2 0xa7c4bdc2f912f5 0xc4bb871292ff 0x22bc280497786de) (w 0x1a643cc863e915f 0x260e456863e9303 0x23e415049858a12 0x26262ed852a930f)) (q (w 0x10424c5c27f0541 0x1c1a4c6c60d098a 0x187a4c7c7210f36 0x129c23b499188ca) (w 0xad43e844a7829e 0xbec18182149327 0x265646c865e85f7 0x265e18984cd0a0e))) (q (q (w 0x1c3a34ac6970d29 0x1a5e1b786a30f26 0x14fc11585bb12d5 0x1a8e0ee853d0416) (w 0xfe44ccc5e10a51 0x1d5e34c87210eae 0xa7c18d822d0429 0x266e13f88990542)) (q (w 0x1cca4cec4190f2d 0x33448b47338e9a 0x267e0668934922f 0x24d24d0c2850429) (w 0xcb444e49a381be 0x1e5c3d485030c7e 0x1cbc350869b0e86 0xf7430684110e56)))) (q (q (q (w 0xcb624485ff0c4a 0xff2350c6250c75 0x2696303848b017e 0x140a4d3c8ad0a11) (w 0x23ac28148ef91de 0x26ae1e185089353 0x140a4d6c9830a05 0x18d410a49af91ae)) (q (w 0x15b62b6863c9363 0x1aea386c74d0e19 0xf2428346bb8d3e 0x26d619e83f89367) (w 0x1e724dbc0b70fd1 0x17741fe49b991e6 0x1a3400149bb8c7e 0x1c8c1fe468d8d1e))) (q (q (w 0x1314196468f8d36 0x1a6e19e8840865b 0xa72391c3810c75 0xa0c00549bd84fe) (w 0x1a7e34f86f0937f 0x26f2378c9790419 0x25cc284497983c2 0x1b7636e820c9383)) (q (w 0x14a24e1c9b907f9 0x153c43c49c58bb6 0x1c4e389836e938f 0x272617e82f70429) (w 0x261e2f582d5130d 0xfe44e5c5dd0c7d 0x1a6634c87210f32 0x1d243bcc77b0ef1))))) (q (q (q (q (w 0x273628485b30f33 0x14b44e7c1cf0545 0x15241b149d18bc2 0x19c443f49d3867a) (w 0x19dc44549d590fa 0x19ec44649d78ce2 0x100a4ebc9d71126 0x9c14f49d98916)) (q (w 0x2776116829e93b7 0x1c2a4efc67b0c35 0x2e44db470b8ef6 0x278649983fa936f) (w 0x197a4f1c5810a79 0x23a435c45df8bbe 0x1a24343800293cb 0x1a2605585f28d0f))) (q (q (w 0x26324f2c9e507f9 0x19a24d7c4c5135e 0xf744c649e78c5e 0x27ae24587ea93d3) (w 0x187a4bfc27f12fd 0xac00549ed88a2 0x27c6192866e93df 0x24a4f9c4bd0845)) (q (w 0x1e4c35e49f580d6 0x104c46b85068d7b 0xfa414385f293ef 0x27ee0a580ac93f3) (w 0x187a4fec4590c3d 0x19ec2e349ff88be 0x280615a884a8b8f 0x2692501c2b51091)))) (q (q (q (w 0x28161ee848b1266 0x197a503c1bf0279 0x67c4d64a098626 0x18ea505c60105ea) (w 0xf942114a0d8ace 0x28463a289aa941f 0x212509c2510119 0x99c19a408584a2)) (q (w 0x285e15a8844942b 0xc1a50cc79f1419 0x189447d422d845a 0x187a50dc60d098a) (w 0x26e41fc4a1d88c2 0x102250fc33d0c8a 0x13645044a2187ca 0x288e08482ae9413))) (q (q (w 0x1872043c251010d 0x89c14e4a2588aa 0x289e115864f0bd6 0x252041c0830325) (w 0x125c1fe4a2980fa 0x50c0a289129457 0x28be22d861c945b 0x28c610782110655)) (q (w 0x28ce0038005023d 0x1d624c7c98f06d5 0x14c431e8a3592b2 0x9fc4ed89bc946f) (w 0xcf447283fe93b7 0x45c0054a398c06 0x228446983fc9477 0x27964f2812691a7))))))) (q (q (q (q (q (q (w 0x18fa51ec60307fd 0x18944e1c4971386 0x290605b8a3f8bfe 0x290e02280470561) (w 0x4f23bbc78b0eed 0x841504a458076 0x227a523c0d9027e 0x26e43214a4989b2)) (q (w 0x1d62200c4011497 0x24b429447598f16 0x293e2b2864e949b 0x14661e584e30a31) (w 0xabc123810d03e5 0x1cc5164a51855a 0x28b62b3863c80e7 0x28de19e8567146d))) (q (q (w 0x219c44984d91025 0x14c451a864294a7 0x7a407582b08c87 0x1b5c39781fb082a) (w 0x1e8c3d487a50f16 0x7ee3bd875a83d3 0xa8414f82cf0459 0x1b5e06a82a2845b)) (q (w 0x4f409c80c9112d 0x17ac14f475b8396 0xffc23c80af0ca2 0x293c298477b87f2) (w 0xa8c14f81cf0bd6 0x18fc4ac87888f47 0x17d431288978c2a 0x293e20c878492b3)))) (q (q (q (w 0x1052467c8cf0c29 0xf7452ac615149e 0x53416d4a578862 0x296e4b888a094b3) (w 0x233e30488cf1139 0x2a227c44f141d 0x109c0538a0f9486 0xcdc2964a5d8846)) (q (w 0x7c01082a294bf 0x273e05789ce94c3 0x24fe30a893f07f9 0x2182531c5790c9d) (w 0x24a2532c85307ba 0x296c52449298492 0x292630880f909b2 0x102252bc60b14ad))) (q (q (w 0x23242d94a5b81ba 0x17bc14e48c98c76 0x29a61e3836a94cf 0x296a535c5ef0541) (w 0x1a540014a6d87ca 0x29be2178a488d2b 0x4445298a5710cd 0x1f1a538c0eb0212)) (q (w 0x252132c88d04ca 0x18345044a7380f2 0x29de167832a94eb 0xc72462c3131189) (w 0x84c183431d8646 0x78e0f182a094f3 0x5f253dca4712a9 0x1b341ff83f902be))))) (q (q (q (q (w 0x1cbc3d2878b0e3e 0x10bc19e84150e56 0xab2366c60307ba 0xc8c334872b84a6) (w 0x93c158472f8c5e 0x8543c5c27f1132 0x1e2c53b4a7d8c66 0x25345154a7f9132)) (q (w 0x2a062fc83dd0862 0x1e224eec9dd0541 0xb1c44147778eee 0xa7a541c61d0f13) (w 0x9fc09c81c114fe 0xec287813c950b 0x297606c88bf14ba 0xc72540c60b1501))) (q (q (w 0x22ea543c89913ba 0xcd437c879b0e42 0x9fc52e82b08e43 0x9843e148bb8222) (w 0x1540f4426184c6 0x1ec426c8a75085e 0x7cc15640558fca 0x71c1838213059e)) (q (w 0x2774086867d03ee 0x9fc53d827f053e 0x125c2ff88c483d3 0x22fc0f44a5d85e2) (w 0x7a63c48a83021a 0x154178842f147d 0x214c31282610c1a 0x14cc2f983db110a)))) (q (q (q (w 0xa740f282d9039e 0x233453f8a310656 0x151445f875b0076 0x1e2c13f82b10c3e) (w 0x36406a80af1132 0x1560fb8a8501ba 0x17fc17884970e41 0x224c48787fd035e)) (q (w 0x1d6c02a87c704ca 0x2a1418480af01aa 0x19e414681e91132 0x1e2454186810cfa) (w 0x2a1445d886080ab 0x1e2433c805503d2 0xadc42340559506 0xadc42141e9858e))) (q (q (w 0x4fa02ac05504c3 0x1c0c38042658a22 0x1eb4380c3350a67 0x1d6e18983348e43) (w 0x65245dc3090559 0x243e19082b304a2 0x226253dc3c70b65 0x6743664a83863a)) (q (w 0x2a262308882950b 0x136450489710829 0x152545c60d0c4a 0x9da02ac2c71512) (w 0x266c53f4a89844e 0x2a3613f829f0f16 0x2a3e13f89dd1506 0x28ea548c6250c7d)))))) (q (q (q (q (q (w 0x1cbc4bd4a93823a 0xf745204a9584fe 0xec01f808c9483 0x2a6605385f2952f) (w 0x15616280550fb5 0x2a6e004800501d1 0x1f6a54ec0430559 0x17fc51b4a9f858a)) (q (w 0x2a861ca8584946f 0x44c551c1190015 0x2a9e21788a0954b 0x101a52bc5f914ad) (w 0x17d44674aa98952 0x181c05f8a2a919f 0x234e1ee88d29557 0x1872556c0230811))) (q (q (w 0x1c845044aaf88c2 0x1c8630683130c4a 0x1b3a558c625146d 0x258c44e46cf8e06) (w 0xafc02a883092c7 0x2ace312865c80ab 0x1faa504c6251411 0x1fd255ac84905e2)) (q (w 0x239a55bc88505e2 0x2aee13f8ab98212 0x2af640980f91091 0x2afe40680f91085) (w 0x482560c33d10f9 0x792090c27f0506 0x22ca117c025045e 0xfc04348b38766)))) (q (q (q (w 0x21601f8084810f 0x27a2536c45314d9 0x182432f49e9885a 0x23ee30788fa9587) (w 0x2822515c5ff1455 0xbfc5134a098c1a 0x25663048958944f 0x2902502c42d1409)) (q (w 0x15245584a418866 0x1a762fe869c9563 0xcb21d0c4d50741 0x1244505432d885a) (w 0x190e2fe86429417 0x266a51bc549146d 0x17e4538499b8f16 0x1a46348800294e3))) (q (q (w 0x832001c68b0005 0x1b6c106468b8db2 0x83636f820c8db3 0x9f2112c6e50449) (w 0x1c3c1b7427d8dd2 0x1b7e38a836e8db7 0xdba372c71706dd 0x1c6c1c3436f8e32)) (q (w 0xe9638e83a4870f 0x11b2374c73708d9 0x1ce4236470f8e76 0x1c563a8851c88db) (w 0x147238bc7550a39 0x1dfc2f2451d8ea6 0x17963c085e48e33 0xe92364c7a50d91))))) (q (q (q (q (w 0x1e6c11243a58f4a 0xe1e3cd8386844b 0x1c62374c79b0dd1 0x1d3438747198f36) (w 0x1b1e38186c68e1f 0x1a2a353c7030d4d 0x1e4c36d468b8f26 0x1b463ca86d08db7)) (q (w 0x1b62001c7950005 0x1e5413e46d98f2a 0x1aae3c186aa84fb 0x1c52379c7830de5) (w 0x1db43b547038f06 0x1c6e3b687608e2b 0x1b7a106c76d0419 0x1d0436146df8eda))) (q (q (w 0x1a463a086908d87 0x1a92372c7410dc9 0x1bd436a46a58dea 0x1b1637a86c48dab) (w 0x22d2356c6f50d59 0x18341d046f586e6 0x1c760d489968743 0x1ea351c55b0d45)) (q (w 0x15942a0407b800a 0x840f245418c8a 0x28b239bc2a113ba 0x8b415647398bfa) (w 0x1d0611a86508e77 0xe442f4874d8b0a 0x12a445b8407081a 0x1d4e12482788ea3)))) (q (q (q (w 0x18d44ee8307053d 0xa0c15046358bd6 0xc74157475583ba 0x1dae06d800a8ec3) (w 0x1db6133856714f5 0x1dfe2fc85f710a1 0x14b410e83811225 0xb0c41347818a56)) (q (w 0x95c19447838576 0xca631786670cd6 0x104c1f183550d19 0x134437243e3882a) (w 0xcf443f441389ae 0xc4c186884a89a3 0x1e560ed82a08f27 0x151c422479b84fe))) (q (q (w 0x152c43f47a59082 0x265e2a5880a916b 0x2142516c54b1081 0x10c44504a7b8a96) (w 0x7bc0054ac58c16 0x1d363a6864c958f 0x2b262fa85f710f9 0x2a565c3cb0a29)) (q (w 0x17ec4174acd87d2 0xe443a645fb8bee 0x1cc0c04acf880a 0x1ce0c0807502fa) (w 0xf1c30a87770b65 0x112c4d540758aa2 0x2b46013829c8eef 0x2b4e151822f02ed)))))))) (q (q (q (q (q (q (q (w 0xf861f083df12ed 0xdaa56ac0b707f5 0x27041b54ad78786 0xfe405789d09383) (w 0x23a4453860307f6 0x2b66228861c93a3 0x250a56dc62f0cd5 0xf041b74add8982)) (q (w 0x17ac3294adf8776 0x142448385b295c3 0x2b8e1408a58920f 0x18c427783eb094d) (w 0xfb408a80ac894f 0x456066814b0506 0x15de37287650aed 0x2b74572c8d90a05))) (q (q (w 0xfe2573c47b0982 0x22941fe4ae988f6 0x1d143a188e91182 0x13b41bb4aeb8a06) (w 0x2bbe319865095db 0x1c2578c22703c9 0x38c20343938726 0xe561ca865095e7)) (q (w 0xdda57ac0e5080d 0x232277c4f309de 0x197a279c07900d6 0x1b3c0be4315862a) (w 0x189439c4af78f5a 0x2bee314863e95f3 0x2bf611e82410cb9 0x15d636d87630ae9)))) (q (q (q (w 0x19cc3334aff843a 0x2c0e1928ada9603 0x25ea582c67315b5 0xb8c57d4b0784a6) (w 0x224c27a881295f7 0x2c2e0a4817e9613 0x2b0a57fc38315fd 0x602586c30b0c5a)) (q (w 0x204a11ec23d047e 0x271431e4b0f864a 0x8fe11f8b0a9623 0x14c2585c3090cbd) (w 0x15fc47b4b13839e 0x19cc46a4b1585fe 0x2c6617786f0962f 0xdaa58dc6731629))) (q (q (w 0x108a4b9c50712e6 0xc743354b1d9526 0x18bc3398b15163f 0x198c2e98660962b) (w 0x198e460865e8cc3 0x1b82590ca350a51 0xe3c1a74b23862e 0x344592c4070812)) (q (w 0x2b9444e4b27800e 0x26f44ed81e495cb 0x2cae31289ac9653 0x226453f8a311651) (w 0x10241c7837694ff 0x13043724b2d880e 0x13043894b2f8992 0xf7c57444c18992))))) (q (q (q (q (w 0x2cc6307865c95d3 0x2cce1f28451080d 0x23da59ac11b11cd 0x154c4e348f78ce2) (w 0x2cde11889bc938f 0x19442b284790ead 0x16ca59cc62f11ee 0xe9c1eb4b3b8ace)) (q (w 0x2cf62448502874f 0x1a6259fc4891091 0x1d5a5a0c9d105ba 0x2d0e30184890ace) (w 0x24a59cc6031671 0x189c31d426f84de 0x2d1e47583fc968b 0x2b4414f4b498a06))) (q (q (w 0xe561ca88f695a3 0x236628188d90cb5 0x5da5a5c6250cb5 0x12cc45c4b4d80da) (w 0x2a545944b4f8afa 0x38c4e4829e9653 0x2d4e341861c96a3 0x2a545948b370c9d)) (q (w 0x2cde3388b298c5e 0x1a725aac6770c31 0x15bc2944b578912 0xd3a5acc5fd0676) (w 0xd0c4514b5b8722 0x22ac47485fd0ade 0x2d062fe8b408687 0x24e04a801d0125)))) (q (q (q (w 0xab25aec4cb0a0d 0x13b42104b5f83d6 0x2d8e10f81d496c3 0x225e2eb85dd112d) (w 0x18725b2c0ab07dd 0x1d2c3c74b6788b2 0x2dae06a893496d3 0xa7a3e6c2c90f99)) (q (w 0x166c3344b6d81aa 0x2dc633e861c96df 0x24fa5b9c6790c39 0x193249fc43107ba) (w 0x2dde2bc8b758cfe 0x2dc25bcc27f0561 0x12a42064b7b88c2 0x14d629a874c96fb))) (q (q (w 0x1c9c30a879f12bd 0x10024afc8e90f0e 0x1852200c5db0bc2 0x11845b94b7f888a) (w 0x2e0e01d82b09703 0xec09d4b85827a 0x177420a4b878562 0x159c59086449713)) (q (w 0x10525c5c60505d6 0xe9a46bc50311ae 0x1c412480910b7e 0x28c40e6832b06e6) (w 0xacc332818909fa 0xd5c0238041050a 0xf9421284231486 0x24608884228083)))))) (q (q (q (q (q (w 0x2aac17a85dd1359 0x140c3a288e90c0e 0x17409f43a78912 0x290e33d861c8b7f) (w 0x2e3608889450849 0x109421183ad06b5 0x4f25c8c3ed171f 0x2e4e02b81bf020e)) (q (w 0x4f25cac33d0805 0x3e45624b97821e 0x2e6623c88d6958b 0x2e6e09c8039027d) (w 0x2e764d685dd11ad 0x19125cfca6b0a7d 0x2aec3ff49a7934e 0x2e8e2c086529743))) (q (q (w 0xe7c2c7862d1225 0x230420886610cbe 0xf9c2054ba58832 0x198e2e68662974f) (w 0x141a502c1b11409 0x288a5d4c1a9098e 0x180c4da4bab8642 0x2eb620c8414936b)) (q (w 0x19dc5d7c5570c35 0x34c02e81349763 0x1f4123808c9767 0x2ede306889c976b) (w 0x1caa59ec4431679 0xf94212472b84ae 0x2eee066800a9773 0x2a7613f8a9d1131)))) (q (q (q (w 0x19425dec67b175d 0x2efe3178671152a 0x1c743a185dd1759 0x2b5238ec60d0a0e) (w 0x10c0f94ad5867a 0x26564ca8502975b 0xe9210fc21f0ae9 0x10642c683530742)) (q (w 0x1cac4d843a19182 0xe9618e866d0cd6 0xffa2bac24703e5 0xbf44bc4bc1949a) (w 0x2b562238ad49787 0x2ee25e2c0df03c5 0x26641ff4bc7823a 0x101401484069333))) (q (q (w 0x2f2e11a83069793 0x14224b4c06112d1 0xd6c21041ad835a 0xa7c14189ee979b) (w 0x2f462058bcf8546 0xfee05b848b07f5 0x131424581b10a05 0x165c3364bd3885a)) (q (w 0x234622e88d097ab 0x2a425ebc1dd0545 0x13ac3364bd985e2 0x2f6e25a86528cdb) (w 0x2f7621183ad0849 0x13f25efc4510845 0x4d25f0c425075a 0xfea5f1c1bf00c6))))) (q (q (q (q (w 0x10221fdc8e90886 0x2f7a5f2c407071e 0x6a42814be789e2 0x23ee31288fa97d3) (w 0x186a512c6791449 0x1142114beb8cf2 0xd5c21340458842 0xf94228804497db)) (q (w 0x2fc6340861897df 0x186a5f9c0430849 0x156c30d4bf58aba 0x2fe606b890097ef) (w 0x2b25fdc3e508a6 0x414064828307da 0x2fb60878bec97fb 0x13744a34bff89c6))) (q (q (w 0x15b6177856c928f 0x300613383c70b61 0x1882022c3eb0089 0x1d32601c6810aba) (w 0xbac3224c058942 0x236c3304c078f3e 0x158e0fb856291b7 0x2472604c94d07f1)) (q (w 0x185248ec0dd08a6 0xfac2114c0b8a96 0x1d560648754981b 0x2e1a607c2870561) (w 0x10409e4b87821a 0x30460e381388083 0x19325bfc5f916fd 0x304e31785790ce6)))) (q (q (q (w 0x187260ac6710c39 0x19dc30d4c1788be 0x306e023835a9833 0x22e260ec4a90809) (w 0xa8260fc4a90cea 0xa409d4c2181ba 0xf45c64c238046 0xdcc27e4b8d8076)) (q (w 0x1065c68040984b 0x2b8a5c6c1dd1315 0x34c005431f863e 0x27f2613c0c715c7) (w 0xa0414e4c298aae 0x67c4d44c2b83ba 0x22c20cfc48b134a 0x22c62ff84890c4a))) (q (q (w 0x26a613f80e30541 0x2366244862511b1 0x30b60db81a90f65 0x1a5227cc1b509f1) (w 0x1a62617c0b50182 0xfac4a34c318912 0xb5c0aa49478942 0x30d62a888809867)) (q (w 0x85261bc31d13cd 0x193411a8c39859e 0x10dc2814c3b8ca2 0x9400e8202987b) (w 0x9c00f8202803b 0xfae1f58b60987f 0x63a09bc107026d 0xbd44ad4b619866))))))) (q (q (q (q (q (q (w 0x69c283495b8c4a 0x118c09c41a7878a 0x44422b84269867 0x9641d9859a9883) (w 0x310e0df813484b3 0x311637b88c114e9 0x311e1a783890b85 0x1244624c2f11359)) (q (w 0x313606c81e29897 0x30fa16cc2d91531 0x11e44ac4a998452 0x37414f82dd0816) (w 0x313e0728794987f 0x3102628c11d1229 0x3643cd44e589ca 0x76c00f820698a7))) (q (q (w 0xf540e5809498ab 0x3166254891c98af 0x306262dc5f10541 0xe441a64c5d8aba) (w 0x1894262865a98bf 0x318e341861a98c3 0x152c5a0878716fd 0xf142844c65867a)) (q (w 0x43402d813498cf 0xe5c11b858498d3 0x28a61358a2898d7 0x1272636c3a90a35) (w 0xa1452c4c6f86f6 0x15f41e885c894b3 0x2f7e1f28bde8b93 0x1bd25f3c3e517cd)))) (q (q (q (w 0x15243b646f5894a 0x18d631786348edb 0x2e421a1c4930685 0x18bc1ca4b918012) (w 0x256e300895a872b 0x1a625abc43f16ad 0x180c3ab46998bfe 0x24fe305893e8eaf)) (q (w 0x225a4afc5f512bd 0x173c20048978ba2 0x173e2fe8b108803 0x1c721d0c4d50741) (w 0x1114632471d898a 0x2ce63388b389623 0x2c9a632c2c7103d 0x19c41ca4b2787d2))) (q (q (w 0x31863068c60872b 0xe8249fc5f9127d 0x121c1b743a18772 0x31ac0bb4c7188f6) (w 0x1b72639c65518d7 0x88412182cd0e06 0x1eac31d8bb70cb6 0x1cb439988ab0e32)) (q (w 0x183c13d80f51142 0x1b7213dc3dd0bfe 0x196c1108243059a 0x22ac3d5863b176e) (w 0x3ec20b872d0e66 0x1aa4355868706aa 0xb3459146ab8c1e 0x1eac31d8bb70442))))) (q (q (q (q (w 0x1c0e39687331156 0x1e5c31d82210db9 0xa9c16683170efa 0x5743874b238c1e) (w 0x1c64148836f0186 0x2c8c32f87a70f56 0x1c0c20883530e2e 0x3c434686910d2a)) (q (w 0xa46355860f01f6 0x1b94236815d028d 0x1a2c3b185730b1a 0x196c11082cd062e) (w 0x1eac361863b176e 0x1ccc4b787031156 0x9ec14888a10e5a 0x29241ee85ff0c1e))) (q (q (w 0xce419f833d085e 0x1a5438b877c828f 0x2edc1aa80f5054e 0x10644608411082a) (w 0x51c1fe415d8c1e 0x5743cb871f0c7e 0x10bc2ff833d067e 0x159c2c8414787ba)) (q (w 0x179437187710e2e 0xa9c16683170442 0x196c31d863f06a6 0x1e7c2088415176e) (w 0x1c7c39384191182 0x17fc307814707f2 0xfe20a3c3dd085e 0xf74217833d131e)))) (q (q (q (w 0x8862ae89de82bb 0x195213dc51f0be5 0x30bc63842918722 0xa9e30389b507fe) (w 0xc5e0158539069d 0x11b61e18567134d 0x17ca29cc60b1105 0xbfc32a45e58c5e)) (q (w 0x2aec409468b8afe 0x20dc3f088491126 0x16c0f782068d57 0x18545b485088e07) (w 0xcec2b485288e1f 0x5522e8c5e10ba2 0x5560ca81970372 0x23a4249872307f1))) (q (q (w 0x6c58c41979156 0x23a41fe83f90c7e 0x1aa406147179156 0x3642df46878d0e) (w 0x41406481388b7f 0x133426388688e33 0x201c26288148e47 0x152c43c47238e46)) (q (w 0xc644a747638aa2 0x1ce23b8c0f909b2 0x10dc52a49899312 0x269e6368516931f) (w 0x3c407a80fb0d0d 0x16c410e857681e3 0xbbc31f40f58b5a 0x20e193808294ab)))))) (q (q (q (q (q (w 0x30e258cc683182d 0x5c40b982550466 0x109a0c8c1911206 0x244a12ac043008e) (w 0x14b429583810ad6 0x18ac267865a9207 0x63e0e1818e9647 0x2da61e983cd06ed)) (q (w 0x140a61cc6751605 0x177a636c50706f6 0x156c30f45d98bb2 0x171e2ae85c68bbf) (w 0x31d63ef845310c9 0x31d4228845f0fa9 0xffc6148ac098eb 0x1f8443388591116))) (q (q (w 0x16a41ce871098ef 0x31e6120850718da 0x16343718c710a09 0x31ee120825f0b52) (w 0x31f602d81ef0411 0x187c63fc55b10ed 0x244c1bf85291903 0x16a42c685a50a0a)) (q (w 0x2b740d4825f0b4e 0x197c31685db0b9a 0x133418986610482 0x32162ae88809907) (w 0x10ac4418c8312da 0x1d2c37c833518f2 0x1bb437786eb03f6 0x133456e86610352)))) (q (q (q (w 0x2fec3fa46eb8626 0x244c21a848f10c2 0x31ec42987db0a0a 0x6a444085a90b1a) (w 0x90432f862d15ba 0x1bb626683130cc2 0x31fc489833b0a51 0x173456e858d0b4a)) (q (w 0x90432f862d0bb6 0x151426683130cc2 0x1d1445388810677 0x157444286ed0b4b) (w 0x187c18984cd113a 0x18c3e046ef8856 0x207c16082670fb6 0x11643e94c79857e))) (q (q (w 0x5244d28c87909a 0x5fc4c680a118ea 0x1b3c47484190302 0x141c3a787450e86) (w 0x16441de839f0746 0x2b7433088a50c3e 0x286266865f0c5a 0xef642c867b10a9)) (q (w 0x82c63c80a104d1 0x207c16082c30352 0x1d9c373825b057e 0x90410686c10db2) (w 0x133432f862d0cc2 0x117c3ed40a18626 0x1b662c6888084d3 0x1b6448985a518d9))))) (q (q (q (q (w 0x86437780a10aba 0x18b456e86610482 0x207c3758299039e 0x6a416182c1057e) (w 0x133432f85cd0bb2 0x15a42d940a18626 0x31fc0e883c31226 0x157436c88810b1e)) (q (w 0x18b456e86610a8a 0xafc40f86eb0532 0x197c2e685d90586 0xcd437e8779099a) (w 0x7460d483130142 0x187c21583c311e1 0x1f7422f88548b4b 0x117c11087e08bb3))) (q (q (w 0x1b641de861a8db3 0x16941dec61f0bb2 0x207c160889d03a2 0xc4c0d484cd057e) (w 0xd744f441d18142 0xffc1f88c770db3 0x1b6443146e78856 0x1b9c4ef87dd08b2)) (q (w 0xb0421588f107fe 0x1be447486f70832 0x2274452861f066a 0x16962d2865f0b9a) (w 0x23c436cc3c31101 0x7442d2855d087e 0x6a415f881f0142 0xb0c4418313099a)))) (q (q (q (w 0x1a520e8c2970143 0x2c40be817f006a 0x5fa058c0bb02be 0x52401ac17d006a) (w 0x2d4373cc2f0b4b 0x1b1439e80b118de 0x31b41ce836f0db6 0x1bdc36485030a0e)) (q (w 0x220a375c6ff0e96 0xafc40f46ef8586 0x11be23784fc934b 0x290c637c55b10f1) (w 0x206e40d842b0c3e 0x2f861f28be117bd 0x27604d809d02f9 0x3140a486bd0d51))) (q (q (w 0x5fe1d1817e818b 0x123c0af80b106de 0xdbc36286e68163 0x14bc40d895c82bf) (w 0x2b7c1ce86df06fa 0xfd436086c50a0a 0x3140a483f107e6 0x14bc2ae8c6e818b)) (q (w 0xf041be83790c3e 0x156c296887886f3 0xf0630f85450aba 0x16a42d182250dc1) (w 0xd841e042258b1e 0xe741bc86e5044a 0x314058815b0a0a 0x2742158001006a))))))))) (q (q (q (q (q (q (q (q (w 0x1bfc3a586f9099a 0xe741bc87128003 0x2ec058868d0a0a 0x8941e040b1813a) (w 0x1b9434a80170036 0x5e1ce837906de 0x1af436d814902fd 0x320205dc49d0e7a)) (q (w 0x2ec1bf83830a5e 0x27433080170a0a 0x5e18984cd0352 0x1abc05dc0ff02f9) (w 0x10b40608003018a 0x1d2c00080b1002e 0x227433086f90dfe 0x1bbc31685db15ba))) (q (q (w 0xafc15a82c10856 0x197c2e681d1134a 0x13340d480a1013a 0x52405d40018626) (w 0x1a3400186bf0d5e 0x156c2958878802f 0x97c30f85450aba 0xcec30f40b1843a)) (q (w 0x2ec642861e8177 0x176c00083350162 0x7444d2842b0dde 0x6a4364865f0b9a) (w 0x2f82000c313099a 0x218c5998111094a 0x21143ee888b086a 0x13fc30f855d10aa)))) (q (q (q (w 0x1bb444240b18856 0x133444e859f04be 0x10fc05840c58626 0x1d2c19a80c50163) (w 0x195c3af875d0a66 0x133444e81a902f2 0x320c05840c58626 0x437b8743066a)) (q (w 0xb0415a89a5018a 0x6a40bc86570856 0x2bc18984cd113a 0x57a000c6ef0142) (w 0x1d0c2838c6d073a 0x2fc39a84190d9e 0x1a343b440b1816a 0x26341cf83550b22))) (q (q (w 0x141c1ce8c70818b 0x5c36487430a06 0x30405a80bf185e 0x1c6c19e8554802f) (w 0xc4360836906ca 0x1c2401a81810292 0x141c3a787470d9e 0x13341cf83a3073a)) (q (w 0xce41c3874481ff 0x87410d8c6d077e 0x1b1410686df18e2 0x30a443e415b8d82) (w 0x14bc2e387e110ce 0x141c1fb8aff076a 0x1b2445387430a06 0x56c0a480350d96))))) (q (q (q (q (w 0x2294062801701fe 0x90412d86130b16 0x2c406080b5017e 0x227444084cd0cc2) (w 0x197c31685db0b9a 0xc4c26681a915ba 0x1b0c2d28690802f 0x97c3a786e10d9e)) (q (w 0x2d4060801718f6 0x18b456e81a9017e 0xc4c33082410cbe 0x3dc20a4017899a) (w 0x184c63a8c86806b 0x4400d89728163 0x2ec05880350d1a 0x1b3c4538419013a))) (q (q (w 0x1b743a787450e86 0x16a42d3825f0a0e 0x197c31688a50352 0x133418986610482) (w 0xd464283bc806b 0x26943758335002e 0x6a416082b5057e 0x18b456e889d0cc2)) (q (w 0x28418984cd0cbe 0x28414b80010dde 0xd6c5e480408003 0x2f8421283ad094a) (w 0x2fec08883e517be 0x1a0c42187db10c2 0x5e30e861f0aba 0x220c058803590a6)))) (q (q (q (w 0x5e432b82c1134a 0x183c304860d09fe 0x2e4400540418002 0x27622c805b00c2) (w 0x22041e2826711e1 0x7143e0861f0aba 0x1164088809d027a 0x183443087f50fb6)) (q (w 0x10416088a5033e 0xc4c0d484cd0002 0x2694000860f1086 0x10600086091106) (w 0x112c00b843f10a5 0x104441842b09fe 0x430686090c1e 0x64d2865702f2))) (q (q (w 0xd200bc2b51085 0x195c215843f086a 0x1b64283403589fe 0x1d2c2668179006a) (w 0x157416082b50f56 0xd60d48001134a 0x1f6a020c96d0a05 0x277c442409d8582)) (q (w 0x1d2c28383c31102 0x401a84cd0f56 0xf0c3e140a18352 0xecc04340bb878a) (w 0x18c0e28209012a 0xf1442a87b90b86 0x18f43f685650b56 0x18043128a0b0912)))))) (q (q (q (q (q (w 0x10428383b50142 0x1d2c19a825b134a 0x13343d388ab0f56 0xd404e89ff02f2) (w 0xc4c00087ad0a66 0x601a896d0352 0x170a01ac3e5171d 0x444140418b3a)) (q (w 0x1afc11f40018586 0x21e348868d0dc2 0x2d22050c45516e1 0xd8a062c4bf08f6) (w 0xa4207fc3b706a6 0x15bc4894149871e 0x57e21d841082b7 0x5da0bfc5fd143d))) (q (q (w 0x22820cfc237046a 0xd6c21341d18866 0x196c1cd85ac841b 0x1de43c288c10b1a) (w 0xd4c0af421b8f1a 0x23fa0afc60909aa 0x84c18240038006 0x26c343421d841e)) (q (w 0x130c25f8712844b 0x8fe1208590846f 0xabc120c1eb1341 0x9043b042918566) (w 0xc7433742418566 0x10ec222884c8677 0xde619c897686c3 0xac21c1c48917d1)))) (q (q (q (w 0x13140a343878222 0x28c09f41478c4a 0xf945e6438f827a 0x2eb4157439b97de) (w 0x36c09f439d855a 0xece0698134875b 0x29121dec055103d 0x44409e43c18086)) (q (w 0xfd613f8c2087e7 0x102a24ec1090565 0x640ea452f94be 0x167617789128aab) (w 0x140a2d2c04717e5 0x14a22d3c489085a 0x131428045ab83f6 0x244a2e1c3c3086a))) (q (q (w 0x26d22e3c56b0ad2 0x1a1e31d865b9372 0x14a235ec33d07fd 0x16c235fc52d16c6) (w 0x49449f46c18b1a 0x121c284412594ae 0xc4418586e08d87 0x65e1ee81968d8b)) (q (w 0xeca365c0d51865 0x36c09d43b380c2 0x1b76011834c8db3 0x2392370c3c30a01) (w 0x37c5dd46e7867a 0x1bb601b82248dd7 0x252a377c4eb1871 0x1cfc24d46ff8cfe))))) (q (q (q (q (w 0x11ec389449b8dbe 0x10446368c3d0732 0x10c41ee860b11ba 0x1c6e2b8863c8dbf) (w 0xdba31ec6290c79 0x133c26a8625032e 0x1c6e177871a8e7b 0x18f239fc2fd15a5)) (q (w 0xd4c4bb463d85c6 0x2dac425475d867e 0x2aec407475f8ffa 0x2dac3f2481b908a) (w 0x188c58582ae91cb 0x120c24a897691ff 0x2de4424494b817a 0x7040e587b292bb))) (q (q (w 0x1d7e3af87e292db 0xe661cc839f0b59 0xc524c6c33906dd 0x18ac1b743158c5a) (w 0x2686330865f073e 0x1984315839f0935 0xb3432f439f9586 0x120438942cd8c5a)) (q (w 0x26341fc4a0b8926 0x104400d86ec931b 0x1e14474841907f2 0x17e430a8a570f0e) (w 0x1bb621883dd0c16 0x1d7250fc1a90005 0x1f92522c33906aa 0x4340054a5f8382)))) (q (q (q (w 0x2b764aa8a8295a7 0xdaa4a5c0b31295 0x319257fc37b0022 0x26c0014b0b83ee) (w 0x2e3e080800a96c7 0x4641594bad8272 0x1f9455d87fc9777 0x65c4894bcd8fd6)) (q (w 0x22ac57d843114aa 0x1cac19d4afb8bf2 0x9fc06a82a097c3 0x1f5c416883f0fe2) (w 0x30e64a583fe97e7 0x31be5b581b91005 0x194c1cb819f0b09 0x25ea0cfc177162e))) (q (q (w 0x277414f833b0e56 0x31de13f862f162f 0x2c7a63cc83f10ea 0x2c7e33a862f11be) (w 0x67e180862f033d 0x26d23e6cb0b0f99 0xf0c3874c7b91d2 0x15645cf4c818bf2)) (q (w 0xb742a04b9f83ba 0x15060ee82a314d6 0x320e08483250481 0xc9447385eb0cd5) (w 0xc9c5ea4c878212 0x322654a892697ab 0x652194c2810651 0x206083808116c2))))))) (q (q (q (q (q (q (w 0x1a6a5b0c2c90f95 0xb0c4184c8b8576 0xb2415d87d0991b 0x21242a08840991f) (w 0x2bc5858819067a 0xfe419b88ab127e 0x182c30a878711d2 0xaec21885f907ba)) (q (w 0x324615d88488a83 0x26d22a0c5410f05 0x18543c388e907ba 0x324e30584310bf2) (w 0x2bc6328b8d10ee 0x1f3a2a0c541127e 0x15044184c958592 0x272444d45418586))) (q (q (w 0x44c64bc1eb0016 0xc9447382ad0232 0x24fa64dc27f1933 0x15e42a14c9d815e) (w 0x2bc58b4c9f8ab2 0x9fc3f1862f127e 0x150425e8c8f0592 0x32861aa8416962f)) (q (w 0x21143f581b11901 0x21045eb8b9f0602 0xc045eb4c81866e 0x3202651c8790fee) (w 0xfe46498c650576 0x24fc3c380af11d2 0x182c2fc83dd0c2a 0x322a640c5410862)))) (q (q (q (w 0x17e41ee8c090a42 0x2b6a604c4310c16 0xa844bd8329064e 0x32740ee8bd70653) (w 0x206441f88410cea 0x652645cb0b1096 0xaec6454c9384b2 0x150425e8c811812)) (q (w 0x20965d088249813 0x12725d0c62f17c1 0x7ac5d087230642 0xa7c4ee897b104a) (w 0x103c263893f015e 0x209613f84bd1616 0xa9463c86751911 0x13441fc4be1993a))) (q (q (w 0x17e41ee8b8d129a 0x2f8464e84310c16 0x2c5c604882518ca 0x1f3a2a0c541097a) (w 0x20964db87c9017e 0x253641780b90fb1 0x194c035806d0b09 0x3ec650406d82ee)) (q (w 0x24ec52f87f081f7 0x297e031813e936f 0x150616185411061 0x1faa58bc2bb18dd) (w 0x302658b8be18576 0x67e0cf8bd7103d 0x131c0578c090602 0x2c2c6478c9117c2))))) (q (q (q (q (w 0x1504245848908f2 0x92c042801c9813 0x1a419380830326 0x226c01689c902d6) (w 0x41c005806103b6 0x3540dc8c330202 0x7640988230ff6 0xc0406a8b17033d)) (q (w 0xcdc647801d17c2 0x103c1f88c0907fe 0x12f4585861307ba 0x122426384ff08f2) (w 0x18543c388e90916 0x182c21885f90a82 0x204c64d87fa803b 0x20e5d0897a805b))) (q (q (w 0xc7400581ef0559 0x267c4d189bd03ae 0x1f22042c27f0602 0xb4042816b8592) (w 0x122c24484c70f9a 0x2dac355402d8a82 0xa940168123179a 0x131c244848b003a)) (q (w 0xaec41f401d8a82 0x67e2b38530805b 0x1f5a355c2bb1085 0x268e00e899f8592) (w 0x2b760eb81db15b9 0x21cc4de82ff0105 0x48c56e8bf3092e 0x12f4585881d1346)))) (q (q (q (w 0x9fc152801d0a82 0x2f0c39f401d8d56 0x319464c8b608107 0x150424b816b04fe) (w 0x272418e8b5e8e7f 0x268e13f892705fa 0x18e43ee80750f5d 0x96c13983350592)) (q (w 0xc2418e81d70406 0x47c0f78039055a 0x18543c8853304fe 0x2c0f782b100eb) (w 0x7244d180cd01be 0x3194218860b0bf2 0x7439f81790a82 0x66420786ab04fe))) (q (q (w 0xc744e488f48393 0x2a40b946398646 0x7bc0f5811f1392 0x9fc31c8899055a) (w 0x1d40d287ae91eb 0xc740eb820304e2 0x7bc15882ad0072 0x33406f82c90016)) (q (w 0x5e40b581c911ea 0x182c2fc840f0e7e 0x125c632827f0862 0x1d62a084790d56) (w 0x22641568103192d 0x31a406a827f0c72 0x2a0b5c0d5038e 0x5ac3fa41c9922a)))))) (q (q (q (q (q (w 0x125c632807502d7 0x1d600e86ab0a82 0x7403a8b1f1109 0x1aac25e854108f2) (w 0xbec135808c803b 0x1a40b881770316 0x7600e883080eb 0x722a0c10d123d)) (q (w 0x9cc10a401d8586 0xdd40aa473f84da 0x96612c81558b36 0x85247ac1dd1379) (w 0x221a48fc3210636 0x774036401d803a 0xc0414f82a30bd6 0x194c1cb806e9347))) (q (q (w 0x17ac0eb86ff00da 0x2db45eb81770546 0x1b618080d51136 0x6c01b8125143d) (w 0x1d2c1fc8411187a 0x1e3c04d88e90832 0x295c49f87870f0a 0x182c2fc83dd0c2a)) (q (w 0x2143e441258862 0x1f343e787e10fa2 0x494244848b0592 0x3045b14125803a) (w 0x4961618124872f 0xff461e81b10dd9 0x1bfe21885f907ba 0x30ca092c2bb0249)))) (q (q (q (w 0x1d2c28187cf8332 0x185449f878f015e 0x17e4309840f07e2 0x287e27f84310c16) (w 0x2b6c4f383b109f5 0x90618e824089f7 0x287e52b80eb143d 0x25ec39f85970b89)) (q (w 0x1934327838b05f2 0x1bfa1c5c62f0afa 0x1d2c3c388e90586 0x10c42fc86150f1e) (w 0x18e444c46ff8c16 0x1fec41b80d5162f 0x205a411c8231092 0x205e40c87e716d6))) (q (q (w 0x211446e83c90f6d 0x1b2c3398199038a 0x184c2078085124a 0x1ed2042c62f09fe) (w 0x6e40e28801034e 0x16041a2882e834f 0x3cc32986df0d1a 0x7bc47088010352)) (q (w 0x34c06383ff0016 0xc0c0d38c33015e 0xfc404288270482 0x13fc2fc8613081e) (w 0x10c4208803701d6 0x21631783dd0c16 0xbfc0d3c1d71379 0x2143f587e91506))))) (q (q (q (q (w 0xaec0758823102e 0x1d2c3c388e91616 0x18543c284190f1e 0x295c30584310bf2) (w 0x1bfc245848908f2 0x21600e81250246 0x321c2f584f716dd 0x212092c32511ce)) (q (w 0x2e3443540858586 0x52c0c843c9905a 0x200c58b87e48297 0x295c07586ed01de) (w 0x1f6a0c8c93f015e 0x9fc4738191016e 0x3ac49f87cd191e 0x1f820c8c01d14ae))) (q (q (w 0x291227bc81301de 0x104452b80ed81da 0x17e430a87850832 0x1b7e1ee860b0862) (w 0x18e43e480ef0fc9 0x323c13f88e71132 0x1fa652b80eb0f9a 0x104452b80ed0fa1)) (q (w 0x2bc1ff87850832 0x18543c388e907ba 0x3b62fc84310c16 0x1b7c40bc6eb0f91) (w 0x3b413f82b103de 0xf743f480af07fe 0x18543c388e90f9a 0x3ac30584310bf2)))) (q (q (q (w 0x3b624b848114ae 0x90447388df09ed 0x3ac0768c8f04fe 0x11e44cf87cd14ae) (w 0x3254042801d0322 0x9fc54340ed8576 0xe04313875c8323 0x1bb417886450c7e)) (q (w 0x48c1fe83f90136 0xdc3c388ab11d2 0x18543c284190822 0xf7430584310bf2) (w 0x2c5c41f438194ae 0x354365893b158a 0x103c1f8881d0fe2 0x5ac42144f78c26))) (q (q (w 0x3540e3808282d7 0x5ac40c87e71506 0x125c23c80eb1616 0x1efc3aa800a8107) (w 0x5ae02d806300c2 0x2c2c27b82bb0105 0x18543c2841901d6 0x295c30584310bf2)) (q (w 0x20e4188381092e 0x2a0c56e82ff0539 0x2e7c34d438184fe 0x210a27bc337108a) (w 0x295c64e80eb0322 0x646418801d0576 0x314c15080a315a5 0xb413f8add0702)))))))) (q (q (q (q (q (q (q (w 0xe06585881d10e6 0x221433a8c891085 0x7404280830702 0x2b1c4ae46cb81da) (w 0x293c20846df9092 0x92c02483510c2a 0x2c02d81ed0406 0x1b7c47e829b12f6)) (q (w 0x3ac36580c901b2 0x17e41ee8c6514ae 0xe0423c84310c16 0x21407680830322) (w 0x30e200ec2bb003a 0x17e41ee8353148a 0x20c2024c4830862 0x80a00ec2c3003a))) (q (q (w 0x14943be40838072 0x71c0e587b0810b 0x6462448a1e81db 0x2bc05b89350ff9) (w 0x7600e88868497 0x24121c0c5650a55 0x268c0eb806f0bd6 0x226c1518177053e)) (q (w 0x14ae0f78bba80df 0x1b2e4bd891f126d 0x1b7e4a586951319 0x1bb602d81070269) (w 0x1b7a0a5c1010295 0x80a36fc0bd0166 0xde23dfc1ed00b6 0x2a943654379867e)))) (q (q (q (w 0x1b2e3cd892713ba 0x19fc3bd47cd84fe 0x1be18084b100de 0x1f823f4c1130015) (w 0x1fd2365c27f0d96 0x1fca40cc885126a 0x1f2a411c87d126a 0x53447c46cb8d96)) (q (w 0x243c4e481730546 0x2e343f9880b037a 0x5ce16487da829b 0x15cc32ec58f0cb9) (w 0x2bec350833d0d8a 0x22ac30583f714aa 0x65c37287651182 0x65e31285f90862))) (q (q (w 0x15ce04c879b0015 0x1fd4406814b0015 0x31a42b980c3001a 0x26dc09184bd1086) (w 0x11e424b84c509b2 0x1e141ee819707f2 0x13542678c6511d2 0x1e1c0b9873d0d5a)) (q (w 0x10c4305801d0c2a 0x4240a6414b8bf2 0x210c5c683c91016 0xffc5408479067a) (w 0x23a41ee814b127e 0x10c42fc86150f0e 0x136426284bd0c16 0x52e0b98c65003a))))) (q (q (q (q (w 0x536538810911c9 0x5343f5806f1091 0x12c09f813508c6 0xf7420783f106d6) (w 0x1c343c388e90c26 0x10c42fc86150f1e 0x26dc24d837b0c16 0xd9a037c01d0cae)) (q (w 0x10641aa84170062 0x252c3c7870d0f0a 0x18541ee83f700de 0x131430584310bf2) (w 0x7426a84cf09b2 0x5360a5817318ca 0x328c27b8b9f1045 0x22141ae865901ea))) (q (q (w 0x26c04f84170efa 0x1b6c28e86a90186 0x106419c833d0dca 0x133c3c687790f0a) (w 0x5cc0918c6509aa 0xfe400d83370296 0x18543c388e9029a 0x17e41ee860b003a)) (q (w 0x243c4bf409f8862 0xf24560880b0382 0xf1c3db40c3971a 0x30c40184f717c6) (w 0x105c075803106d2 0x106419e86df148a 0x12f43c7870d0f0a 0x135426784d9098a)))) (q (q (q (w 0xfe40a5817318ca 0x18543c388e9029a 0x17e41ee860b003a 0xc604f80b30862) (w 0x2e3406181091015 0x127204fc843067a 0x27c1ff40c3923e 0x23a41ee814b0062)) (q (w 0x10c42fc86150f0e 0x136426284bd0c16 0xc66328173003a 0x23d204fca810fe9) (w 0x3d643b888512f6 0x42407a8321126d 0x25ec12482028297 0x23d402d854103de))) (q (q (w 0x204c405800b03ba 0x52e06c80c90296 0x2bc1ff833d1086 0x18543c388e907ba) (w 0x27c2fc84310c16 0xc404fc0af01aa 0x5cc632801d09b2 0x282c38b40318576)) (q (w 0x233c07e83110d62 0x2c343c38a090c4a 0xf7420880371182 0x17e430a87850832) (w 0x7452b860b0862 0x16442d18530829b 0x1df44d082430a3a 0x1c541b684671646)))))) (q (q (q (q (q (w 0xfe4037836b04fa 0x1abc35986b70d26 0xcfc05e80110032 0x229c474800301fa) (w 0x31943c7870d0f0e 0x104401b88c1161a 0x57c52b809b029a 0x18543c2841907ba)) (q (w 0x7430584310bf2 0xe7a037c0310246 0x1b7c1fc822515fe 0x29d4189862b06f2) (w 0x23043c388e900de 0x104401b878f0e1a 0x57c52b809b029a 0x18543c2841907ba))) (q (q (w 0x7430584310bf2 0x5aa037c0310246 0x3f41e28a75121a 0x664008801912e6) (w 0x8941fb86b70276 0x1bfc63884631866 0x26c03784ff17a6 0x229c309840f07e2)) (q (w 0x1e3c3a588c10f0e 0x295c208803701d6 0x57c63281230062 0x18543c2841907ba) (w 0x7430584310bf2 0x66030800a8023 0x20fa037c1350dda 0x70403740fd8792)))) (q (q (q (w 0x200c5c6880a80df 0x3ac001809900de 0x1241cf40038246 0x126504831301e6) (w 0xe01b80fd0006 0xc27f87cf11b9 0xdfc19f833d06ba 0xfc4008893f07fe)) (q (w 0x1e1c4748613081e 0x10443c7874b1182 0x18543c2841907ba 0x3ac30584310bf2) (w 0x319400e803114ae 0x2304024809e8007 0x1e1420c8411006e 0xf741ff837f14ae))) (q (q (w 0x182c30a878711d2 0x2bc49f85f90862 0x52c3f54011803a 0x445e981911752) (w 0x3541ff833d06ba 0x1e1c4748003015e 0xc4208878f0e96 0x18543c2841907ba)) (q (w 0x182c21885f9003a 0x20c415d817318ca 0x163c2d740038586 0x125c17a8a4a8023) (w 0x2724493401d9556 0x243c09c8461106a 0x4fa018c1c70212 0x118450e898b0402))))) (q (q (q (q (w 0x71c01888111002 0x2a4432d887a8063 0x20d424b82f1171a 0x4e2024c4610ff2) (w 0x1cea037c1090382 0x28744c581fd04fe 0x12403788111002 0x266a018c0310c6e)) (q (w 0xc441688090212 0x272448f8b5e8063 0x12613f829f13ba 0x3f6057809f9062) (w 0x52e3fc80b70fbd 0x262c4cd81db1549 0x203407e8825029b 0x12f426284d90062))) (q (q (w 0xc61ee8003015e 0x3f640089351025 0x3f20afc7cd10e5 0x2bc0a6409f813e) (w 0x20945bd8836829b 0x2dc365416b906a 0x204440987e516f6 0x536057816b029a)) (q (w 0x534416815f1011 0x131426c8031013e 0x221a018c0af0006 0x27240f582ad0646) (w 0x4e204fc27f053e 0x2faa0a6c1c708c2 0x27c418415f8ab6 0xfbc1ba859a82d7)))) (q (q (q (w 0x25520c8c5f30cde 0x220a0cbc27f0f2a 0x2ac00542258006 0xb5413ec51f0be6) (w 0x8b41838899153a 0x9fc4ee829f171a 0x1f8a16ac98b03b6 0xb545bd8c770496)) (q (w 0x2042125c0af044a 0x21c40a58abb098e 0x2dc3f1414b9122 0xa9454689570ffa) (w 0x1a240c842d5815e 0xcec33b872b0a3e 0x18d4541831d074a 0x262c4ee81db05aa))) (q (q (w 0x9fc5c6824b0296 0x2bc001840f07e2 0x2e0441a414b897a 0x5520c8c8250006) (w 0x17ac143866f1166 0x24dc1088be30cee 0x14ac0848c87055e 0x131c40083251906)) (q (w 0x20e44128191105a 0xc40b5814b106a 0xc600180af097a 0x176c0a5cac10a59) (w 0xc245db865f10fa 0x24d44e481eb055a 0x9fc14f8b8d0c1a 0x556057898b039e))))))) (q (q (q (q (q (q (w 0x8b44068a9d0fd1 0x76c1ee86371516 0x2a34075827f1316 0x52c43e416b8cae) (w 0x2d941b98c048297 0x88433e851f0be6 0xfc431185db0296 0x44c3f2414b84fe)) (q (w 0xc2405b8a9d0016 0x52c53a865f0d96 0x2e34207816b12aa 0x5544c581db039e) (w 0x1cb445387330f56 0x195c54680eb1142 0x1fc20a5c60d015e 0x5ae54884970912))) (q (q (w 0x6463fd8bd310e5 0x92e3f28bd31011 0xce63f880b70fad 0x2ea43fb85a90669) (w 0x255419c8bd309f2 0xc2419086610496 0x8844bd81eb055a 0x5540a5816b0322)) (q (w 0x229c45587430f56 0x1cb420c87330a66 0xb7407588a10e6a 0x262c14f8a8d03b6) (w 0xc4057827f044a 0xc6418860d0cae 0x2a0c18e8a9d04f9 0x27740ed82d50c6a)))) (q (q (q (w 0x9fc5c6809f1316 0xc60188831015e 0xc8448f89c9034d 0x2f4c2458b468297) (w 0x176c3c0415587ba 0xbc44e1416b8746 0x25543c541918c4a 0x2db44c589c903b6)) (q (w 0x20320d3c27f01aa 0x5aa125c3dd1516 0x29d418a866108d2 0x1eac19a817d0302) (w 0x1ccc29986cf114e 0x7440d087350e5a 0x21f452980fd11a6 0xab4184824b0fc2))) (q (q (w 0xb744e4823b03d6 0x262c14f8049039e 0x9fc2078b8d126a 0x1263068657034e) (w 0x52c1248083023d 0x9fc4e481eb055a 0x103c07ec29b0107 0x2a8c406414b819a)) (q (w 0x5ae07583dd1516 0x18ac2c7858d1205 0x29d418a86610bb6 0x1cb439988a70f56) (w 0x88426c87dd1142 0x18343f087d90f96 0x1c74044807685ab 0xdfc1b7849b0d4a))))) (q (q (q (q (w 0x198423482450746 0x49c0be818107fe 0x1aec36788e90f56 0x74439a872d0e66) (w 0xf7426c81a111a6 0x19f423240778c1a 0xb5403b880c8113 0x47c0178a9d0612)) (q (w 0x23d40e7816b1546 0x33406f814b137a 0xc420780eb0092 0x12611281a702b2) (w 0xac40f786eb1519 0x12613f86570092 0x221a07ec0cd01f9 0x5ae54e814b863a))) (q (q (w 0x26f40eb8aa3023e 0x37c066840f01fa 0x26f40eb8a8281fb 0x37c07e81c8867f) (w 0x69c024809f019a 0x25c40e8404984fe 0x188c40684d914ea 0x2e34306851f0be6)) (q (w 0x103c08f80ab04fe 0xe8c4bb409f81d6 0xffc33080150282 0x1eac093817d0302) (w 0x1ccc35d86cf11d2 0x125424187350e5a 0x68403b88d303a2 0x27c017880d09b2)))) (q (q (q (w 0xc2448f824b05aa 0x2e34075860d07ba 0x262c0e7827f13ba 0x560188225032e) (w 0xbe0f5898704f9 0x76c00a8a9d055a 0x9fc5c6898b053e 0x28c08688bc802b)) (q (w 0xaac54c891e80ef 0xf740c887f4813f 0x7ac4bd80ab910a 0x276c519809f055a) (w 0x54051807701d2 0x9fc018840f07e2 0x1a045fa40158092 0x29c53e85f280ef))) (q (q (w 0x23d407481d70a3e 0x2ac4bd89db137a 0xac40f78a8d117e 0xfc432b80150f16) (w 0x56024827f0062 0x9fc4ee814b0559 0x9fc14f8b8d005e 0x27740b5898b03b6)) (q (w 0x28c45e402f84fe 0x3a404f811e814f 0x2a04fc0a3014e 0xab404f80a793b6) (w 0x1a5a04fc0a304fe 0x88c20b806706a6 0x19141c285d30c4e 0x10643cf81650c7e)))))) (q (q (q (q (q (w 0x1c7c39380530d8e 0x125c51589e50e52 0xf743ed87f50356 0x36444282dd00a7) (w 0x3ac4bd800b001a 0xbc04f81eb0146 0x103c02480150062 0xbc05180a707e2)) (q (w 0x4340744067802a 0x19c04fc0a3000a 0x5402483f1005e 0xa7c4bd822c805f) (w 0x594007805280cf 0x28ac4f287290d8e 0x1fd40d580ef092e 0x3e1ee87db101a))) (q (q (w 0x14e2ad815f1321 0x221c192800f1109 0x3a053c0c9001f 0x25ec05381c901b2) (w 0x22643c5806705ba 0xb64005400f84fe 0x23d40eb851f042a 0x19c00789db137a)) (q (w 0x22643c582b103de 0xc40248015005e 0x2352007c83104fe 0x4ac23240158ce2) (w 0xc60dc8c68805f 0x3a024c8e91421 0x2e34411400f885e 0x77404188f480cf)))) (q (q (q (w 0x19c066840f10ee 0x7bc375408382b2 0x69c03380830562 0x186a033c27f02b2) (w 0x20e43e867d18fe 0x3a462a81eb01e9 0x156c5c68a1d0146 0x235a041c3f10106)) (q (w 0x21ac262848b0362 0x180c2e583dd0fe6 0x2e34017861e814f 0x20c05380ab8ab6) (w 0x180c441840f01d6 0x20e1f880030bfe 0x19c041878b01e9 0x47a033c5ff0c06))) (q (q (w 0x1bbc25880a3013e 0x21fc5df8b7b1912 0x224a041c87d13aa 0x156c0af861b0cfa) (w 0x20c54a833e814f 0x29c43e89d510fe 0x18740178c888107 0x20c43e89d510fe)) (q (w 0x26f2017c0830156 0x27544bd861b03fa 0x4cc029408390fa 0xc1c44982290416) (w 0x187c167897b1392 0x156c5c681dd11ea 0x22643c582b10106 0x220c033827f005e))))) (q (q (q (w 0x17fc001840f07e2 0x278a017c42f0c06 0xbc418405383b2 0xae43ef400f801e) (w 0x125c32d8a90805f 0x26c418f406785e2 0x6dc6334083842a 0x2ae136820a814f)) (q (w 0x3d626381a911ad 0x171207ec57d06ed 0x192c136814b8b32 0x1244da415f92f6) (w 0x59602d800a8093 0x1b7a0b5c2670e01 0x16427940fb81f6 0x15e42ac853c82fb))) (q (w 0x69e18086d6832f 0x8520e4c5810429 0x25ec6158a6713c6 0x746103820b048e) (w 0x3540a686ed171d 0x196c31f41fd8382 0x7044b481fc8447 0x1fd88c2))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,572010483016966175),(1,66527433515093),(7,6752269496495165317172),(8,111225861386506744799559727),(10,1148557009912299708),(11,1490997),(12,761192459464155270),(14,2535603292888878097688151082835997),(22,123157517115488),(23,136349643374647),(24,55314591963024861254811783),(26,972895731307430022),(32,628946386445513113324024627374),(34,999919528296767623),(36,279804977834523941363451052064),(41,9335097462319832473769),(42,1843241),(51,314474553190449084033284063261),(54,626465670073138378874262102169),(55,8302007711304795758740),(57,47521807583999111658370392702410997777),(58,344402312521997222101737868195732145635461),(59,136905372737705),(61,4422080338314117699579800034803847),(64,4503234736435614099234905578946695),(65,77075957791451526288629917),(66,8376937259345317296042598409322533),(67,26125390024826175387184786943403835493996145197060),(68,77682819084256840097890456),(72,8191327264458147291289),(73,7674638256168252850309),(78,1245237),(79,7822243731756700311687),(80,139104932864215),(82,837758051981418645),(83,1585320401323098129),(85,8892375574860164006024),(88,1121515609998917656),(93,131951059804241),(97,824253300950163609),(98,2352999701897524548000900513529876),(118,1013398437112283152),(120,26296165952668867930267652),(122,292183169117072673797705031702),(125,31243388785264352900794428479124277209174359908373),(126,1139543212782469326),(127,99135754568064472118321220),(138,968373436358566035),(144,7896021713497137275014),(146,633902377990376543138815877270),(155,65287861030954679141466247),(163,38388006895682650913808439),(164,1153060606586691772),(165,77380144848943670346776751),(166,9187491944945446731924),(170,314471832406320128971765948436),(173,309517956776577237110430744620),(174,287233524912174886024647409672),(175,5192923329040641060474117315535017),(178,761192459464155268),(179,544759509646406076895413289100),(181,15975389308679251820561),(185,1245305),(190,435807186105872349752217182343),(191,309517654545131346151762182204),(199,68010268423848631332905102),(200,314474553190390535588659044372),(203,9335137994716478775460),(207,881451091183207301929778053156),(211,1139510222534189209),(214,106389051208817216625811481),(228,1139541013222080686),(232,76473118411299328345014408),(239,99517413433477),(241,1031423832416747653),(244,16644489257),(253,3481957),(254,75263934121088287381889177),(262,8191327264457878585478),(269,933445177517486532621052477519),(270,103915929854108),(271,37480832969667857997201445),(272,139104932995241),(273,2535603292888619861287167127601212),(274,136346421878869),(279,125355601207437),(283,1783478785128718412),(286,86441664311034065799340054),(287,1648379043718479921),(288,1148518521837527190),(298,999917878961823879),(300,39881687919145557218458581319036354706),(304,1490985),(306,77681785940487368946647176),(308,136903762026520),(311,72845455265533976401526924),(317,137454256013490),(328,855784546058444950),(339,56494238584415860542835744492153643014),(358,14093884494344268259387),(381,139100905914525),(394,14093884494344268242975),(395,128106796458149),(398,140200551833772),(404,5192928284427612468745114502856852),(406,4686035998007800537158),(412,8264843990133075779605),(413,9408965508355497320620),(417,15385147562958430838861),(432,117661972242521),(439,224306412503116),(448,107603142224867673034735652),(449,106390084249006641569767455),(451,968374537145335961),(453,77380661434357069687201961),(455,972865490711109768),(457,887303695062114436),(458,1148557009912176828),(459,210466129132569437224426446854),(460,13577312604388730724423),(461,9187478466586318905550),(462,855784546461139112),(464,15237582624165078949967),(467,309514329740854972839673200669),(470,7969952794534355206277),(473,6235720159176139391109),(478,1843368),(480,972869339471618183),(496,3136320334185749331972),(497,983027758704023977209119293444),(501,1148538315999994054),(505,7969961814378463568008),(506,959367338091905177),(509,15385021453371428806681),(512,309517654471344368206515503124),(513,2352999702199755993894608833871892),(521,1824010081726464031),(524,3383639),(551,1013431976379195542),(566,2535588436701454094533093818335264),(567,9371954918371362455710),(570,9371954918370892693659),(595,1139531116677685405),(608,1783495277937418316),(616,1144039658134085701),(626,9408852905718818726041),(631,122609976574111),(636,86871619936289),(637,633902378470176560832933511326),(652,77380144799408473029337248),(663,59155108469967490513573168272642949156),(665,3547457),(666,5192923331761425261500518847054021),(668,16643973207),(682,10773132750418941878293),(689,136355080077353),(694,14020088513050675388461),(698,97318054715526),(699,37480722248671019093557292),(707,76171182140357687318487176),(718,37782252628212985899728942),(722,972895731106242695),(723,106390084249006641502658592),(725,128452648465125391567962180),(735,7969808679346279424133),(737,12987079847173117673559),(739,34156176249234388490338350),(740,77380587593332632860598448),(743,940942028867007175288410374204),(744,13134590744420476936269),(748,9187559531922454118424),(751,136904567357609),(754,1148557008368713906),(765,125356406153333),(794,1148555905836744852),(796,77076068480927015890034836),(798,1711436585663037499),(801,2535603290470878943056945564057636),(814,115457101795695841719599151),(816,1720444884026638398),(817,15237582626915804233790),(819,1153061709319880926),(822,9445881514501254660255),(835,2535603292888878156238794932265042),(837,9445872508950931742893),(838,218254266122244),(839,127243722573444371188432916),(840,222652312633348),(842,224851335888900),(844,126035128795223068785541180),(845,1026920776303419446),(846,37783101282031965873807396),(847,3547445),(849,636377351706831180215142916232),(851,3547409),(853,1491065),(858,1153060608666992819),(862,102762974766780527046967316),(863,59156568563266547544185103954687098884),(864,111225861386504544165945392),(865,106389051190801168849281056),(866,222109872152620),(867,3547421),(868,3383583),(870,19608161693956502602497815978887585814),(871,3547423),(872,3219749),(874,3350821),(876,7969952790685863182469),(878,116561924366473),(879,56494542803228754767896779849717686278),(880,12987016787982040137816),(881,224854020571180),(882,222657145061452),(883,107598678058756989453492260),(884,126035018123768025208995866),(885,99516339626118),(886,6235720160275651002503),(887,1148557008301383839),(888,2140029502323630850052),(889,3252537),(890,9445872508950864920789),(897,8560113501852780404871),(900,3449161),(901,3481929),(902,3514697),(903,2454463750953809599533818548191264),(904,4132570621552836050990),(905,217709342736460),(908,7969961813278951940243),(909,14020088513050675290157),(910,314466089676631058704939343894),(912,38388006850629059836379167),(913,1144031963700273247),(915,3514709),(917,131403921899695),(919,9445881522744773197999),(921,3514711),(923,8412530547011919970441),(924,14020088513050473963580),(927,132503634845865),(928,9445872513899875238061),(933,3514721),(934,77380587633869427754893516),(936,633901773527669425848832401556),(937,1080968925809049744),(938,1031423831812808851),(939,1032474637598514425730978979908),(940,3449189),(941,11806488197315359408159),(942,222855504344233872805989597190),(943,76776124413251055037677592),(944,1148518522240204950),(945,131956697145449),(949,959350843269857414),(950,1657393389933207569),(952,945889557857612048679974658079),(955,12987016787981905428505),(956,3481969),(957,56497382744171945496208457852261122116),(958,124826092412252981700476978),(959,125358553636981),(961,12215287929),(964,2031657),(965,100617462079638),(969,139650191056927),(972,3023201),(973,824258248953725061),(977,59155838735741777242160202555335680068),(978,8855464076159304409142),(991,6494042136800291659911),(1012,824246153117745284),(1035,6678405983748827086872),(1036,824258247544242204),(1037,77077876252823643182514206),(1044,689132662241525788),(1098,1008923978503233625),(1099,37783396443447944108728380),(1100,104465887043734),(1101,846776247090651269),(1102,14093884498194169839678),(1103,14093884498192558907423),(1104,103367511432038939215175702),(1105,7708157486397560813708492415868996),(1106,1720444882952806462),(1107,3416421),(1108,2810185),(1109,3416445),(1110,3121505),(1111,2535603292888878138225496202870864),(1112,314474552895283167754157989920),(1114,1144039658134380649),(1115,77380587570808037050065044),(1116,1153061709319864540),(1117,100617260679231),(1119,99516071190662),(1120,3383679),(1121,3137917),(1122,38388006981251043833643039),(1123,87421443301508),(1124,2535603292889062655211326757535792),(1125,1148557009912430812),(1126,8302007698110253547656),(1127,38388007003775639510253630),(1128,8302025742199402438809),(1129,2393611563733162676467502080507924),(1131,2393564522011669832017055712542742),(1132,2576175540340953888138649257287712),(1133,314470019017617729175188652064),(1136,1148518521434792086),(1137,140204444623064),(1139,1148518522240098454),(1140,3416405),(1141,2892117),(1142,53803065722096053100396568),(1143,2393564522011669832017055712854048),(1144,240188780625111996147993804832),(1145,3449173),(1146,1031427681043259561),(1147,1148557009912430780),(1148,837769048171552933),(1149,1720444885033271351),(1151,945862056861521402186907435102),(1152,9335025395928627650708),(1153,484581366593525060521805575663115454234660),(1155,4103816276144165773997616754870209056508084256),(1156,6715303975492518330420),(1157,9150274193224595308596),(1160,8855126288044705611828),(1161,3320765255823988736044),(1162,824256599686299783),(1163,103366241001619),(1164,117110606307475),(1165,117110136283270),(1166,990910129817165977),(1167,105015642783903),(1168,15348127969073642995744),(1169,59848580340445931772117127),(1170,9445872513898734067869),(1172,105015844151461),(1173,9445872508950931939516),(1174,2924885),(1175,107900909441594256414769172),(1176,19275915559573569796066474858350149652),(1177,12581116358017210253344),(1178,1139511323186667668),(1179,855784546259771542),(1180,140204713124072),(1182,3449209),(1184,8302007728899599098006),(1185,14093884494344268505150),(1186,116010759012502),(1187,1139534415481462938),(1188,77380587521269540660576461),(1190,8412526029114077519893),(1191,7748727257969557929808502066757654),(1192,118207768879236),(1193,824242854582861956),(1194,100615582834820),(1195,9371635123209427206198),(1196,38388007003775639376035900),(1197,14020097521897922011165),(1199,103065538353158300222816316),(1200,1715941285405900855),(1201,2576175541550174941234547688718396),(1202,954846690396545048),(1203,972861642218995733),(1204,7969754636151019479173),(1205,1135039063399112876),(1206,1013398437112299536),(1207,3449175),(1209,257520848090868998546137546760),(1210,257520848090868998546271764488),(1212,1031427681043259565),(1213,139100905971886),(1214,77682818922115706425475220),(1216,15385147574505182036028),(1217,13023964333070359429180),(1218,2535603292888472287334577115463712),(1220,63145550647122476797166260155119534116),(1221,100617461989524),(1223,2454463750953809599534917992726550),(1224,9187523506980572004504),(1225,100065759109144),(1226,2576168112700238546999185020272672),(1227,1026907584580100126),(1228,59157542118928731860879054290394054676),(1229,824258248282652820),(1230,3121495),(1234,1376309),(1235,9445746396616225054880),(1236,959367338091905181),(1237,12987016787981905887264),(1238,2535603292888472296343975930331168),(1239,314466089824209518745889587232),(1241,106389641527148872540094481),(1242,12544240884268300673106),(1243,725163659088871452),(1244,3121493),(1245,7708157486397560741648699153154068),(1246,103366375415972),(1247,99517815898244),(1248,257520848017082022251299340296),(1250,107598936367221066481573956),(1251,131956697014313),(1252,103915996954781),(1253,14020088509750529646652),(1254,2292179711696774792755625400336416),(1255,103366240018453),(1256,8458230324885248585012813404741700),(1257,99136086627472197265522758),(1259,1157562001888608368),(1260,2352999700990719471290939779293204),(1261,103366375415941),(1262,99517749108884),(1263,139104932995304),(1264,240188176162224716727684694036),(1267,1153061709319880894),(1268,12618144956902162473030),(1269,6715317457704702353462),(1270,136904768676053),(1271,108312969494662),(1272,9408965508355497320607),(1273,972895731106103391),(1274,62870636653085369849487502),(1275,240188780625143531241661005846),(1276,1126024165952250003),(1277,63475173286816934754680979),(1278,136904768675993),(1279,136904768659609),(1280,139650191573045),(1281,138550679928885),(1282,3579060210201847570461),(1283,7969709596305985249416),(1284,1720444885033213983),(1286,114852565098911132782731356),(1287,896316943107244164),(1288,15348200029416728494112),(1289,53199193175658590463164552),(1290,11806425148020893155345),(1291,131953610063925),(1292,129359674934286682879205468),(1293,14093884498192760496183),(1294,136904768757913),(1296,972895731307806868),(1297,855784546461016217),(1298,140204444491991),(1299,1153060604975915181),(1300,62870599741582824055120008),(1301,102763306749625409193877524),(1302,1026920778719633462),(1303,140754200305877),(1304,139650795937950),(1306,3121509),(1307,37783433377473435774976036),(1308,881516070503235678486193799188),(1309,968374535333134468),(1310,102762421305909871135719444),(1311,314474552157359355011298205716),(1312,38388006850642804537008153),(1313,139104932995288),(1314,3320805793169309999122),(1315,7969808689242353901701),(1316,38388006855147505353941023),(1318,103065206253218178899132484),(1320,7010587004609852932249),(1321,9372081014208897974367),(1324,75564874335441879613825181),(1325,7969952822025031950489),(1326,4686035992510107738141),(1327,7969754636150751002769),(1328,103366240837765),(1329,9445872513900143747260),(1330,14363033683),(1331,124807187701924),(1332,99136086640982995006267400),(1333,124806717800596),(1334,968391031027835033),(1335,4686035992510107934751),(1337,62870636594538024132477063),(1338,1720444884831887391),(1339,1144019321397559454),(1340,1135011021691650204),(1341,1026937271394050132),(1342,9335183005420965167254),(1343,76775202085084813036077206),(1345,1148518522441531542),(1346,2393574425531799634093971609985046),(1348,1080961229026295973),(1349,38388006855147505152417814),(1350,1144014922813980820),(1351,100617461874836),(1352,14020097521899197399100),(1353,118209782145156),(1354,9445881522745175892149),(1355,6494006103054195196039),(1357,954848893111279751),(1358,104465887043719),(1359,1245225),(1360,1080994217999442092),(1361,824246153117843588),(1362,100615985488004),(1363,12618104422856248696854),(1364,9335065929974743187604),(1365,102763306749625409194074141),(1366,7969952822021810364549),(1367,140754200305817),(1368,38388006967745192619638820),(1369,14093884498194169970750),(1370,1135007172124975158),(1371,16912711741),(1372,1148518522240098457),(1373,1148518522441425049),(1374,9297978755151536250903),(1375,100066162040855),(1376,1135032458745126981),(1377,14093884496545103724606),(1380,138553766912117),(1381,77380144799411771899838671),(1382,117112149426308),(1383,42540427933789595742189732397735125202),(1384,103366241173637),(1385,824242854582960260),(1386,12544240884268098887705),(1387,99136086640987944151187464),(1388,140754200223957),(1389,1153061709319749822),(1391,1837530776884428881),(1392,1139540462862303411),(1393,707149264137109638),(1394,2576175540340474259280834415018016),(1395,314472436869243447634991497248),(1396,102762974748767778006278212),(1397,21103847432788343848839105142306635796),(1398,1148540514956067020),(1399,1153060607593251003),(1400,1026918033095172228),(1401,8117540287063797440669),(1402,8117540287063797440645),(1403,115758115495227372037423126),(1404,14020097521898996146236),(1406,14093884496544902029359),(1408,1148557009375576286),(1409,9445881522747390484639),(1410,1148557009375445182),(1411,1139542110049312935),(1412,9298163434072474353694),(1415,9408974489713611079710),(1416,54708505568580830419976277),(1417,107600485893723258083909700),(1418,9408979020803646873781),(1420,76776087826070365852573849),(1421,1148557009375109293),(1422,8191327264458147291268),(1423,77078356066365883635130549),(1424,115154464449364470646194244),(1426,8412688192243149996164),(1427,1026939476591943827),(1428,77380661434349921385226408),(1429,2576175539736011349473519827648544),(1430,8043753310768959438996),(1431,1824027674583752780),(1432,14093884496544365264951),(1433,1121517267924459668),(1434,1148536114761842847),(1435,77078356174455570743861416),(1436,69291181921210593498186680938554630212),(1437,111225787599528250737033264),(1438,106390084249006641368006681),(1439,9297978721614351212598),(1440,8458212976799737115084156371116100),(1441,8458074323888559693652228924153924),(1442,14020088509751603462235),(1444,2352999702804366491168061698342932),(1445,14093884498194169970782),(1446,66498484090639526938181777),(1447,9445881522748665798861),(1448,959366238379032733),(1449,9372081033455855206616),(1450,1148554810352271576),(1451,4612194980717128228900),(1452,13134644787616005505101),(1453,130307430326404),(1454,106389051190798420002734111),(1459,140754200223897),(1460,123709689569425),(1461,1139511323186667673),(1462,846776247694631065),(1464,139104932864216),(1465,140204444491992),(1466,9335178533710866424028),(1467,9335178533710396661980),(1468,100617462005910),(1469,139104932864153),(1470,9335065929974743072916),(1471,1693419988264484949),(1472,140204444491929),(1473,824256598411124871),(1474,65288746569249658001080455),(1475,7969817696441138839687),(1476,103367696007569365969592342),(1477,309519165813126866775161995317),(1478,1031424932129874068),(1479,716156463525970052),(1480,118761685434515),(1481,972864940955279495),(1482,2353009607231375138921232638148628),(1483,7969961801733609947271),(1484,4482704705576210023342435077455894),(1485,972865490711117959),(1486,170160791926406762045179126039182974386198),(1488,77078356052833641457639596),(1489,9335178527112722612397),(1490,4605276766547374598339218445303158230772858924),(1491,990912328840544404),(1492,12986944725439730024479),(1493,824256600089026713),(1494,65287897933450025815294084),(1495,140754200436965),(1496,140204444623077),(1497,5903665252851260727429),(1498,52896666541324006669254792),(1499,14093884498192559169598),(1500,972895731307823254),(1502,139104932995301),(1504,19275996696640531701773557191911440404),(1505,1031424932129906845),(1506,1031423832416821381),(1507,7969961830873688367239),(1508,990910679573217413),(1509,1135037410910355612),(1510,54709649410832983379918876),(1511,887312492832915590),(1512,66498779337639292866560134),(1513,12987079838376353505309),(1514,9445881516150320652447),(1515,1031427680908943508),(1516,14020097521899197399069),(1517,9335178530960543547549),(1518,972895731106570390),(1519,1121518367436087446),(1521,6235715653377287422097),(1522,972894631594926228),(1523,9408960992110882447510),(1524,12986944728738600517663),(1525,140204444549345),(1526,8191327264457945718919),(1527,1121518367436087431),(1528,1121528813937500376),(1530,140754200436905),(1531,140754200338601),(1532,9335025395928627650713),(1533,1139528917520195737),(1534,968373436022988947),(1535,8302007728900203028615),(1536,1657386792662138897),(1537,1121528813467664553),(1539,15790975940827720417333),(1541,13872496543863466139736),(1542,999919528296767638),(1543,100616455241875),(1544,8302007697010741919892),(1545,1148557009375502556),(1546,140204713124056),(1547,140754200207513),(1548,140204444623080),(1549,13826056359),(1550,9335065929974743187652),(1551,1148557009039925461),(1552,959366238378950809),(1553,972885831676248197),(1554,9371954918370355814558),(1555,86321931657350),(1556,1121528813736091801),(1558,86871083065377),(1559,1842018980395655174),(1560,1032479775975951629076266516540),(1562,16107118697),(1563,9445881522748464226476),(1565,9445872513898734149806),(1567,289955472827329395325251849783807281266776),(1568,8302034750497363517593),(1569,5866753748655930482824),(1570,1445725307562287135),(1571,596759038729728526199278665860),(1572,2535603292888472296343975930101789),(1573,309521886338924840862032855069),(1574,1031423832416788613),(1575,959366238378991749),(1576,968374537145360519),(1579,72846082459332233862955144),(1580,9335065929424987136153),(1581,116010624778388),(1582,140204444623017),(1583,130306356584580),(1584,14093884498193632993367),(1585,9372081033455855272160),(1586,1376377),(1589,594282856124500891624589729940),(1590,12986944728738331992096),(1592,1837521980522930254),(1593,5192923328738667914020240177209492),(1594,977398225181523992),(1597,15385039471619571621970),(1598,8560113505701406646407),(1599,136904835407972),(1602,136904835407984),(1606,1474681),(1607,12215058553),(1609,72544367720448565267652758),(1615,9335137994714465509540)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753261,get4 s2753261 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753261 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5341508b9b0241 0x118406a81fd038e 0x7f603387ea8243 0x212c1ee840f0242) (w 0x80430f41219702 0x11840e380d5027e 0x212409081fd045b 0x4865c083dd1096)) (q (w 0x25a41508b9b137d 0x7f623081c701aa 0x4fc5cd82830031 0x41c46640198542) (w 0x2c13ec05b0497 0x6406480d905ab 0x19c27f87e5136e 0x6623083dd1492))) (q (q (w 0x2834446855d0c3d 0x1c9c3cf8b8108c2 0x176c2d542d9936a 0x159c4da82d90e4a) (w 0x643fe888d092e 0x300c5c083dd067a 0x92c409401988c2 0x16c20c88c10ee2)) (q (w 0x3641ff800b0e3e 0x18441ee80af0192 0x7f400c88848497 0x4e45cd8b8e8033) (w 0x24ba0fec9b70fca 0x1fdc0fe819f015e 0x300c27f833d00ce 0x7f61ee8a4908c2)))) (q (q (q (w 0x1ff444684970d39 0x7f62308c0303fa 0xb660e086ed1759 0x2af452983191509) (w 0x1fec12582d91026 0x8b40fe8ac11126 0x184400c81cf03b6 0x103c2308b810242)) (q (w 0x662908225001e 0x189c314857102b5 0x2724111817f0476 0x48606a82a305ba) (w 0x210a0adc9c51419 0x157405541fd801e 0x51e24481468157 0x8b60fe801910da))) (q (q (w 0x30c4090870701fd 0xf7419e886d0912 0x48606a82a305ba 0x2d5c4438c5d1101) (w 0x8b409081cf10da 0x1fc2090c019044a 0x19e1ee814700ce 0x1c9c0fd879f02b5)) (q (w 0x21bc4da85670e4a 0x21d43f88c5d092e 0x594105415b867a 0x8a40068c85045b) (w 0x8ec36a821503aa 0x15bc296891306de 0x189c31485670ae2 0xa0c111817f0bb6))))) (q (q (q (q (w 0xa8c15082dd0502 0x1c940fd822503ee 0x1c1c07f83dd136a 0x3619e84891682) (w 0x8b62ae873f0459 0xb7414e82811102 0x1c9c3cf8223141a 0x9d43e3424b936a)) (q (w 0x4cc105888118ba 0x5741e28c850c3e 0x15c436a81d50026 0x2d64296836f0ace) (w 0x92c2ed86270a52 0x7dc00680c901b2 0x26d439281fb044a 0x2d0438380ff07ba))) (q (q (w 0x1ff2006c33d0912 0x1fda009cc5d05e2 0x176c111801305e2 0x340e7869d0a5a) (w 0x12244da872503f6 0x8941ee833d02b6 0x7f400c812100ce 0x4e0308164801b)) (q (w 0x272410a828116d9 0x19e0d880488033 0x202a006c00d1109 0x14f2090c00b0202) (w 0x2aa0adc53f12d6 0x56a055c22d00c2 0xa0c05588770ab6 0xa844e482f705fa)))) (q (q (q (w 0x2ae06a82a314d6 0x89405581dd10ed 0xa045e540ab801a 0x2f5c53582a10a7a) (w 0x28720adc1dd0ab6 0x3ec515415d98fe 0x12fc26188e90832 0x142447787450e86)) (q (w 0x3ee24b861107ba 0x28ac31f86270dbd 0xd4c1aa88e91156 0x6c428480fb0e8a) (w 0x21fc62e88790786 0x125c0ae886b028e 0xa8c0ad82dd0fe6 0x64443f415b87ba))) (q (q (w 0x28720aec3dd0fe6 0x7565c0815d0ab6 0x31740d889ab10f1 0x51c474887f0e8a) (w 0x1fcc43584971456 0x6443f841fb87ba 0x23a0fec3dd028e 0x150c1a683930712)) (q (w 0x8a432282790aca 0x2c0f6803f05ba 0x1a8c105820714ce 0x187c30d81330262) (w 0x156c06c80c91762 0xff4393879f110e 0x7ec0fe886d0912 0xfc40ad80af03aa)))))) (q (q (q (q (q (w 0x34055884307ba 0x4e2098c00f044a 0x56e40586ed0242 0x7040ad80af02b9) (w 0x2e0443f8a491016 0x189c624415d88c2 0xd5447486df097e 0x142407d874506a6)) (q (w 0x31740d888790786 0x7ec435814710fe 0x76c3f9849702ba 0x2ac421813103ba) (w 0x34112800f07ba 0x3544e482a2801b 0x3600688848157 0x3600685ff1109))) (q (q (w 0x1fd4033c48b00cd 0x21b41ee80fb9102 0x57619482a28263 0x2dec0d3855d0261) (w 0x7544ef813083ab 0x21b2098c1a716f6 0x4c443b40fb81f6 0x2afc0cc871c8263)) (q (w 0x4de09b8b9b101a 0x180c3d1892d0ef5 0x2e942b5853083ab 0x1d143a18487114e) (w 0x6dc4d9804915ce 0x185c104826b0f82 0xf74262830f026e 0xf0c19e86110c06)))) (q (q (q (w 0x221a09bc1ed00b6 0x75409b81fb8ce2 0x645b682830016 0x21b444080fb0602) (w 0x76c0eb81cf07ba 0x34112800f067a 0xe542c288f68033 0x8845bd8018826f)) (q (w 0x89400681311086 0x23ac4da4019801e 0xf743fb848b17a6 0x7f647585c283ab) (w 0x21b4440848b0b85 0x1d14116c8870fea 0xf7419e83ff11d2 0x88409b82210c06))) (q (q (w 0x2bc06a829b16f6 0x3409881d70032 0x14f200cc877044a 0x4c61518a6b0c8e) (w 0x4c09bc1dd03a1 0x642ad87550027 0x36217800d044a 0x210c00cc2b90fb5)) (q (w 0x36006800f03a3 0x317a007c6031781 0x92e29f853d0052 0x23e213cc2b91085) (w 0xb6614f82a30502 0x235a0bec27102f9 0x1b145d241a38346 0x7d612381f485ef))))) (q (q (q (q (w 0xdda183c00d1061 0xfe218cc4a3095e 0x176c50c431f949a 0x17fc1fc831f0e4e) (w 0x131c0d143298ace 0xcfe2ed89028347 0xd361d0870501fd 0x57a1aec4611805)) (q (w 0x1564009415f8796 0xcf418f40138eaa 0x12842568376863f 0xda616087de86cf) (w 0x301a1b6c2b5108d 0x181c55584970e4e 0x5340758a8a86f3 0x2fc03787f7101e))) (q (q (w 0xdee23083dd015e 0x1bc09e80c702c9 0xdfe0e389690212 0x29d43d388e90d79) (w 0x6443fb837f101e 0x118430383dd06f6 0x28da1bdc88d142e 0x181c35e82eb052e)) (q (w 0x1ce43ce88f307ba 0x421bfc30705d6 0xdfc1bd401184ba 0x2bc007437b860e) (w 0x25a44ab833d0272 0xde43fe81c7056a 0x176c312888d0ace 0xc1c1ee846106f6)))) (q (q (q (w 0x1a0416087dc86f3 0x2ac43f1437b860e 0xa3c04283fe86ff 0x1e74479837f052e) (w 0x1f8c31287390f2e 0xbac30383dd0582 0xdea147c307010b 0x1a0433c8379010a)) (q (w 0x13442944085860e 0x159c39c879d0eb2 0x174c2ea860d111a 0x1a0433c8607010a) (w 0x894442830705d6 0x5345cd8952810b 0x1fcc23081c712d2 0xa3405780bf129a))) (q (q (w 0x31c0b288cc86f7 0x25a4405815b0212 0x1d74208415b838e 0x1204474896f07fe) (w 0x3dc3d387a90926 0x2a2c46284d901e6 0x1834230815b14ea 0xf740c887f30c4a)) (q (w 0x56c16087d882b7 0x19e443f837b05d6 0xc1a0b2c3070c0e 0xad442041918582) (w 0x21f4183816506ff 0x2162178225010a 0x1f6a0b2cc0f0015 0x156c30f84610322))))))) (q (q (q (q (q (q (w 0xa4648f82908323 0x21611281910109 0x26b20c8c53901e9 0x3d40d483858ba6) (w 0x2a444ce88a08727 0xe8615a883e873f 0xe7e24484c5073d 0xe8e30686111095)) (q (w 0x221a1c9c4c70725 0x181c175886d073e 0xf263068886874b 0x181c1118625110d) (w 0xfbe1ee8489060e 0xdc3ce83970d1d 0xf7419680011522 0xcb624482eb0c0e))) (q (q (w 0x21b419683ef10fd 0xbac15283c9074a 0xcb21d2c123060e 0x13141cf8a9112c2) (w 0xc1c17586071402 0xe841d184890246 0xe860428307074a 0x19dc19e83291101)) (q (w 0x2fa21d1c3dd0912 0xe8c43643a5898e 0xcf443b43a390ee 0xfde38389d287df) (w 0x89404283a30741 0xe8e16087d68743 0x105e1d08307010a 0xbac303832d073d)))) (q (q (q (w 0x1f742b3817e865b 0xa9419687e30cee 0xb0424482eb07ba 0xc1c1608993060e) (w 0x5fc2e9822282ff 0x105c24482c10fb2 0x181c1ee82eb0742 0x244a0bfc225060e)) (q (w 0x2fc0aa439f848a 0x5fc44243a18c0e 0x3fc45488a082ff 0x30bc3468c71046e) (w 0x3fe24380b50182 0x203211bc08510d9 0x3ac1c984178212 0xf7430382eb0912))) (q (q (w 0x187c20783f108ca 0x6e41d943938ab6 0x281400587f50767 0x203447383c3050e) (w 0x1842c344319102 0x14fc29e800b0722 0x118e38185ef050e 0x9040ec87030861)) (q (w 0xff400d808688d3 0x1b3c4748c31066a 0x3dc31386290a66 0x26b43a7874501e6) (w 0x6a41c180f5074e 0xabc1848469098e 0x90410b81d908c6 0x181c1ee88871762))))) (q (q (q (q (w 0xe4c24482eb0ab6 0xcb4042822502fe 0xc1c11b82c1054a 0x187c20783f108ca) (w 0x214112817f0ab6 0x1c0c1d28430810f 0x1e7c0ec87db0e96 0xf2431f8bb10482)) (q (w 0xb041c980870ba6 0x21430382370912 0xbac112817f0ab6 0x18444214085860e) (w 0x21400b8306810f 0x244a042c42f110a 0xca207ac4930902 0x230c50d417f867a))) (q (q (w 0x83c09242379522 0x23ac28041258482 0x2145fa424187fa 0xa3c3ee4329844a) (w 0xdec0ad428f86f2 0xbac14787d910fe 0xca41e483070c0e 0x56e042822517ee)) (q (w 0x56c1128b810fb5 0x156c1bc837e82b7 0x21418384610c42 0xa3e1838993044a) (w 0xa3c4c98b810449 0x56e194815b060e 0x2140ad8aaf0fc1 0x56e18382c1044a)))) (q (q (q (w 0x21b4440848902fd 0x2fdc43b832907ba 0x22140ad8085044a 0x56e24b87c8810b) (w 0x852042c42f0109 0xd8a0bfc27104d6 0xf1407f836b0066 0x3fe1ee833d136a)) (q (w 0x65a147c2950001 0x13ea194cb770bce 0x19f4436432d863a 0x7ea1b5c225010a) (w 0x214112836b098a 0x2f8c07f87c086f3 0x2bc1b583070212 0x1cc4385872d11d2))) (q (q (w 0x18343ed83791142 0xdee0db89b281ff 0xdfe0848be30f81 0xdfc4a6855b1321) (w 0xa3420783f101fe 0x214112867d060e 0x1d207fc80d015e 0x2f8c46385c308f2)) (q (w 0x1fac4018063037e 0xdec07f87b70fa2 0x19ec14a80011102 0x2bc1b58085044a) (w 0x10643a18307017e 0x3fe30683791142 0xdea14ac35506c5 0x104420c837f0e86)))))) (q (q (q (q (q (w 0xf740bc8397006e 0xd5640680af0c1a 0xd544018be30f6d 0x1d0c1bd80eb015e) (w 0xe5c01b84110832 0x1f6c1aac3dd0c1a 0x89433d8881051e 0xc1c1bc836b010a)) (q (w 0x19ec44040ff81fe 0xe4e04282250707 0x60433083bb073d 0xc4c38e831505ce) (w 0x60630681a90002 0x9c40058c7f18f9 0x1f041d980c7067a 0x20341bf82910fea))) (q (q (w 0x1d21bfc7db082e 0x1d603188c701a6 0xdec0c0837f1085 0x121c24582250726) (w 0x1b3c1b588d308f6 0x1eac20c87430e6a 0x1cb447483ff0e66 0xf7430683791142)) (q (w 0x60607f83070c0e 0x25cc0628a4512e9 0x2c02581b70132 0x2f8c01881350f82) (w 0xdac183860707ba 0x2661d981b906f2 0x185c63e82270e05 0x31c005805b027a)))) (q (q (q (w 0x6e41d983c30132 0x8941b582910fea 0x266183836b0742 0x1b8c1a285770021) (w 0x141c56f83bb0d2a 0x1c7c3a1877307fe 0xb9c16f8487174a 0x3dc07980c515d6)) (q (w 0xf740d480010626 0x21431b83070c0e 0x316306837906d6 0x210c3ed80991019) (w 0x89433d8881018a 0x60407580ff010a 0x8940428671110e 0xc1c1608307056a))) (q (q (w 0x3165bd886c8133 0x1f6c2628085044a 0x1f6a07fc3070172 0x89404280c5818a) (w 0x186a0c0c3070172 0x89e04c8225190a 0x23a43858295054d 0xcf41ee872d0e62)) (q (w 0x22841478354852b 0x21dc19e834d052a 0x3fc18380b917ee 0x6041e182250132) (w 0xc1c15a860d044e 0x3fe18380b90fb6 0x21411282c10189 0x85c17b4181860e))))) (q (q (q (q (w 0x121c23d82910dca 0x2ea42e180eb101a 0x23a414a87451142 0xcf41ff834d0e3e) (w 0x181c4218bf710ee 0x3fc04c8225060e 0x89c0c083c3098a 0xc1c15a83dd0c1a)) (q (w 0x496084812481ff 0x1d3418183730659 0x1243a284791672 0x49440681a91752) (w 0x1fd419e83c30c5e 0x21dc64287db110e 0x103c1108bf70c36 0x3ea024c4ff07ba))) (q (q (w 0x2fdc024887702b2 0x210c27f83dd0442 0x48c232861c8093 0x13fc20783f10092) (w 0x21411281810093 0x1942042c0ff0132 0x1e64283409985f6 0xad404240fb8b5a)) (q (w 0x7f41fe40ff860e 0xec456d412587ba 0x1ad20c0c62f0cd2 0x7f6151829f0a6e) (w 0x2c2f785ed13f5 0x89e12982b2844b 0x244a007c33d001d 0x163419f42538b1e)))) (q (q (q (w 0xc54330865f0b1e 0x20742a6886a852b 0xbde3a28500854f 0x170218aca590429) (w 0x16d461b432d8b32 0xafc418433f8afe 0x166c4f34345903e 0xd56084813c869b)) (q (w 0xc520e4c6330391 0xc563298581123e 0xbec32881c90ca9 0x6060c0834c8393) (w 0x19521a6c2cf0609 0xdae17d82150b06 0x27c21bcc6230c99 0xdfe19281091926))) (q (q (w 0x31321c9c27f189d 0x15242e8439784fe 0xe9e33f85c8873f 0x67a1cdc4510735) (w 0x2724041419f8bfa 0x1b60e3806c8107 0xe2a1ddc5fd1419 0x16dc19f438b8ce6)) (q (w 0xf260d4871c867f 0x1dc2218c5ff1861 0x10b40aa44638c1a 0x206004808082ab) (w 0x2e8200ec6010039 0x182c4c74469841e 0x126e3018930892b 0x57a24ec5eb11fd)))))))) (q (q (q (q (q (q (q (w 0x10e40d1415f8cfe 0x1d60dd80748347 0x245a039c19b00e5 0x145ad419b8602) (w 0x17c4205853b17a2 0x12d414f85eb0ca6 0x128e18080e30546 0x1b2257c67d145d)) (q (w 0x6ec0be406d8962 0x2061ba808082fb 0x11b2077c0ef0345 0xbec18a41a38bfa) (w 0xc5619e8a3c8377 0x2a5418e858111ed 0x19c4397839d166e 0xd14443846d84fe))) (q (q (w 0x13461ee8b48899f 0x135615b82c50fa1 0x98440f44f3903e 0x552267c4cf09ef) (w 0x21b443b87f50c06 0x290c232851d96d6 0x210c1f88bbd081e 0x7560ea886e8a57)) (q (w 0x2eac48f897b12f1 0x75443c453b9446 0x18ac2e3800e83ab 0x198432f858f0bb6) (w 0x3e18a871f1182 0x3c0e781a703a9 0xd4c2ed862d0936 0x106446084110cbe)))) (q (q (q (w 0x18341ee83150e3e 0x3ac44c8842801f 0xc5438f8419082a 0xc2415b860d07ba) (w 0x131443b833d001e 0xb144e387db018a 0x3e1de82b70a56 0x5520eac5531101)) (q (w 0x8b43fa87430cc6 0x1834062884316d6 0x9fc29d41558cae 0x131426c883f1012) (w 0x9fc511880c845b 0x55442183090626 0x14ac00787db045a 0x207c16282b7077a))) (q (q (w 0x3fa007c345099e 0x14c10a41558a8a 0x6ee0dd85e70c66 0x2642116c67d0c35) (w 0x8b420783f10246 0x221c0aa89388937 0x55424d44cf801e 0xe0e1c1861a8937)) (q (w 0x6ea295c1550a92 0x22020ddc291041e 0x6ec406453b977a 0x2a9c5d480eb0377) (w 0x1c7c47484190e8a 0x2ea420b81ba8a83 0xd7c4f484190e86 0x1fd423c854107fe))))) (q (q (q (q (w 0x13141e183a1024a 0x181c306815507ba 0x21dc29d8831018a 0x103c0aa861f08ca) (w 0x210c1f8849b0a56 0x49607f8155045a 0x133c09282b51061 0x4cc0444125801e)) (q (w 0x7745fb81310c3e 0x14ac07f4089826e 0xfc4207808910ee 0x3e007812502aa) (w 0x3a092c2b7107d 0x1f7a007c883085e 0xb143f34131858a 0x4ce0578935016e))) (q (q (w 0x1834262848b11ad 0xf7409987e30f92 0x1f22099c0af126a 0x4cc09bc1b1036a) (w 0x1f5a099c0eb0672 0x2a320ddc433085a 0x6ec05789350266 0x4ce007834509e6)) (q (w 0x10643a18bd31031 0x18dc443860d082a 0x1c8c54680eb07ba 0x2bc5468109081e) (w 0xc4c366886a8377 0x18340ce839709b2 0x21d43f8800b1012 0x40c08681090376)))) (q (q (q (w 0xd145b58a8d01d6 0x13dc099800f015e 0x4c44104133885e 0x1d1463d88768377) (w 0x8b621683dd0a06 0xce63388b2904c1 0xce40fe8a9504c1 0xd1400780af0c36)) (q (w 0x7f640f81330ce2 0x3ac0c841bb8376 0x1fe44ee848b1506 0x2aec5b5827f1022) (w 0xd1400780af07ba 0x208409981e9085a 0x4920c8c1bb03fa 0x21c440e834508da))) (q (q (w 0x1fd2092c1330322 0x492099c831017e 0x2e43ed4125877a 0x31205cc00f1062) (w 0x48c30d85450092 0x49405c82b503f6 0x186c2a280848093 0x14a062c2b5024a)) (q (w 0xc414883b3044a 0x4cc421880d082e 0x49405c800f015e 0xc4147886c8063) (w 0x3c440854910ee 0x1514062867b0092 0x20c415a8125010a 0x3e21780b916f6)))))) (q (q (q (q (q (w 0x1fd40d8848b0459 0x15240064031898a 0x22414688770706 0x49400783f1081e) (w 0x36217812502aa 0x3e12f825d0dc5 0x220a024c97b05b1 0xae4423400d801a)) (q (w 0x1ffc2a6880a80a7 0x2262f782ae810b 0x3205ccc650019 0x42404440c58586) (w 0x3160628830824b 0x30dc1d8847306ed 0x2c6c3398b150716 0x9fc28f88b50bca))) (q (q (w 0x64615d8a2c8267 0x2e400680030266 0x14743ed4133818a 0xc20ddc00d0592) (w 0x3140dd80af126a 0xc0c8886d0266 0x28c3c54031801a 0xc044bd802901d2)) (q (w 0x327c64788f5171a 0xfc4018801303ba 0xc606280b9001a 0x4ce4bd8aef0429) (w 0xc0c8c54b10ed 0x57c1bb41bb801a 0x128425685e714c6 0x6ec0ee8329032e)))) (q (q (q (w 0x2e406280310cfe 0xc461a80028063 0x18c43a6400d801a 0x33c1f489008063) (w 0x316013840c8173 0x57e31787411171 0x23a0cbc3110cb9 0x62e0a7818b16d2)) (q (w 0x1fc0ca83a90129 0x1294259837680ff 0x6ee1248214812b 0x62e03481bd0315) (w 0x262067c0cf0015 0xd1c1bb4099896a 0x7ee306894e837b 0x3de34680f707c5))) (q (q (w 0x23a0feca310ea5 0xf441bb408f80f2 0x12a428d89a70dea 0x3072112c67f08ba) (w 0x1784297422d869e 0x11d40ca424987b6 0x1fe03e807f031a 0x147c18282d10be5)) (q (w 0x12941f38c1302be 0x194404c862f09f6 0x13ec4f384a50b2e 0x17a420240998c5e) (w 0x26618e8098832b 0x97643882c71039 0x2df42f88c4f069d 0x12a422e88d101ba))))) (q (q (q (q (w 0x12a45e4822c84bf 0xa3e05180e6845b 0x4ca116c5e90459 0x123c28442918d16) (w 0x26441342d9877e 0x636169818c8133 0x102a0cac1950ca1 0x424546430581ba)) (q (w 0x3cc07b432981ba 0x15c09a40f387c6 0x12d46358bda80af 0xce640d883281ef) (w 0x20e4339815f0131 0x20cc48880488133 0x1f940848be282bf 0x2f8a1a2c7eb0f62))) (q (q (w 0x29d4443407580ea 0x14b407585db1506 0x21dc1248341082a 0x73c06e871301e6) (w 0x9262fb887681e7 0x1852079c60b01e6 0x229c3c382498492 0x9fc61089dd01e6)) (q (w 0x2304421883101ba 0xb0c15d860b0832 0x11e428383b718da 0x922079c4370a06) (w 0x10dc30580f30f0a 0x206425187ea81e7 0x18dc4608a750132 0x5e423c84ff081e)))) (q (q (q (w 0x17dc25187f28133 0x2643c286150bf6 0x3cc23f84671052 0xb0c15d860b001a) (w 0x82204cc4370a06 0x18c13581eb0abe 0x3442287c302be 0x2032079cc650c26)) (q (w 0x12410781eb0186 0x264421883101ba 0x141c1e183c501e6 0xb0c15d8c65086e) (w 0x1d1c49e82488133 0x26621b860b0132 0x128c40080750f69 0xb0c4148345096a))) (q (q (w 0xaec0d481b1036e 0x1d6632800d0132 0x77406e898b1085 0xaec03a8c65191a) (w 0x200406e804880eb 0x1f040df837e8133 0x2002061c4bd1086 0x122079c803162a)) (q (w 0x2c0c5ea88271212 0x11a2079c67301e6 0x200c400809904fe 0x1de460080c28133) (w 0x18544f8878d0b16 0x10dc30585fb104e 0x30e2638339097a 0x18bc0618abb1085))))))) (q (q (q (q (q (q (w 0xb0c04c800d01e6 0x1d425e84c70576 0x1d4262888718ca 0x319416180988187) (w 0xaec03a84c7097a 0x3416180f28133 0x9343df800a81e7 0xc9c4be866f0696)) (q (w 0x7743aa804902ba 0x12631788271212 0x24dc4fc828504b1 0x4244f88125055e) (w 0x3cc1618049064a 0x3194006862f0132 0xaec03a84c7097a 0x131444340498186))) (q (q (w 0x323a024c0750092 0x1243ed4075854a 0x2662fb86148093 0x2112024c2c90091) (w 0x23040fd40c38aa2 0x4c51640f38832 0x12463282bb0fa2 0x30a009c2c90f06)) (q (w 0x4e02480130576 0x812061c1910091 0xbe44bd873f03d6 0x30c64681dd11ea) (w 0x4c024854518ca 0x4c61a80488027 0x2c5c386aa8027 0x2c9c5be85f10692)))) (q (q (q (w 0x20c406e88d104be 0x11742548c650586 0x126009886d0fb6 0x77446885f11841) (w 0x1f6c02482c31062 0x4c43684a918ca 0x84c14840138592 0x30e2f480f68093)) (q (w 0x1ec207bc43510e1 0xa52092c1b1036e 0xebc2cd415d9286 0x152419e8b4282bf) (w 0x9ac509820283f7 0x71403481db0156 0x306c159421380c6 0x93620e89448493))) (q (q (w 0x14dc118833f0b09 0x2a544de88f7072a 0x116460a42598c36 0xa5617a89ac84bf) (w 0x54a193c4910345 0x60c05482d302d2 0x1bd41ec41698ca2 0x303219cc37306ea)) (q (w 0x18c40b4c94702d2 0x215a19fc4a10a2e 0x60c60643398672 0xce40068865128e) (w 0x128428b81c30a2a 0xf642dc86208673 0x1284326837306ea 0x145419c83418c62))))) (q (q (q (q (w 0x70e25085170386 0x3400982c90fa5 0xd1616487d48673 0x7040e18339181a) (w 0x60e25085170306 0xce40c189470689 0x128428b81c10386 0x54c02487828307)) (q (w 0x251c60680a90222 0x72c1ec81c70306 0x12841ba85150a2e 0xaec41e404986e6) (w 0x229c5894153963e 0x20f43c381eb040a 0x182415d8b7f18ca 0x16f42dc815310d2))) (q (q (w 0x1a2c099864d0aca 0x152c19e82c31056 0xf645bb804910be 0x18c41b983750396) (w 0x3425085170a2a 0x341a240498bf2 0x145c318804902d2 0xf541a040498942)) (q (w 0x16145fb83bc8267 0x194432682350266 0x18c41b9833f10ca 0x12400684a10a2a) (w 0x11dc16980a48093 0x128431883e71552 0x145c318865110a6 0x137402481830942)))) (q (q (q (w 0x19042e686448093 0x109423984fc814b 0x10fc2014133884e 0x194c317868482a7) (w 0x17c421041698caa 0x20f4006883a8307 0xbc4414829e8387 0x2169c28d05ba)) (q (w 0xbac000433985d2 0xd062ad89a4867f 0xef21a2c2c10fa5 0x1154601434797ea) (w 0xdc41c480408693 0x34009884e8083 0xd7e2788aec8697 0x2921c1c6710301))) (q (q (w 0xcdc293840d08f2 0xe2e057813e8713 0xf0c24481fb05ed 0xe5623e8b4485ef) (w 0x25021d0c4ab0819 0x2e521d8c4570216 0x10fc17b43b38c06 0xf8e228840885ef)) (q (w 0x102a20ec4890a01 0x1a1a205c4791236 0x7ec1fb44678bfe 0x11741d041fb8786) (w 0x13a40e080808743 0xfde0f782028103 0x17742ed85cd063d 0xa7a234c63b063f)))))) (q (q (q (q (q (w 0x125c588446d81ba 0x2f9418b840888e7 0xe92204c2a3062f 0x14d430c43a5885a) (w 0x103445b85e90722 0x1b9c1fc4475880e 0x11de30188e9114e 0x11fe1df848d0a11)) (q (w 0x232062c02b0189 0x27da1d5c0970756 0xf8a247c4c3076e 0x9e1f2802b004e) (w 0x5ba1f1c1b10e1d 0x55a24dc0a30152 0x35c1d0447188e2 0xfa406884068743))) (q (q (w 0x836273820c8943 0x2b32252c4af1109 0x2e6c09f84070046 0xe860e384ab0742) (w 0x12ce1b883750975 0x101a267c4c51655 0xfc423c84911052 0x227c46183ba89d3)) (q (w 0xc7c23344f38c4a 0x3d62c680f489ef 0x39a27dc10b0279 0x26e456a40e7800a) (w 0x113e08d844e89fb 0x2d5c18f81f91191 0x17f41e185530912 0x17fc26841f98ace)))) (q (q (q (w 0x260c28044d18912 0x14762ff84890a2b 0x2602293c5e11641 0xa24056452b8ba6) (w 0xfac022835a815b 0xa2618988ce808b 0x13e028804f0d19 0x1d12028c30f1661)) (q (w 0xaa4214435b8a56 0xdc461242a98be2 0x16542788b0087d7 0x165c61d8b0489e3) (w 0x14ae339862f1602 0x14b626483b70a01 0xac2038c23300e1 0x2ab2119c287022e))) (q (q (w 0x1a0c56c40db81b6 0x33e07080ce8a5f 0x2fbc5ef80a30015 0x90c166859c8147) (w 0x386312865f1696 0xdda073c00901cd 0xaca166c4dd09c6 0x19cc5a744dd8cca)) (q (w 0x30ec12b86668a6b 0x2cca12bc62f0cd6 0xf942288bc90146 0x14de1db8b5c8147) (w 0x189424886010529 0x14ee63a8406852b 0x150645388ab0b9d 0x23a419e85671331))))) (q (q (q (q (w 0x8a40dd454b914e 0x6c462541bb859e 0xe562fe83948a9b 0x63a2a8c2f10fd9) (w 0x21920c7c14f09c2 0x1f52226c43d089a 0x2022270c7d3001a 0x21922a9c7bd034a)) (q (w 0xca22b8c857001a 0x41c02b43299576 0x2edc1218b4a80af 0x7042308354820f) (w 0x3de21d80f68ae7 0xdaa227c4e7089d 0x19c412c436b896e 0x2662a3809884b3))) (q (q (w 0x1020fdc43f03f5 0x10b426840418722 0x123e1a9848e896f 0x7e223bc33d08ed) (w 0x180c23441f9887e 0x774381800a88d3 0x20c40c88755072e 0xaec0b988430a8a)) (q (w 0x13461de80030586 0x29e20a7c14f06ed 0x3442844e7841e 0x1b0a2bcc85f0aef) (w 0xad407843bf877e 0x1d1447483f90036 0xf742d38b4911ae 0xeea00dc489085a)))) (q (q (q (w 0x43c00540f18c4a 0x4f401e820c8777 0x42c1d884570382 0x9be1ea826e841b) (w 0xec6006801310a5 0xc52036c06d1061 0x297a2bfc3dd085e 0x17ac47345818396)) (q (w 0x23a44538a388b0b 0x162e2e689948b0f 0x23422cac65718c5 0xe721f3c3e7093e) (w 0x8462d449f89ce 0x283a06dc0dd01b6 0x165e13f80d90192 0x41a02bc1bf00ad))) (q (q (w 0x124c2334107898a 0x1cac1ce44678ade 0xd261a483bc8927 0xc4c0d484cd1329) (w 0x187433282488b3b 0x6c417883268b47 0xd0c3a283be864f 0xefe2718c408687)) (q (w 0x141a0d6c4910359 0xdf431d45a7876e 0x21621bec48d0a02 0x19fc4a4448d8916) (w 0x15de00985768b53 0xff22d5c6351061 0x18944b145ad8912 0x12de26284b68b5f))))))))) (q (q (q (q (q (q (q (q (w 0xb9412180370de1 0x2d4060899505e6 0x189426788d911ae 0x131425b860d135e) (w 0xde24483dd0c0e 0x288205ac4ed1819 0x134442d40c1979e 0x13443f6424390d2)) (q (w 0xe415942e58fde 0x134442942f38076 0x22722dcc8610b6b 0x47c54645bd899a) (w 0x12443f6411f87d2 0xec443045c38912 0xd2e1a5885c8763 0x25922bbc57710bd))) (q (q (w 0x3442e45c78896 0x173e1ee8a8a8b93 0x13da234c9b908d1 0x108227bc5670a92) (w 0x13dc1a884bd07b6 0x7ee24481fb05ee 0x1bdc460879302b9 0x13da0aec6f9114e)) (q (w 0xbde1ee8489085a 0x11a2177c2ef0dc5 0x159c24b8ad5088e 0x1fb400687ee8843) (w 0x229c455898888d3 0x5ba2e8c5670bfa 0x17f4428447188e2 0x10b42d645e58bfe)))) (q (q (q (w 0x3444285ff07ba 0x8d611a85888bcf 0x16261f284510809 0x14522f6c8ad0149) (w 0x100228ac47d0c4e 0x1a7c3be82990a4a 0xbd431f87a10f2e 0x2fe2ff8497017e)) (q (w 0x159c24b831f0039 0x17fc111401d8a92 0x8dc199801a8447 0x12242ff8611098a) (w 0x2b5c01983e08037 0x8de2e4884e8067 0xa662b3833d0a81 0x7ea060c0c11061))) (q (q (w 0xe242e841fb887e 0xc7e45585670a82 0x10c214fc29f1061 0xcce24489d105ba) (w 0x276212bc67104ad 0xbc452043898362 0x3940628c5a8a4b 0x149c27b454195ea)) (q (w 0x149e2b3860301e2 0x1c1c1dc839906c5 0x1a41ec43638eea 0x236a0a7c14f02e2) (w 0xb744e741718b1a 0x229c14c854b033e 0xe662a4833d0c06 0xf6619e85490a4d))))) (q (q (q (q (w 0x12fc23e8627115d 0x149e2e88744897f 0x1d6a210c5490841 0xdcc018454b84ce) (w 0x102e20588308063 0x20c22e4cad11061 0xf442d440e381c6 0x130e26185a68b53)) (q (w 0x20c206ac0d51061 0x13b402245a79132 0xa0c418404586ea 0x17be4ed88308507) (w 0x17fc39487a11375 0xbf617e88308bf7 0xa2a0ebc1d71061 0xa74418428b851a))) (q (q (w 0xa861508830853b 0x20c20efc1df1061 0xa8c41840dd81ba 0x185e44d88308547) (w 0x20c206fc0df1061 0x32441840cd819a 0x34606888308193 0x20c206cc0d91061)) (q (w 0x76c41840e581ca 0x9fe13f883083b7 0x20c2140c2811061 0x77441842f985f2) (w 0x7860f0883083bb 0x20c20f3c28d03cd 0xc04418429b8536 0xbfe17f88308603)))) (q (q (q (w 0x20c230cc9251061 0x266c4184621937a 0x189e4e488308c47 0x20c2314c98b1061) (w 0x2aec418462d94c2 0x18d652d88308c63 0x20c231dca6d1061 0x27744184641944e)) (q (w 0x19564bd88308c8b 0x20c232cca8d1061 0x1e2c418465b9506 0x198652388308cbb) (w 0x20c20f1c1e31061 0x29ac418466394ce 0x45608a88308ccf 0x20c2334c79b1061))) (q (q (w 0x1cdc418466b93a2 0x1a1e59388308ce7 0x20c2344cb071061 0x2a74418468b96a2) (w 0x1a4e53f88308d1f 0x20c234acbc31061 0x2ff4418469791a2 0x1a7e5e288308d3b)) (q (w 0x20c2350cc591061 0x30fc41846a3917e 0x1aa65c688308d4b 0x20c2356c91d1061) (w 0x1c6441846af9352 0x16fe2df88308d63 0x20c2359c91b1061 0xe5c41843938726)))))) (q (q (q (q (q (w 0x876146821c872f 0x20c235ac75f1061 0x2dac41846b794fa 0x1af65bc88308d77) (w 0x20c2361c8171061 0x245c41840838106 0x1b3647a88308d97 0x20c231cc6391061)) (q (w 0x2ac41846d5979a 0x69e0d388308157 0x20c2251c4a31061 0xa341a6419b8336) (w 0xa461488830869b 0x20c2109c2131061 0x96441842d385a6 0xa3e146828e84b3))) (q (q (w 0x20c2236c46d1061 0x102441844a18942 0xc1618288308813 0x20c236bc9191061) (w 0xca441846db951e 0x1b7e37588308653 0x20c2073c28d01cd 0x316c418428d87ce)) (q (w 0x165e2cb883087cf 0x20c206dc0db1061 0xfd4418447388e6 0x47e08f883087eb) (w 0x20c2199c3331061 0xe6441845418a82 0x1b8e57988308733 0xac41e081ff03e5)))) (q (q (q (w 0x3440246e5827a 0x3440346e78026 0x3443046eb900a 0xa7a378c8530ddb) (w 0x11741d046f58be2 0xb8e17182ee8743 0xbbe17885ff0c7d 0x302a37fc7bf0d45)) (q (w 0x3444247018bee 0x60e0c182a08e07 0x16fa382c68116cd 0xb943fc47078396) (w 0x11c6238817685cb 0x146628c83670a35 0x4fa385c3e91649 0x245238ac38f0ed6))) (q (q (w 0x9fc06c86a312aa 0x1c664aa86da8e2f 0xa7a38bc7170cd2 0xa7a38ec30101aa) (w 0x35409f471f8506 0x3861be80e08e4b 0x49e09380af0c51 0xcb6324832d0ca9)) (q (w 0x195410a81e10c41 0x125c17741e18cba 0x10761e1841c85df 0x1c0a394ca5d0e05) (w 0xf0c0a9401b8036 0x24aa0a9c48b0362 0x2dec27044ad895a 0x1cbe25782b90e5b))))) (q (q (q (q (w 0x1cbc398c2bb0ae1 0x1f5400987de8e67 0x12a432885e90d2e 0x1cbe15c872f0e66) (w 0x1cc6397867d0e61 0x1cce23685f10d2d 0xba39ac2bb10c9 0x12a439987350026)) (q (w 0xbe397867d0e62 0x138627084af0fbd 0x1cbe42a84af1111 0x1cc63fc84af08d1) (w 0x1d603a82b909c1 0x1c401885130b7d 0xf341e98b6906ce 0x1f40468a2918ae))) (q (q (w 0x1b9c3dc806302fe 0x195418082f90026 0x11742c04031801a 0x1c63e2890b0ae2) (w 0x1ee413e86a30b01 0x1c425784610dd6 0x6640ce81af0062 0x12bc3dc4031801a)) (q (w 0x128416a427d80e2 0x12bc22e85411022 0x2dec2b842d58952 0x19d43a844a185aa) (w 0x15041a78b7c8a27 0x12a422e80dd074e 0x15142a488530e5e 0x15e625785788ceb)))) (q (q (q (w 0x1cfc39746eb90f6 0x164a33ac5490cea 0x1cc20984d70ede 0x118c2d8856b0ad2) (w 0x106446087790b66 0x1bdc37e83c70d92 0x5fc19a872f04fa 0x3e4186825b0e7e)) (q (w 0x2242039c00d0942 0x12bc22e80dd0a26 0x1064460846310a6 0xaec18683350dee) (w 0xa6c37f417f801a 0x2dec5548570861b 0x99c0bf43c787ce 0x5fe15d800d0e5e))) (q (q (w 0x12a45be8b5b116d 0x5fc33f835d0ae2 0x160413e83c703b6 0x19d4039830d0942) (w 0x8ec01882bb0dd6 0x218400682dd05f2 0xc601780750caa 0xc422e84610ae1)) (q (w 0x1cc2018c0750576 0x218401884690026 0xbe15a802f0602 0x35c20382250185) (w 0xc60e384b108ba 0xd8421e872d0ae1 0x8b2039c02f109a 0x12a40ca86510292))))))) (q (q (q (q (q (q (w 0xba401887f880eb 0x1fba061c2dd0fbe 0x10ec3ea82e90062 0x1d433e844d0186) (w 0x1f52018c42b05ba 0xc439984e10876 0x12a403a867d089a 0xb74017842b00e6)) (q (w 0x13640ae854a8063 0x307c5ba88911112 0x1c45ad85e9039e 0x1cc41e38b7d033a) (w 0xb5425785410d2e 0x1ce254806d01ba 0x152a03ac2b505a9 0x224444485cd188a))) (q (q (w 0x6bc60f8b7500e6 0x2df45ad85e90cea 0x1a5c17c80710e62 0x1ccc03680dd0a82) (w 0x10ac1528075056a 0x12a430886ed0062 0x218421d84af10f6 0x13843768853005e)) (q (w 0xbc430843b087a 0x31438c402f877a 0x1942018c3f501ba 0x1b63178181043a) (w 0x1c63278aa10ca1 0xab2039c1470e05 0x282203ac27f0c72 0x1f5a061caf91186)))) (q (q (q (w 0x7c51040c5877a 0x52621d8700828f 0x20ea0aec6cd103d 0x12343fd417f967e) (w 0x27ac41d41818b86 0x23a445588a2832b 0x20ec268883c843b 0x173c42b4225907e)) (q (w 0x10ac22b845d10ca 0x886110881e845b 0x8ee1b883750971 0x207a13ecaf70cbd) (w 0x77440f420b8416 0x32414182a083bb 0x21fc4da885a8507 0xb564ac895f112e))) (q (q (w 0x1972186c0c90e3d 0xf14201435d8222 0xd86301843f067a 0x109216dc28105b5) (w 0x43c09d803d0dea 0xf1e2f5829e807b 0x207a209c5df103d 0x4145c8405b80b6)) (q (w 0x2b3c326443d88b2 0x118e2f68504889b 0x207a1d0c0d70741 0x75c3104207840e) (w 0x1236088865a88d3 0x9fc15681eb0c4d 0x1f6c318880c8943 0x1a402e808c8963))))) (q (q (q (q (w 0x43408182510016 0xc742508a51055a 0xa7c32286db0c4e 0x18c436a87b301aa) (w 0x12e632b827f054a 0x20c03480211769 0x44c31486450016 0x1a3c2d382ad0d86)) (q (w 0x1ebc09b832504fe 0x6a40db84b909f2 0x124a25cc1990362 0x19b4215854501fe) (w 0x1f7c33c8b7317d6 0x3fe192827f09a2 0x124e13f849f0b91 0x1f4c1c9c3930779))) (q (q (w 0x44c3ea800b01fe 0x12e43eb811b0232 0x31207fc3250b4e 0x126c23840c58972) (w 0xbf610882fd00d6 0x85400580a905b5 0x7ac17e8617078e 0x18e403a85a70942)) (q (w 0xfda03ac7c90d86 0xab418e827103ae 0x31403a81ef00b2 0x1f2c0ce81a50f5e) (w 0x1d60cc827f01fe 0x2a63f282130015 0x31608180c90db5 0x204207fc71700e9)))) (q (q (q (w 0x84e403880509a2 0x2022138c19d0961 0xef216dc631077a 0x284c1ce43f781fe) (w 0x17418e8a51055a 0x2c06a806905fa 0x40c1fb87f10f7a 0x694318827f021a)) (q (w 0x1d407f827105b6 0xb9216dc1990972 0x3743f884e508c2 0x11c1e0813501aa) (w 0x197435e81f30076 0x1d407f827105b6 0x169a023c1990972 0x6843f28075864a))) (q (q (w 0x2a07fc0470356 0x18e40f781df019a 0xef42d382b10cb6 0x202207fc27f01fe) (w 0x6840da80ff00ea 0x19cc0464075808e 0x15d40f9869f00fa 0x1a406f811904fe)) (q (w 0xc9413f82ad154a 0x3fc250861681ff 0x1ef44048aa5064a 0x11a404140ff8fe2) (w 0x9fc25082ad03d6 0x62c3e04083864a 0x1a7c12881930ce6 0x2c06f82ad073a)))))) (q (q (q (q (q (w 0xc9408c81130106 0x1d407f827f09d6 0x6cc0da81a10356 0x6844068199008e) (w 0x5542494083808e 0x1fb4172843317d6 0x44c00583930fde 0xc94377811b0232)) (q (w 0x1d407f80830fca 0x6cc0da81a10356 0x1f5a023c199008e 0x1d627c88090342) (w 0x20e0d881a90fc9 0x115c172819d0425 0x1eca07fc45d08c2 0x1f9400581af00ba))) (q (q (w 0x2c02e87b082ab 0x40c0aa819d034a 0x66409c8b9b027e 0x1a8c04f8b8482ab) (w 0x9fc07f815501ba 0x13443dc409f8332 0x2e0a07fc7bb0f8a 0x55604f810904fe)) (q (w 0xf740c9c2f1147d 0x1e449183bc8427 0x37417281af01fe 0xd640aa81350ae6) (w 0x4240cc8081041a 0x2f8c1de4081813e 0x115c17281af01fe 0x1a8c037845d08c2)))) (q (q (q (w 0x20604f81090102 0x42404fc0d50db5 0x265c18341558102 0x6944088805100e) (w 0x554354806301fe 0x4e422b845d029a 0xef40cc808101aa 0x5361cb895481ff)) (q (w 0x4bc13f86610015 0x66407f810d0206 0x29ec26c828881ff 0x90c43084d1100a) (w 0x55435d8885008e 0x10ac09a814d0222 0x66407f813f08ba 0x2242097c08101aa))) (q (q (w 0x11840978811045a 0x3fc09a813f01d6 0x1aec06a888502aa 0x20602381990102) (w 0x117c54583dd109d 0x21c443a86bb110a 0x11c0ce81a90fe2 0x3ac406842b0102)) (q (w 0x3fe08888610212 0x2212097cc2d0aa5 0x136418982a7119e 0x21d442e86690696) (w 0x36408880470352 0x16fc07f842b072e 0x434081800b025e 0x5360cc80810212))))) (q (q (q (q (w 0xf6c1fa89ef0d49 0x2140018495100a 0x1b9c2fb80a9110a 0x201c40581b10e46) (w 0x3fc0a688151012 0xe5c09785bf0856 0x42408681030016 0x66413f80eb0222)) (q (w 0x1fc2042c081008e 0x2ac09287bd035e 0x4d402e80210cba 0x214040819901b2) (w 0x214023865880bb 0x217410988848153 0x97207fc84f046e 0x10ac07f8c5108b2))) (q (q (w 0x374064800b1726 0x6bc3de80a9015e 0x202443a809f0fe2 0x214040804704fe) (w 0x3543fa405d80ba 0x21402e86590362 0x35432c405d808e 0x1740ce81a90fe2)) (q (w 0x1760238081010a 0x1a4316818b02dd 0x21601d808e8103 0x1ef2047c05d02e5) (w 0x1f5a04fc7af036a 0x2a5a054c1b3036e 0x1ac00586211252 0xc6c06f80cd0c4e)))) (q (q (q (w 0x1964158865d123e 0x11c0cc827f0b4e 0x174054809f00ea 0x845da82ac81ff) (w 0xa84034891f0c4e 0x2a9406f8645053e 0x1d4054809f01fe 0x8602e819904fe)) (q (w 0xf341e98319029d 0x37c034809304de 0x464123800b00fa 0x9fc19082ad0226) (w 0x2a9406f808080d3 0x2032034c0690c4e 0x66401080690342 0xef2034c05d0fb6))) (q (q (w 0x44c361800b0cd2 0x1ebc0d287cb0232 0x1a4010815900ba 0x2060d987c080fb) (w 0xef2034c06900fa 0x196415886c303de 0x11c13f808100fb 0x1a4010815900ba)) (q (w 0x11c13f807c8103 0x1a4010815900ba 0x1ac48f880c80fb 0xfc0f78a89011a) (w 0x37c0cc800b0076 0x2363138621019a 0x7cc349822f0109 0xf543408077175e)))))))) (q (q (q (q (q (q (q (w 0x19743138621011a 0x9fc2d386590562 0x1a401080470332 0x11e03e81a10102) (w 0x189c0ef86cb0015 0x1de2d38321123e 0x5f44fa8af10539 0xc8448f86270d2a)) (q (w 0x1e40c78b690b4e 0x11c4088077000a 0x1a4040807d0342 0x66413f808f0042) (w 0x11e02e87da8043 0x8402381ab0fe9 0x11e33f84ac8043 0x17641e80130385))) (q (q (w 0x27a034c123191d 0x7145d940778152 0x1f625b870280f3 0x1c0a040c60b0291) (w 0x10d4247408594de 0x23e2fe871a811b 0x16b2049c60d020d 0x10d4261409f8bfe)) (q (w 0x3fe29287028153 0xb4a033c43f00cd 0x10fc1a1410385d6 0x4962a48298820f) (w 0x872097c43f0839 0xdc38141498bfe 0x536325832c806f 0x207a08fc3e5023d)))) (q (q (q (w 0x9cc40f414f8aba 0x5be0eb881e82ab 0x207a0bec55b103d 0x9d440f418b8ab2) (w 0x686136881e831f 0x207a0d2c26b103d 0x18440f406380c6 0x17e02f881e80c3)) (q (w 0x207a02cc059103d 0x7fc40f41ab83b6 0x70e0f5881e8367 0x207a0ebc1ed103d) (w 0x80440f41d983b2 0x7ae0f7881e83b7 0x207a0f6c205103d 0x82440f41ef8406))) (q (q (w 0x7ce0fb81f283ff 0x9da0f2c1f703c9 0x7dc2b0420183ee 0x80e0a7861a83ef) (w 0x187a102c27f08d9 0x53c4f64209829e 0x8760f5800a841b 0x22604482b313f2)) (q (w 0x8b60aa81a10429 0x18402d81b302c9 0xe3c569813c82cb 0x8be02d800a8367) (w 0x282442442378366 0x474159405d80ba 0x2f74124424383d6 0x4f2124c3e51772))))) (q (q (q (q (w 0x544056425180c6 0x2442d18424815b 0x5465ee80918222 0xc8c332825503e5) (w 0x27f415882af02fa 0x27f212ec1110c3a 0x444124426b82fa 0xfa45c3800a8493)) (q (w 0x7cc156426d8be2 0x6ac1fa426f89ce 0x4e403181cc84e3 0x18436c42738276) (w 0x6ce1d681b284eb 0x9de06c81ab0545 0x3741fa826d062d 0x2f1c005426d8c3e))) (q (q (w 0x9c3144289941e 0x8c0a3402781ca 0xa6615d8870828f 0x8cc157824f03e5) (w 0x9b2127c287022e 0x5f44ff42a7872e 0xb6e030813e85a7 0x7d610581f5040d)) (q (w 0xa1415981c30429 0x872172c761063a 0xbf647388e1050e 0x2a183c1dd0c51) (w 0x16c03081db0506 0x2c18e868e83b7 0x306218bc1ab02de 0x6ec0f64319829e)))) (q (q (q (w 0x5bc105432d855a 0xd0e0eb803b042a 0x8b21a5c4e31595 0xd662e085c50ac6) (w 0xe4e0c581dd0a85 0xe7602d80610015 0x8ae11582310415 0x18820b2c1650279)) (q (w 0x198411b423182de 0x36410e423784fe 0x87606286db0d7a 0x4760f5811d0d79) (w 0x872118c2ff0461 0xdba17fc8430222 0x4442d3400f801e 0xc17f8860875b))) (q (q (w 0x4a411b42ff8586 0xc1c10e80c50256 0xbfc0c888430586 0x843e840c58576) (w 0x3140b9412b836a 0x87615d883a818b 0x1612062c0c510a5 0x1c9211bc37f0212)) (q (w 0x272c04f42ff838e 0x27e24488e91156 0x7ba112c2bb0449 0xf5a155c2ab0376) (w 0x25c1d58239071a 0xe7409e423980d6 0x4fc080839c86ff 0xa76140829c8203)))))) (q (q (q (q (q (w 0x5262b283370291 0x83c19182270675 0x19bc0af82a8844f 0x57e11382b3055e) (w 0x7145a642278bd6 0x31616380c48553 0x2122125c6630495 0xf4060433b961e)) (q (w 0x114c35680dd0c92 0x16402f800a871b 0x17e229824880b3 0x7ba113c227055d) (w 0x68c3ec41e783ce 0x68e3eb87dd0fc2 0xaa2113c11b044d 0x3745f2424981ae))) (q (q (w 0x10a2154c3e508a6 0x9361ab81eb049a 0x2c06981110269 0x90c1578287073a) (w 0xef608d87ca86af 0x211c425825f0fa1 0x95c20f8c148783 0xd7a1e6c1110fbe)) (q (w 0xe0c0b4815f0b06 0x57e172820f0c5e 0x1f140e781c50471 0x12c12d82670b0e) (w 0x14dc4b988f10e8a 0xf0c21f84ff0996 0xf5a11cc1a9067a 0xeac063815706e6)))) (q (q (q (w 0x18c0bb8175012e 0x99c3e281c500d6 0x274a035c21104b6 0x1c2418a81d30066) (w 0x1be437d88e90b0e 0xf0c21f8239066a 0x241a019c1a9067a 0xf0c21f87450eea)) (q (w 0xcc1498586812f 0xce16087df087e 0xa5c298856502d1 0x1ac04b88a70066) (w 0x1f7c19e88110352 0x5443d8309064a 0xb941818ba302be 0x181c27f862f079a))) (q (q (w 0xce160848708f2 0x7ac0fe8a3103cd 0x6e40698c270486 0xe740b2813b038a) (w 0x9ac21e811113fa 0x1ae44887e308b2 0xb9444483030029 0xf0403583cd0066)) (q (w 0x542019c2c108f2 0x34c00581eb128a 0x10f4088839d0276 0x224c42487e108b2) (w 0x12241608033111e 0x2c2411388128067 0x1ae42488930676 0x244c597858d01f5))))) (q (q (q (q (w 0x194c10b85650d8a 0xa140e182fb042a 0xc2415782b30bd6 0x5c204bc3110616) (w 0x4441de40d38992 0x309c1268bec81f7 0xdac63984ef06ee 0xc8418d82fb0392)) (q (w 0x55e25381b906ae 0x10f40dc839d06a9 0x203416087db08b2 0x34e069825282bf) (w 0x6a446d82e705be 0x11ec0af84cd0002 0x57e1e1843f090e 0xcbc18980fb012d))) (q (q (w 0x121c23d847902be 0x25e1e182c1087e 0x236a0abc11102ad 0xb9c16f831301a6) (w 0x204426680010352 0x25c3ef868502ae 0x11ec27f84790786 0xcc32b843f090e)) (q (w 0x644082c1054a 0x10f41ce81b909f5 0x600080168067 0x600082211105) (w 0x220c2a289fd0139 0x14d41af40018002 0x442940978a56 0x45fd809c8003)))) (q (q (q (w 0x103c1608c748003 0x17c0c483f281a7 0xdb20abc2b5108e 0x32c1ce8157163a) (w 0xda419c881107ca 0x34c0abcbc9080e 0x1fe404b889107ca 0xb4402f828a812f)) (q (w 0x147c0b486650be6 0xddc0de8391089a 0x32c05a842317ba 0x101c5e4862f12a2) (w 0x34c1b483e5080a 0x25e04b84ff1122 0x25c0ab80d310ad 0x122c42b83e50ff2))) (q (q (w 0x25e00084790ff2 0x232c12b84ed01f9 0x122c3fa40b589e2 0x1b42c1834c81a7) (w 0x95c00a867106be 0x34c42940159196 0x2d400a406d8002 0xa3c0738034802b)) (q (w 0x62402f8016816b 0x43c1f5813d01a7 0x32c1ce800b069e 0x2f2400a80b504d6) (w 0x28c2c484511666 0x404b806d07ca 0x14ea000c4ff08f2 0x1fe420787df01ae))))))) (q (q (q (q (q (w 0x1244160885707ca 0x11e4000888f0912 0x2a4c26e8ad8802b 0x28c16087e30fa2) (w 0x33c2d280d71792 0x1b61f284511666 0x1b419f82c10f95 0x1b659980d7056a)) (q (w 0x13fc03684f50a5d 0x11e424887f50146 0x199402f8a0280db 0xb043f08ad90d06) (w 0x13fc23c80a300da 0x1b6244885280bf 0x17e000801500be 0x221204bc17d0c35))) (q (q (w 0x2d5202fc00100be 0x83442d82c10162 0x5402f814f081e 0x2c401940cf8912) (w 0x60440282c10fa6 0x103c067833f041a 0x122402f80150002 0x85414282ae8067)) (q (w 0x27f43f040cf923e 0x17c019814f0582 0x615f8001002a 0x563fa80d70fb5) (w 0xce02b80790015 0x44412e85f102a1 0x24127405788b2 0x17e000886c8013)))) (q (q (q (w 0x1e618783131005 0x2b8a073c38f0015 0xe7409e813f021e 0xafc04e81c7087a) (w 0x2d202fc05f08aa 0xf942288b331792 0x28444240b5868a 0x125c3fa40fd8746)) (q (w 0x11e405a80fd02a3 0x2e5a05ac05f0002 0x32c005850f073a 0x28c5998bc9182e) (w 0x214c07ec45907ca 0x22120abc86d057e 0x55c43680a102a2 0x423c805f016a))) (q (q (w 0x145c1e882cc8003 0xdda02fc67f0a32 0x19fc2d480490696 0x5460e58250816b) (w 0x2152000c0011105 0x22120abc88b0912 0x163c07a406d80da 0x56e0ad87d281eb)) (q (w 0xe720afc06112a1 0x31c1ce40cb8196 0x2ffa063c13d0272 0x152443b416988ae) (w 0x214c22383d882e3 0x1f620bac88710ee 0x34c5ef41778826 0xce4406810b027a))))) (q (q (q (q (w 0xe7422c88870fea 0x11641f28bf9087a 0x100a069c883013a 0x10fc0cc80af07de) (w 0x214c1f9813b0c0e 0x9ac22c80170222 0x41e1843d073a 0x34c4408883013a)) (q (w 0x220c04e845916a6 0xbac23140d390da 0x4f45ef8199097a 0x44400b41bd88b2) (w 0x221443b8567037a 0x4445f38090837b 0x6f2048c3e508b2 0x10f41ce826b0786))) (q (q (w 0x24450b8459182a 0x142404f87448123 0xfcc09d8199015e 0x1804175843f0222) (w 0x6f643e88511082 0x6a408889670805 0x7ec19e806b1092 0x6f43028853087e)) (q (w 0xe7413583c3056a 0x116460a8657087a 0x34c43680911102 0x1ae04e88830002) (w 0x142c2888bef0e29 0xe7422c8a2f01fa 0x3b409f4091887a 0x10043b680bf015e)))) (q (w 0x1dd42f185d50bc2 0xcf409285671716 0x221c42988770c4a 0x9ac44082eb02e2) (w 0x2dc4442843d073a 0x1ac5c0809108b2 0xafc04e88830002 0x3)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,131955824721973),(1,66527433515093),(4,118209782112297),(6,16979255381),(7,4169369527510876241969),(8,13577375657532561621039),(9,139102516093015),(10,117107987808280),(11,1490997),(12,1245239),(13,4685909891720541560860),(14,309519165702387848390252077085),(16,12281348129),(19,9187446939737511731252),(22,123157517115488),(23,1139536065151549495),(24,8117540287061985271860),(25,48060594296453870786855057),(26,972895731307430022),(27,38386973837479377619034144),(30,65289927205902523059724340),(32,76775681921120307311411374),(34,140202431152343),(35,1139543211977056444),(36,9445872500154771898583),(39,218254735982601),(40,1720444884832075831),(41,136351656640537),(42,1843241),(43,9408960999807597863065),(44,80274080735272),(45,84121834545192),(46,945850874260566779193022922783),(47,76473450434699700238737568),(48,84121834528808),(49,84122371432488),(51,4169419077552741957661),(52,12214804505),(54,138552692973661),(55,8302007711304795758740),(56,77380587633869427754631340),(57,572010484829167671),(58,123155906756641),(59,123155504037921),(60,100066162368575),(61,4422080338314117699579800034803847),(62,4685909891720541372436),(63,345764107516461582118808967110381446242440),(64,206716307021911),(65,86871888371745),(66,572004987136565279),(67,12214788183),(68,75565722894674268269871144),(70,436896997912608790),(71,1711436586065633325),(73,14093884498192760496175),(74,139103053717710),(75,140754200338472),(76,13872496543863264813144),(78,1245237),(79,1032479775975951629076266450964),(80,139104932864215),(81,1121518367771648213),(82,1711436585126035516),(83,1585320401323098129),(84,1585320400987480096),(85,783716505653289012),(86,7748474770410060284051),(88,1121515609998917656),(90,76473450434700800018809047),(92,1139529467276009619),(93,131951059804241),(96,65289927318511755197464628),(97,38388006967745192753856543),(98,1736825),(99,7969714102104837242920),(100,84122639949876),(101,959350843269783592),(102,86321663205428),(103,824254400864444566),(104,117107988783156),(106,86321931657268),(108,84122639835188),(109,7969952790684990742580),(110,117108257234996),(111,86321663090740),(112,285881050824717964453704521786352037248803854539669565),(113,117108525670452),(114,117107988668468),(115,7969714099904673005700),(119,35666890761360860283920409),(120,14020097521898996146268),(121,124826276771591933837950998),(122,314474553079813658336079331372),(123,136354474958935),(125,968374535332282392),(127,572004987136352281),(128,65287897933450026016735272),(129,801724854700769341),(131,4612140935321771155488),(138,968361341596360756),(142,968374534258720808),(143,5152259465561849064334689456668724),(144,68914417101837637952241694),(146,15385147569556373020732),(147,5679527824646051633247386970800136),(149,684600473298567201),(151,12987070839973862948949),(152,136349643374633),(153,628941247772833425907936116886),(155,85772108308513),(163,972895731307323525),(164,126039261338793882034045013),(165,77380144848943670346776751),(166,626470506219318860588716105780),(167,136905372803112),(168,8302007694811517296680),(169,35063018169880802087903252),(170,132503030833192),(171,9298239993615932465245),(173,7822122132365992763416),(174,1031427681042202664),(175,968358042658742312),(178,70427898810238694960840744),(179,544759509646406076895413289100),(180,1013428127551135879),(181,15975389308679251820561),(183,95118829191208),(184,15301746793),(185,1245305),(186,76775202215658412212715545),(187,9187451409796463656984),(190,136904835899432),(191,9298113876332685008950),(192,1135023664799686749),(193,67103352950434544265363508),(197,132506789388328),(198,57430950143215849929097358),(199,132503030603816),(200,15301812329),(201,38388006855146405640773652),(202,7822239228153448603702),(203,14093884496544902553647),(205,139098758209588),(207,107599010140684363212816420),(208,132503030849576),(209,41875550210098089765628072282883883032),(210,97318524297256),(211,1139500876215558196),(213,90718635196456),(214,106390084249003342497554457),(217,7969952807179208827016),(221,12819341489),(225,100617059360808),(232,1491096),(234,16106987561),(235,96218475716648),(236,125905692565544),(237,1049422835011190824),(238,125905154768936),(239,95118292983860),(240,9335083927878564495412),(241,1031422181135917108),(242,1026915284114505769),(244,16644489257),(245,100616522227752),(246,1044931881714614312),(247,792724804889280552),(249,95668719894569),(250,8560108995502494761000),(251,131957033566249),(252,4612194980717128228905),(253,65289926922153753148399701),(255,1044931881714384936),(256,1080961229026328617),(257,140754200436776),(258,959370087005102132),(259,1044926384022028328),(260,136905372663848),(261,1044931881580167208),(265,38388006855147505353728020),(269,933445177517486532621052477519),(270,116560447348820),(271,37480832969667857997201445),(272,139104932995112),(273,309521885785499997353873653820),(274,963886880704634976),(277,1067480666646577192),(278,132503634845736),(279,689131016531509288),(280,1139511322648936488),(281,118209782268051),(282,1135037413527748797),(283,77077876437487723801206937),(285,1008927826794635420),(286,86441664311034065799340054),(287,1648379043718479921),(288,2352999702804366491168061698736148),(292,66498779315121293119135889),(293,70126147101300737210228788),(298,999917878961823879),(300,1148557009911996468),(303,1148557009912258713),(304,1490985),(306,77681785940487368946647176),(308,136903762026520),(309,1121522215726293032),(310,75263602223817844864352308),(311,623979210749956869895981416489),(312,7859137218253643218984),(313,554662425423983326087036960808),(314,7969952790685863157800),(315,846760851511083048),(316,1490969),(317,137454256013490),(318,2576168112700127722386565512773654),(319,12282388532),(320,12550823988),(321,90170222338100),(324,65289927318509008431759492),(326,1013430326977044532),(328,9445872508950931685428),(330,314474552489441284032781615133),(332,136354475016247),(333,103914923008052),(334,103366643712052),(335,103366039601204),(336,97867541938228),(337,103365100077108),(339,75264081852691054882660404),(340,968391031631585332),(341,57733181580107307199561768),(358,123710025162956),(361,1121522215592075304),(362,5152296604063119091674465165836348),(364,12986944725439058542621),(365,7969714099905478303784),(369,224858516987950),(375,1711436586065502237),(377,104465886683271),(379,4612194980717128245333),(380,139100906020916),(382,9408663723744921944104),(383,8302007697010741805108),(384,139100905775156),(386,8117526774614708133940),(387,1031424929914322984),(390,103364361871412),(395,9408663727043187736616),(396,140204444622888),(398,140200551833772),(399,8458299659200478544801664596746300),(403,4612194980717128253469),(404,959367336615419956),(406,70124671231164953828556840),(409,8458074321168365901035524510482484),(412,572010482547023901),(415,572025878662783007),(416,136904835899445),(417,70124560519169264784408616),(419,140754200436961),(420,136905372737751),(421,77380144799410672119767247),(428,633900262407333437754176045242),(429,13023964331421091987516),(430,968374536943902772),(432,30528956027997583424258065),(433,125732454690528032794992708),(435,139103322218702),(439,224306412503116),(444,1153060608667254907),(445,12987016787982040104977),(446,7708187196958725059795520710180941),(447,7969714099905612628008),(448,107603142224867673034735652),(450,2535595865248236584062326535585824),(451,968374537145335961),(452,287231408812343685460319772692),(453,972865490711019541),(454,9482765982804229693492),(455,972865490711109768),(457,8892393618947298459688),(458,14020088505353087230043),(459,1031424930250530868),(460,126035128889805807987367988),(461,1121518367436087502),(462,84122438541352),(463,1603343596529541197),(464,123709353599129),(466,12986944727638753320991),(467,9335137996365679403184),(470,968378385771470900),(472,16980295801),(473,250093207781369743351488970772),(477,968358042658816132),(479,8302003220901925413017),(483,138001326964788),(484,38386973837479377283309590),(496,3136320334185749331972),(497,2454463750953809599533818548191261),(499,116009483796532),(506,959367336950964276),(509,15385021453371428806681),(512,309517654471344368206515503124),(516,70427898945374173921443892),(517,7859258839083149664308),(521,136904567357480),(523,100615582834718),(524,3383639),(528,4612194980716322463769),(536,126035128817741066922393660),(551,1013428127954034847),(563,37783433323423093421129805),(566,959370086669557812),(567,9371954918371362455710),(569,37783396506503286492659741),(570,633901773859764859622353707156),(571,126034354072506568855429156),(575,12987070831177165807648),(582,9408807852128613900340),(590,115461676862963292084027486),(593,139102516387892),(594,136904298897532),(599,139104932864213),(601,1135030266232430748),(607,309520072655047512089650978896),(608,1783495277937418316),(615,2576175539736011340464121482543136),(616,123703179010133),(618,12215058473),(627,138551150108828),(628,534854480019500388186961190964),(633,314474553079768622890031177759),(635,37783101282031965873807442),(638,14056873898312282120217),(650,309520072249205631669158674492),(654,309521885637935051963451965500),(659,106692315775973391331721252),(662,12987079838376689074255),(665,3547457),(668,16643973207),(672,990910679572586548),(678,37783433390982036238041117),(680,954848891298807869),(682,10773132750418941878293),(689,136355080077353),(694,14020088513050675388461),(696,1139547059529613432),(699,1139536064412590180),(700,9335174022963675185252),(703,1531279404482338836),(709,2576158208877692809053328533602336),(714,9298280541413795692671),(715,896316941429547060),(718,38387896309796549945917471),(723,104465886789684),(725,1148555904158957620),(727,314474553264303625318252920892),(730,123709286195287),(732,123709421158521),(734,115457101809206639527968799),(739,116558433886297),(740,103366039478324),(744,126035128889807458127020068),(748,9187559531922454118424),(754,125358553669749),(755,1531277205459083284),(759,103366375022644),(765,130568600618777928190623764),(780,9445872513898733871156),(784,103366375276596),(785,824246153050751028),(787,103915527053364),(788,100616321007668),(792,1148518520964980788),(794,7969952822025031721012),(797,968391031027605556),(798,1711436585663037499),(800,1153060604707446836),(801,2535603290470878943056945564057636),(802,97868145918004),(810,139100905914420),(812,1144014920733589556),(814,100617059221556),(817,124807187562548),(819,124805576818740),(821,8458230301613315836432163663282228),(835,1026939476591665204),(836,1139542110049198132),(837,959364588843016244),(838,218254266122244),(839,104465886666804),(840,222652312633348),(842,1031424931592904756),(843,8302025742199402209332),(844,126035128795223068785541180),(845,1026920776303419446),(846,968358592548855860),(847,1031422181739896884),(848,9335065929424986906676),(849,84122639843380),(851,3547409),(853,1491065),(854,990910129816936500),(855,959367336950997044),(856,7969961801733610037300),(857,117107988676660),(858,76776124165513492979482648),(859,9335183005420361007156),(861,1139511321576022068),(862,100616455241780),(863,59156568563266547544185103954687098884),(864,111225861386504544165945392),(865,5608481308422950846488),(867,3547421),(869,103364630306868),(871,3547423),(872,3219749),(875,117110606028852),(877,100615381483572),(878,116561924366473),(879,86321663098932),(880,12987016787982040137816),(881,8117540287063797243956),(882,576945347053556465458044149910),(884,126035018123768025208995866),(888,16980295892),(889,3252537),(896,1693419988264460376),(897,8322211925),(898,1121528813467656345),(899,8302007694811181654068),(900,3449161),(901,8412688192238989238404),(902,3514697),(903,2454463750953809599533818548191264),(904,4132570621552836050990),(905,217709342736460),(910,1139508572796952628),(912,38388006850629059836379167),(915,3514709),(916,572004987136368669),(917,131403921899695),(922,136353803845687),(933,3514721),(939,1032474637598514425730978979908),(940,3449189),(945,131956697145449),(950,1657393389933207569),(955,12987016787981905428505),(956,3481969),(959,125358553636981),(964,2031657),(969,139650191056927),(978,8855464076159304409142),(1012,824246153117745284),(1098,1008923978503233625),(1106,1720444882952806462),(1107,3416421),(1109,3416445),(1110,3121505),(1112,314474552895283167754157989920),(1115,77380587570808037050065044),(1117,100617260679231),(1120,3383679),(1122,38388006981251043833643039),(1123,87421443301508),(1131,2393564522011669832017055712542742),(1132,2576175540340953888138649257287712),(1137,140204444623064),(1139,1148518522240098454),(1140,3416405),(1142,53803065722096053100396568),(1145,3449173),(1149,1720444885033271351),(1156,6715303975492518330420),(1157,9150274193224595308596),(1161,3320765255823988736044),(1167,105015642783903),(1168,15348127969073642995744),(1177,12581116358017210253344),(1180,140204713124072),(1182,3449209),(1192,118207768879236),(1194,100615582834820),(1197,14020097521897922011165),(1206,1013398437112299536),(1207,3449175),(1218,2535603292888472287334577115463712),(1226,2576168112700238546999185020272672),(1238,2535603292888472296343975930331168),(1242,12544240884268300673106),(1248,257520848017082022251299340296),(1254,2292179711696774792755625400336416),(1259,1157562001888608368),(1264,240188176162224716727684694036),(1270,136904768676053),(1271,108312969494662),(1273,972895731106103391),(1276,1126024165952250003),(1278,136904768675993),(1279,136904768659609),(1282,3579060210201847570461),(1283,7969709596305985249416),(1284,1720444885033213983),(1288,15348200029416728494112),(1290,11806425148020893155345),(1294,136904768757913),(1297,855784546461016217),(1298,140204444491991),(1301,102763306749625409193877524),(1302,1026920778719633462),(1304,139650795937950),(1306,3121509),(1307,37783433377473435774976036),(1309,968374535333134468),(1313,139104932995288),(1314,3320805793169309999122),(1330,14363033683),(1332,99136086640982995006267400),(1337,62870636594538024132477063),(1339,1144019321397559454),(1341,1026937271394050132),(1349,38388006855147505152417814),(1352,14020097521899197399100),(1353,118209782145156),(1357,954848893111279751),(1359,1245225),(1361,824246153117843588),(1369,14093884498194169970750),(1370,1135007172124975158),(1371,16912711741),(1372,1148518522240098457),(1377,14093884496545103724606),(1380,138553766912117),(1388,140754200223957),(1392,1139540462862303411),(1394,2576175540340474259280834415018016),(1396,102762974748767778006278212),(1397,21103847432788343848839105142306635796),(1404,14020097521898996146236),(1406,14093884496544902029359),(1420,76776087826070365852573849),(1426,8412688192243149996164),(1430,8043753310768959438996),(1434,1148536114761842847),(1437,111225787599528250737033264),(1438,106390084249006641368006681),(1441,8458074323888559693652228924153924),(1444,2352999702804366491168061698342932),(1452,13134644787616005505101),(1453,130307430326404),(1459,140754200223897),(1460,123709689569425),(1470,9335065929974743072916),(1471,1693419988264484949),(1472,140204444491929),(1475,7969817696441138839687),(1476,103367696007569365969592342),(1481,972864940955279495),(1484,4482704705576210023342435077455894),(1485,972865490711117959),(1486,170160791926406762045179126039182974386198),(1491,990912328840544404),(1492,12986944725439730024479),(1493,824256600089026713),(1495,140754200436965),(1496,140204444623077),(1502,139104932995301),(1516,14020097521899197399069),(1525,140204444549345),(1528,1121528813937500376),(1532,9335025395928627650713),(1544,8302007697010741919892),(1546,140204713124056),(1547,140754200207513),(1548,140204444623080),(1553,972885831676248197),(1556,1121528813736091801),(1569,5866753748655930482824),(1571,596759038729728526199278665860),(1584,14093884498193632993367),(1594,977398225181523992),(1597,15385039471619571621970),(1607,12215058553)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753261 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x116402b81f70c3d 0x150c02086dc80d7 0x5542bd81d90416 0x11641044041841e) (w 0x203419c87f48123 0x27415f8090817f 0x1b82000c8830002 0x246248895b115a)) (q (w 0x22ac20c8b890c7d 0x34e37087450e86 0x1402076c3851739 0x34e1e180d306b6) (w 0x4d203fc06300fd 0x32c0d940fd873a 0x32e22e81c100de 0x145c28d84df16d1))) (q (q (w 0x6ce254857082ab 0x180417a84911309 0x21a404887ee837b 0xa54443409190c6) (w 0xf0c0de41c98fea 0x131431288630fde 0x24643488670122 0x24426281c91109)) (q (w 0x117c42940918002 0xc2413a8088837b 0x230450a849d057e 0x1d0c3e081090a66) (w 0x141c0df88430e9e 0xf0c37880bf056a 0xba430684c50332 0x21b400681bd0fea)))) (q (q (q (w 0x220c04e800110c2 0x21b421a88871102 0x221a044c00110c2 0x224048c4350122) (w 0x40cc886110da 0x42415f81648113 0x2fc15a884313fe 0x6f400088830de2)) (q (w 0x4430800d1106 0x1fd40d88091110e 0x22404e886110da 0x305c42940898002) (w 0x224338800d013a 0x226441800110c2 0x27fa048c00110c1 0xc9c42988770682))) (q (q (w 0xf0c21a8885140a 0x220c0448091013a 0x22643687f51102 0x221438184af10a5) (w 0x220c0008861013b 0x20340618886817f 0x104c43b80cb1702 0x10bc00e40cb88c2)) (q (w 0x21dc065885314ca 0x220c3ed84610826 0x154000886105d2 0xb040448017017e) (w 0x3fc44340179102 0x5c3fa401d90a6 0x2261e4880c802f 0x3ac0dc83c3086a))))) (q (q (q (q (w 0xe74443813b027e 0x5422f80b9182a 0x21b444282c10fb6 0x40406340bf82b2) (w 0x2fc00b40cb8372 0xafc000888310c2 0x3fe3818852817f 0x2fe05f800110c2)) (q (w 0x3ac21a80bb0791 0x4fc407813b038a 0xafc06b80cb073a 0x35c05c847513ae) (w 0x12d416087dd0bb2 0x2fc437888b10aa 0x220c4308703002e 0x129442940b98002))) (q (q (w 0x443087030172 0x117c06540b99106 0x5643ed8015101a 0xb0413488828177) (w 0x151418f8876817f 0x2ea43a2861f0826 0xbac0ac80150176 0x218400b88830786)) (q (w 0x4160886d0172 0x21b44308435017e 0x5644082bf0002 0x5c16083a10fb5) (w 0xbdc4294015802a 0x6e411b40bb90da 0x2fe25e84c7101a 0x10c420c8a450821)))) (q (q (q (w 0x1d143a185d30136 0x147406985150482 0xad442180bf025e 0x21dc0be8595110e) (w 0x1f6c05d842d0786 0x220c036885314ca 0x543008637002e 0x218443680b905d6)) (q (w 0x5da04dc0010582 0xafc04d40bf88ca 0x32e3f482fc8137 0x32a00ac01510a5) (w 0x2202065c2fd0232 0x105c421409b8136 0x1f6c1ee82b51516 0x1f02069c0eb085e))) (q (q (w 0x1dd423c876d02aa 0x104c43b812509ee 0x10bc06988870cf2 0x1f6c23081c7018e) (w 0xb0400a83dd05d6 0x5c05c809b0122 0x220404d80551106 0x5e21c886c802b)) (q (w 0xb043ed89ff10a5 0x2464418015029e 0x24204dc9ff0fc5 0x1c2c0054091857e) (w 0x247c0c7807e8173 0x6dc40687c1019e 0xdc19f80d30332 0xfc45d88041110e)))))) (q (q (q (q (q (w 0x443080910e06 0x210c00a814f09fe 0x220c16087db056a 0x189460c8886806f) (w 0xf7401b88770446 0x220c00a814f0912 0x2184048870305d6 0x80a01bc2bf0002)) (q (w 0xdc436807f8d02 0x21b402a80151106 0x10d44364037806e 0x2fc40008861006e) (w 0x540a780370856 0x1b92000c2bf1106 0x560e081091756 0x2212000c2c30001))) (q (q (w 0x70c15640378762 0x18c53487b68123 0x70c19540c78096 0xfb411980ad055e) (w 0x7c419540ad850e 0x194c15882af0c66 0x44432c40cf95c2 0x41c68b6681a7)) (q (w 0x422f82a681af 0x4be02a886c824b 0xc1c19681eb0d65 0x5f40ee827f02ba) (w 0xaec3ef41558002 0x596331853c82b3 0x1c420bbc2bb1105 0x140c054809308fa)))) (q (q (q (w 0x17d42628c6106fa 0x23043c388ab0876 0x18943c7874b0f0a 0x7741fa88428127) (w 0x34a054c7db0002 0x2a2069c00101ba 0xbca054c177058e 0x7ac0f682070376)) (q (w 0x220c16480a8837b 0x7162ce880c8153 0x72600084ab0dc5 0x2a0aac1550151) (w 0xc9447381130d1e 0x1f6a089c00104fe 0x98413c80a905a6 0x5540928a9e83a7))) (q (q (w 0x7d2054c0a903a6 0x1f7a092c00b00c2 0xa7410a4155991e 0x81c32081d70caa) (w 0x494000805b0416 0x220a0e9c0010506 0x31444141d78d56 0x6c457241d98152)) (q (w 0x10b4262830f0036 0x59200dc7030912 0x77410582290456 0x52429e41658002) (w 0x1c0c43041498a7e 0x7b62dd820a83cf 0x221a0f8c0a910a5 0x6c0eb81f59762))))) (q (q (q (q (w 0x27f4430808703e2 0x1f6c42181d70aae 0x92c15140879102 0x210c15c808683fb) (w 0x405481fc810f 0x122c05789e083fb 0x150c3e48667066e 0x7f432383010a7a)) (q (w 0x9ac04b85c70786 0x221405481dd02fa 0xadc000870310c2 0x80e0eb81f1010e) (w 0x52404f80af0ccd 0xf0c28481498e8a 0x7f420982dd0856 0x21c0eb81dd02fa))) (q (q (w 0xadc00084890bfe 0x7f2101c1f10406 0x7f600081dd02fa 0x2ac10a818d0105) (w 0x6ec123803f0086 0x16c1058165040e 0x5f40fe8283024a 0x40eb819903ba)) (q (w 0x82a01fc203056e 0x11940d2811500b2 0x5f40fe861f0c4e 0xadc00080a903ba) (w 0xfc03a813700ee 0x210c0eb84ff0406 0x1d12021c2b9007f 0x150c3bb833707f6)))) (q (q (q (w 0xc0432387eb032a 0x20ec01f81b5010e 0x77430d81fd0086 0x40eb817d0152) (w 0x17fc0a4877680b3 0xb7402c884902fe 0x75c0ee817d03fa 0x20ec2218087036a)) (q (w 0x4021803f0152 0x215a01fc03f058a 0x415040438576 0x1d600081de80b3) (w 0xa7a03bc0010b4d 0x415140878002 0x38e00080e2824b 0x342064c0010191))) (q (q (w 0x406c40d18002 0x39600080e481b3 0x9fa09bc0010595 0x414041498002) (w 0x5fe00082f882cb 0xc020c6c0010535 0x448441998002 0x6ee000890a834b)) (q (w 0x18820efc0010c31 0x431141fd8002 0x81e00086268407 0x17ba105c0010c51) (w 0x4318420d8002 0x8460008634841f 0x191210bc0010c75 0x432a42278002))))))) (q (q (q (q (q (q (w 0x8ae000865c8453 0x4520f1c00103c5 0x433541158002 0x8de00085aa8467) (w 0x1a2211cc0010d0d 0x434542418002 0x91e000868e8487 0x1a52125c0010b91)) (q (w 0x434e424d8002 0x946000869e849f 0x1aba129c0010d59 0x435842578002) (w 0x976000839684b7 0x1ada133c0010d69 0x435d42758002 0xa0600086bc84ff))) (q (q (w 0x1b0a142c0010cb1 0x436542878002 0x2ae00080aa8517 0x66a0d3c001034d) (w 0x4148419b8002 0x9660008258851f 0x11b2148c0010945 0x420442938002)) (q (w 0xa5e0008304852b 0x102a14dc00109d1 0x436b429d8002 0xa8600086da853f) (w 0x1afa151c0010651 0x41f342a78002 0xad600085968567 0x11ca06dc00101b5)))) (q (q (q (w 0x41fa42bf8002 0x30600080c08583 0x1b8a08fc001023d 0x435042c38002) (w 0xa36000828c8597 0x1a8a066c0010199 0x434b42d18002 0xb7e000833285a7)) (q (w 0x37206ac00101a9 0x42a040dd8002 0xb9e00086de85cb 0x37a174c0010731) (w 0x438340df8002 0x60e000818285d7 0x49a179c0010e39 0x40a641278002))) (q (q (w 0x78600081e0829b 0xc320eec00103b9 0x41e342f58002 0xf6000803c85f3) (w 0x820d5c0010355 0x401840218002 0xbee000848c8063 0x9b20b7c00102dd)) (q (w 0x41ae426d8002 0xa0e000828285fb 0x5720edc00103b5 0x4183415d8002) (w 0x81600082048603 0xbfa13bc00104ed 0x411842ff8002 0xc0e00083168463))))) (q (q (q (q (w 0x1552182c0010725 0x408e43078002 0x9e0008026823b 0xd0a138c00104e1) (w 0x4095430b8002 0xaa600082a88257 0x2222000c0010759 0x154437430d8576)) (q (w 0x25e34080968623 0x104a01fc03f10d9 0x27cc452431588aa 0x1194209431787b6) (w 0x9ac441431f8152 0xfc18a82bb0fbe 0x9ae01f80550572 0x120c1ef81450dd1))) (q (q (w 0x1b020a2c62b09a6 0x134444143278772 0x9ac39a80a910a6 0x287400c426b807e) (w 0xfc02a826b02fa 0xbfc0af8138807f 0x57e22b80d5038e 0x1f7a0d7c1af1429)) (q (w 0xfc421426b818a 0xca60c581bc807f 0x2a442a87d305a2 0xfc180815d03ba) (w 0xcb40c587dc8657 0xcac3818861070e 0x52444282290386 0xcbe01f815d03ba)))) (q (q (q (w 0x62c11481c30659 0x7740a48889111e 0x2212199c03f02ba 0xce619681c30452) (w 0x524164833302fa 0xcbc01f815d03ba 0xcce220886c865f 0x77412e82830015)) (q (w 0x4743ed8283807e 0xa0c135433b807e 0x184c0018545037a 0xfc0ae81dd0152) (w 0xca4141426b90c2 0x5740ee87df1112 0x25c05f4329807e 0x5f40de82830fba))) (q (q (w 0xcac19d826b0652 0x5740ee80a90a42 0xca616480bf807e 0xcae0f88447017d) (w 0x220a027c04f024d 0x7b418241278652 0x45c0748029003e 0x10410a82cf00ee)) (q (w 0x81c093861b1762 0x2a40c5832d0386 0xc040ae81dd0292 0x10601f80bf0246) (w 0x5ec0a0804f0e25 0xedc0b1880f08d6 0x6b459e8b3508fe 0x1ae43a286830d8e)))))) (q (q (q (q (q (w 0x5f430d87f70bf6 0x22241738157013e 0x524054804110de 0x2bc0ae82dd03ba) (w 0x2fc31b80210602 0xca419781f10bfe 0x106195803f023a 0xca402083151105)) (q (w 0xa42b283048083 0x20443cf80cb014a 0x179c07788910e4e 0x21c41ee807d0912) (w 0x57416e88650a72 0xfc0108301015e 0xa4091831e8053 0x2fc0f883290082))) (q (q (w 0xc7c4444029865e 0xca405f81230052 0x104c43240298082 0x2a027c42b0866) (w 0xc040a48251019a 0x64c3fb40a5807e 0x218c44682e707ba 0x5f404b8beb037a)) (q (w 0x104014804f024e 0xcbc05f81f10652 0xc04057815d03ba 0x7c1554029807e) (w 0x70c11582ad1526 0x13e16488828083 0x77419c40978676 0x25c0be815d0292)))) (q (q (q (w 0x27c50840bf807e 0x32e2ff87d702b6 0x122404f87450eed 0x1774177409f8bfe) (w 0x33647488ab1456 0x2fc065809f10d9 0x7c404b84130856 0x2bc0ae82dd0152)) (q (w 0xa0c01080290602 0xa601f811d014a 0xa60148315012d 0x9aa04bc1f103ce) (w 0x220c0f880290592 0xa0c014831e813f 0x5740ee817d037a 0x1f8a05fc03f013e))) (q (q (w 0x2bc43082870426 0x25c0f880290602 0x6f414184130856 0x2fc5f581dd02ba) (w 0x25e01f809f02fa 0x25c430801d0fe9 0x6f405280bf17d6 0x2a4014809f02fa)) (q (w 0x7601f815d03ba 0x215a014c1490081 0x2a4c1504041858e 0x25e01f814903c6) (w 0x1ea04fc0550039 0xdc41ba82010752 0x28c4213803b039a 0x2c37282810266))))) (q (q (q (q (w 0x1ee00082fd056a 0x27f44aa827f08b2 0x2ef43ee809704ba 0xfc004814904b2) (w 0x30a43ed40a5803a 0x1a0c5b340bf83b2 0x2fc3ee80cb80ae 0x76401f8179014a)) (q (w 0x29418d81e0817f 0x247a052c03f00ee 0x2a43e58a9b049a 0x30a406540e9807e) (w 0x8ac0f980a501d2 0x3ec03b82a10502 0xfc0ec801d017e 0x27e04f801d058a))) (q (q (w 0x9744aa827f00f5 0x10ac436861f0b8e 0x7400481490152 0x1ee01f8259012e) (w 0x29643a848b04cd 0x4cc2b2823b019d 0xad44e6800b0452 0x255413f845905fa)) (q (w 0x1f8c05283c304ba 0x8415280a910ea 0x25c131800903e2 0xfc12c801d03aa) (w 0x76404f859f00f6 0x1f6c13f87f48013 0x172c2c540a5807e 0x1334052848b15d6)))) (q (q (q (w 0x25c05781f10042 0x244368313007e 0x76404f859f00f6 0x2d9c3ed400982f2) (w 0x76404f859f0d06 0x15c3ed40098012 0xb1401f81d90012 0x6244064009803a)) (q (w 0xec22c813d04aa 0xa0411581f301d2 0x7404b80fb00ee 0xb14004803f03b2) (w 0x2600e8055003a 0xa8416e80eb01d9 0x12245a480af010e 0x1c0c1ee842d0bfe))) (q (q (w 0x2a443684c710a6 0x2443080210292 0xee00e8055007e 0x15e05782dd010d) (w 0x26b2004c00910c1 0x131403e848900ae 0x1c0c312803f0292 0x3540c987f880af)) (q (w 0x15c4364077815e 0x155c340861f0856 0xfc0ec8021175e 0x240f887030bfe) (w 0x17fc216805680f7 0x70437240578e06 0x118450e89551756 0x15c188409784ba)))))))) (q (q (q (q (q (q (q (w 0xfc010801d00f6 0x76203dc00903e2 0x9ba04fc07b03ea 0x14052c20d04a2) (w 0x22344078113064a 0x7c4006807b013e 0x7401f81490012 0x52404b407b8076)) (q (w 0x4bc00e4097807e 0x8400481f100ae 0x24cc1fe4057807e 0xa8424483c3015e) (w 0x2e044aa886d085e 0x843e5881504ba 0xf7401f81d90076 0x2438185ff00f6))) (q (q (w 0x1d1201dc05703e2 0x2bc28487fd019a 0x247c10183c3049a 0x9745118955041e) (w 0x1ec01f80210292 0x1c0c244842d00ae 0x29203dc00903e2 0x23b408983250232)) (q (w 0x740a482a50fc6 0x240f8800d007e 0x21b2004c03b00ae 0xec004809700f6) (w 0x2600e82c503b2 0xf9459280050069 0xd62002c00901ba 0x192c0e68599079e)))) (q (q (q (w 0x4fc114817f0c92 0xf9459280db04ee 0x24129809501ba 0x4fc1e781cc801b) (w 0x158c06080db029a 0x34002810f164a 0xf9406e8253012a 0x183c42340058012)) (q (w 0x5b409f400d8c12 0xf9459280db04ee 0x24129845301ba 0x2b2455a8a90803b) (w 0x2f6201ac0090576 0xd443d87f90bfa 0x1e4c2de40358012 0xaec408403b8cae))) (q (q (w 0x1e5c460803b1006 0x94c23c800d006a 0xfc0f4801c807f 0x2fe4002403f910a) (w 0x5541f28453007e 0x141868844800b 0xa6441f400590c2 0x215a002c005007f)) (q (w 0x160028057843a 0x14034c06900a5 0x42c6118b24800b 0xf9406e821708a6) (w 0xaec3e8807b8012 0x6ac1178134812b 0x69c08a80d50372 0x25410e40978216))))) (q (q (q (q (w 0x215c03d87de812b 0x140348861012a 0x2560698172800b 0x9dc005409f8cae) (w 0xb5c12782c7023a 0xbf45188215059e 0x2960b986570002 0x2a606880e50015)) (q (w 0x21640c0855105a9 0x8c453d84490156 0xb1c00482fd02de 0x5cc32b8001123e) (w 0x16204fc0a5013e 0xa82052c0e50356 0x294549800b01a2 0x1f7c16280ab823a))) (q (q (w 0x52404f885701a6 0x27e4308657000a 0x2172055c1490155 0x27c4278871012a) (w 0x2102002c0050cae 0xf0c38782bb0bee 0x7404187630892 0x167c129847900f6)) (q (w 0x3464781e90012 0x157c0e94083800a 0x41427989ef110a 0x204413984cd021e) (w 0x167c342801d00f6 0x37443d88470cae 0x1f7c1298479042e 0x211c63a82b70012)))) (q (q (q (w 0x1404188470572 0x1cd441e400580ae 0x2aa002c03f000a 0x195c0698131058e) (w 0xa1201fc0050156 0x444163811d05a2 0xfc42b81730cae 0x2b82002c861000a)) (q (w 0xbcc0cc81cf0702 0x176c23c8195034e 0xec5618503110a 0x195c0d48793099a) (w 0x23043c388a71082 0x18543c7874b0f0a 0xb6410f403b8012 0x1d5c23b852d0362))) (q (q (w 0x221404b81950fd6 0x200c34d8ae905be 0x1e3c474874b0076 0x17e41f886150f0e) (w 0xaec51680091082 0xccc00681e9191e 0xb60168009000a 0x25c0ca83e30fd5)) (q (w 0x1a6c5a183c3110a 0x26401d87871006 0xaec420883f0f4a 0xb42cf81e9191e) (w 0x17e4199800d07e2 0xa9a016c009000a 0xb74119403b8da6 0x1d142ee8c7a807f)))))) (q (q (q (q (q (w 0x15e21f89950a06 0x1f1408581150065 0x1c2019c1b71022 0x3540d382f902de) (w 0x211c15b80090332 0xc2c0ff40718b3e 0x77c11685b700b6 0xbe40b28ae10016)) (q (w 0x664179819b04ee 0x35423c8489110a 0x3540d4803280b7 0x222434280708067) (w 0x195c244805b110a 0x3f202dc8710fbe 0x204408581150372 0xcc02d8057099a))) (q (q (w 0x21ec006800501aa 0x1f7c4388847061e 0xce00481e9005a 0x1d5c34885230075) (w 0x2cc02688a708ee 0xd844e08745017a 0x122c30183c5014e 0xee19e843f0362)) (q (w 0xe2400583b514e5 0x4d405780c901b2 0x16e0c78063037e 0x164411f82450115) (w 0x1a341f0876900ca 0x10a41a88365009a 0x26d42ee83db00a2 0x1a9c47488c10e12)))) (q (q (q (w 0x1d0c3a380bd0166 0x29c1b0874f0e8a 0x222402d87c5078a 0x10fc0d8848b0c06) (w 0x24085887b067a 0x12c62187c4809b 0x54c4e0803b015e 0x42c02683c30a92)) (q (w 0x12f426684c91022 0x6c421f833d00ae 0x7a401987f90916 0x211c187800d0fbe) (w 0x21c4002887b0c06 0x211c15c8009005a 0x354150402d805a 0x852019c1730222))) (q (q (w 0x93c09282d702de 0x12e13b800b0192 0x8a4442818105a9 0xbf40c8804b05ba) (w 0x47401981730002 0xb1c00483f10cae 0x1d448f40338666 0x46c08a82af0016)) (q (w 0x12026c11d0292 0x2212019c02d0066 0x81c11487f1057e 0x4435811d0096) (w 0xb1c00487d705fa 0x182401680330592 0x164308883000a 0x2c016c1ab0249))))) (q (q (q (q (w 0x2c072802c8067 0xce1738032805b 0xa12016c29f0059 0x1f6a02bc0af01d6) (w 0x1415c814f13fa 0x196004887680b7 0x82c14281ab1475 0x210a038c11d05ce)) (q (w 0x1d632b807100b6 0xb7412382e7010d 0x18944ca89ad0612 0x1d443040838292) (w 0x1304379813680eb 0x1f643e481070a9a 0x189421586130162 0x1fd2045c0090256))) (q (q (w 0x242f280958a9a 0x27e27e8a90812f 0x1944298ab70fea 0x242f281810116) (w 0x187c02d808b910a 0x140a789ed13fa 0x7ac054405b80ea 0x16c43040758562)) (q (w 0x1c45b381d080b7 0x22a053c8610cae 0x2b645b3861d0032 0x16c3418861014e) (w 0x1a6200cc0050cae 0x125c04f403f807e 0x64436405b85e2 0xae406b87da8033)))) (q (q (q (w 0x2ac00288611086 0xf2045c01910c2 0x74201ec45901aa 0xcc01e865700e2) (w 0x6443081990336 0x42c5034033800a 0x1f042eb85dd038a 0x19c245843f03b6)) (q (w 0x11644fe85490076 0x1f6c44087f510a6 0x218404580650442 0xee01980050032) (w 0x214c24580b70765 0x112c44083c30fea 0x194110803b036a 0xcc00280190116))) (q (q (w 0x12cc1cd401990da 0x38c59240338146 0xee00483e508a2 0xa540b6813f09a9) (w 0xec013814713da 0xf9400c80e30586 0x11ba01dc00508a2 0xf603d82530966)) (q (w 0x11440a480270511 0x195c019803d09aa 0x1422882390032 0x290c0fb40278012) (w 0x6401d802713da 0x9e004800508a2 0x984019c1110509 0xee00c865701aa))))))) (q (q (q (q (q (q (w 0xee01d8a9f0031 0x43d38309062d 0xcf401f82230222 0x10fc43b8ab71086) (w 0x151422c82b710a6 0x19ec44286250302 0x244fe81f716ce 0x1400c803b153e)) (q (w 0x27f2002c86d004e 0x14430401983ee 0x9e15d887a800b 0x103c01b403b8012) (w 0x25541158228806f 0x215c4238271040a 0x221438180370fbe 0x1c0201ec177000a))) (q (q (w 0x8421b860d0126 0xf444180651086 0xb201ec177000a 0xb60e181eb0452) (w 0x220201ec04f0079 0xfe01e88850442 0x822033c27104d9 0x2c643ee407b84d2)) (q (w 0x18dc01e865700f6 0x214a045c2b9007e 0x24e002860d0036 0x27fc3ed408b8116) (w 0xa742b28c46813f 0xc8401c85af023e 0x1cac15681ff0612 0x133c42182850386)))) (q (q (q (w 0x90c04381a105ba 0x48c3068657014a 0x131403285fd01c6 0x52442140a38012) (w 0x28e0da814f0146 0x28c03285fd0129 0x5c03d8625098a 0xf4440800500f6)) (q (w 0x25a01ec08b007e 0x183442180210106 0x12242f28625098a 0x1ee0048853085a) (w 0x122403e805711ad 0x1314306865707ba 0xf403d800480af 0x2e6201ec03f0116))) (q (q (w 0x84409d83db01d6 0x4c441403f881a 0x20e002888500fb 0x1401e87030082) (w 0x22e07b80048083 0xa84151812d02cd 0x9423c840d174e 0x79426780070056)) (q (w 0x8416082270206 0x1fe415b88470292 0x1f7c2fe81bb0a9a 0x131404582c710f6) (w 0x241f88625000a 0xf41628041007a 0x204408482a0800f 0x6c03b859d108e))))) (q (q (q (q (w 0x1f7c1ee8489085a 0x1430682c710ae 0x10400382c50c4a 0x19241724007807a) (w 0x82c113808703ca 0x96004861d0292 0x9b44f780db007d 0x52401082c1170e)) (q (w 0x117c06e82391086 0x10d415b87db0012 0xf400284c50c1a 0x1e01e82c5000e) (w 0x15a01ec42d10a5 0x214c00d88430042 0x1430680ff007a 0x17c45924007800e))) (q (q (w 0x21ec2bb887c8037 0xdc42b403d8012 0xfe00287030106 0x40c07885f10535) (w 0xc3c3d385af1156 0x1314306842b11f6 0x1062b385fd07e2 0x1f1414b8249069d)) (q (w 0xdec13b85f108f2 0x1d2c16e810301e2 0x1eac2d787f91156 0x23ec187854d0f4e) (w 0x17f42b380410576 0x131430681590076 0xae400483f10c4a 0xee01f8007000a)))) (q (q (q (w 0x1d2c57c839501c1 0x1e3c10d88ab1182 0x2642a387870f0a 0x17f431284c50c1a) (w 0x255415040418ace 0x6ec423827100af 0x19407b80410fbe 0xfc401f8007000a)) (q (w 0xb2443d40778076 0x22ec2d740838012 0x38c0e1808705ba 0x15340a487f90486) (w 0x17f42b38041108e 0xec03b80170106 0x1c00284c50c1a 0x21ea01dc03f0c4a))) (q (q (w 0x10203bc009058e 0xec03b8883086e 0xee01f8007000a 0x215a021c0730085) (w 0x1ce207842d112a 0x215c42380211161 0x23642d088b080ef 0x214442080210006)) (q (w 0x10c262860d10f6 0x10403b40038012 0x10c03980030ace 0x14262803f0076) (w 0x10d40024003800e 0x1d0c07580f28077 0xf0c0ed85070276 0x117c06e81b113fe)))))) (q (q (q (q (q (w 0x131418787db0fea 0x22140038291000a 0xadc15c803b0006 0x210c22f80668077) (w 0x94421403f8fb6 0x9a401f87db01ba 0x3ac0444025910a 0xab415883c3123e)) (q (w 0x210c0a4802d0462 0xec0128885002e 0xb600280070006 0xec01682c50049) (w 0x305c3ed40258006 0x1a0c00182b9005b 0x1c2cf80250c6e 0xb74293403b8cae))) (q (q (w 0x5c404381cf0a0e 0x210c0a482570786 0x6d42a687f501c6 0x189426280650bfa) (w 0xb400b8009005a 0x167c31b86830076 0x1c00180250cae 0x3fc0024003800a)) (q (w 0xc04940078006 0x1c001800500f6 0x1d4142400390da 0x28443d40058292) (w 0x24001885f0576 0xad41df8366800f 0x195c17e8033051e 0x5cc00bc0030cfe)))) (q (q (q (w 0x21f442f80071082 0x21ea003c00910f2 0x217c00380258692 0x1e00488790006) (w 0x1c20785790079 0x1e004800310fa 0xc3ec8705004d 0xaf4004885f10f2)) (q (w 0x217c43c8003004a 0x125c3f940278012 0xb74103844505aa 0x15408e804b0322) (w 0x214417e80010006 0x21ec004865701a6 0x21e400187d90e0a 0x217c0138841000e))) (q (q (w 0x217c01282c90012 0x9600488790006 0x202a013c1010271 0xbc4016c479118a) (w 0x21043f9803100de 0x117406e82bb0742 0x214400385f50fb2 0x24012800309a2)) (q (w 0x1a041a340078592 0xc43c800710f6 0x5a400540078012 0x11c13b82f506ee) (w 0x9622b867f0092 0x704085825b06fd 0x240c8403b88ae 0x192c1e5814a807b))))) (q (q (q (q (w 0xfe114867f06ce 0x6ac0c689510275 0x17140ed824103de 0xb34286857d074e) (w 0x68401f805f016a 0x222433f80250452 0x109a020c4570142 0x3042021c1830252)) (q (w 0x9d413d404781aa 0x92c00583ed022e 0x240a4811d0462 0x2a4c056800a80bf) (w 0x57a033c11d05ce 0x1ce3ed806f80aa 0x19c0d580df00b1 0x5cc15c88470292))) (q (q (w 0x154039806f0cae 0x15f41bc40678006 0xd2c25e83771586 0x1e1401f88c1016a) (w 0x8a41898b7f0342 0x9441d88030092 0x1f6c15d84570596 0x9600180550cfe)) (q (w 0x9201fc0410fbd 0xfc30487db002e 0xd6200bc00300aa 0x8d40b28511075e) (w 0x9dc052813f0086 0x8c01583cb09c6 0x85c1548b2d164a 0x8e1f2828d04a6)))) (q (q (q (w 0x1fac15f81a51076 0x1543ed82bb08ae 0x215a012c009110a 0x115c02a81bb0046) (w 0x86418340238012 0x1d9c32184010da2 0x1c4411f856f16b2 0x14457e84db09a6)) (q (w 0x23043ac833511f6 0x1e843cb879d0a66 0x8c24b833d006a 0x211c0ce831305e2) (w 0x943ef88110ff2 0x19c0018055001a 0x5c4428625000e 0xbf453b804a802f))) (q (q (w 0x1f6c011c11d0002 0xc02a8657002e 0x16400f81ee802f 0x70c1158a930356) (w 0x221402f82290342 0x13f431f401f8292 0x215c30182f1092e 0x7c31287f90156)) (q (w 0xb24029800300aa 0x5e0038067002e 0xc02a803b02e5 0x1fe42fe805a804b) (w 0x113c026801f10ae 0x943ef82b9108e 0x15400380170076 0x15403f88610006))))))))) (q (q (q (q (q (q (q (w 0xd24441803d0006 0x94a00bc8610006 0x220200fc0dd04ca 0x1744014017802e) (w 0x3740134025881e 0x2d6a013c1c108ba 0x6cc5be88b705ca 0x2406e845d0cfe)) (q (w 0xd6057857e8057 0x4e20780130055 0x943d4893d0101 0x9600b80070576) (w 0xf6c48983530835 0x25bc169823d011e 0x12640a186cf1156 0x1e9c3d48479090a))) (q (q (w 0x2314390827d0f5a 0x136407c8a09033a 0x1fe4408830f05e2 0x18942fe8025108e) (w 0x9c1d08013110a 0xc02a860d000e 0x1e00b80690fb6 0x13fc00382251105)) (q (w 0x1fc0018017081e 0xa82003c00300aa 0x37422e80b9021a 0x1540a480a50fb6) (w 0xc003804f0012 0xc2da8016800f 0x15403f80071106 0x187a003c8810006)))) (q (q (q (w 0x5841ff4013802a 0x794021401787f2 0xad40118a310a1e 0xcc00a86e501b2) (w 0x195c088800105fa 0x115430f861d0292 0x244a000c0090006 0xc9c2ee839f032e)) (q (w 0xcc417682e1002e 0x1e1c45388e9088a 0x1e343bc87851182 0xeea00ac00716fe) (w 0x72c0a882eb071e 0x31c00a8a150f6e 0x1e3c29981450e1a 0x2dfc22287910f0e))) (q (q (w 0x1e94189819d0d36 0x21043f588031076 0x1c2cf82bb0efe 0xb2c02a803b08ae) (w 0x560048003110a 0xdfc4a880d905b5 0x54441401784b6 0x360018073001a)) (q (w 0x2be43e2816b0f41 0x5c178819d0396 0xc3c43d87f91022 0xec00688430576) (w 0x154003807308ae 0x8a006c0090006 0x195c3ed800d0076 0x36430800300aa))))) (q (q (q (q (w 0x1f0420081cb0715 0x125c19e81af0a52 0x214c3fa85330eb2 0x2adc57c87a10f3a) (w 0x1c2b385e50006 0x7c03280790012 0x401d806f03b6 0x284442861d00aa)) (q (w 0xc22a861f0a8a 0x6430800d0fb6 0x15b4078863d01e9 0x1be446088ab1566) (w 0x159c2fe86250dee 0xa402c400d800e 0x8a41158a930356 0x284034814900be))) (q (q (w 0x2184001888500aa 0x10843fa40158002 0x1c40328853002f 0x1c32b88430156) (w 0x218415c800300aa 0xdc000c001002a 0x200c55a80c2802b 0x89442080270742)) (q (w 0x4207800709fe 0xc02a80150c6e 0x7e00481730576 0x9c081802d0061) (w 0x4268885108ba 0xc02a80150bea 0x2400f814902e6 0x96061880c8047)))) (q (q (q (w 0x134400380270206 0x5cc00180550002 0x54011801f0292 0x7e16e80c2802b) (w 0x420780150b71 0xbc42340158006 0x54000840f095e 0x92011c0090006)) (q (w 0xe840138025956e 0x221400080070fb6 0x8e01180650006 0xb740cf8a3515f1) (w 0x187c04381cf0a8a 0x10342f882b3066e 0x1c25580e30392 0x8a013c00308b6))) (q (q (w 0x8e001805504f2 0x220a014c0ff0001 0x2140904015802a 0xbfc0238b9b00c2) (w 0x1f6423080d5038e 0x24000800310a2 0xbd400f880c8057 0x2e6c030800b118e)) (q (w 0x3540e382ff008e 0x4003800308c2 0xac3ed801f8052 0x210400f87d08057) (w 0x2400a80230056 0xbac5c980e6803f 0x1f6c230896d00c6 0x1ca40d7880d0f82)))))) (q (q (q (q (q (w 0x214c3fa8ab7001a 0x43068003061e 0x210c0148637000e 0x8c00a801f00ca) (w 0x36001805504f2 0x54000809d0005 0x1940138024803f 0x18dc00a8001000e)) (q (w 0x28244064023803e 0x19421782e90f4e 0x1c00f800110a6 0x8e455140238046) (w 0x195c22d80a5000a 0x3400a81490006 0x4a002c0090046 0x340a4800308c2))) (q (q (w 0x4e01187db002a 0x73c47980350415 0xb8c57c8a370f3a 0xd8c3ba836f0022) (w 0xba423381710902 0x21dc0ba8567067a 0x189432b80130866 0x214c1ee8007003e)) (q (w 0x240008005001a 0x6a000c00300aa 0xe004829304ee 0x7412980450975) (w 0x27e2002cc750552 0x15a003c00b046e 0x52405287db01ba 0x52419180908017)))) (q (q (q (w 0x1e0548006801b 0xc740b782ab03f9 0x7ac15882ad0072 0x5240528243000e) (w 0xe7c0074007801a 0x1de431e84151676 0x1d2445388ab0832 0x2ea404687450e86)) (q (w 0x184407c84c70352 0x17f41e18567097e 0xb2400580c4801f 0x4ea005c88303ae) (w 0x4443401188be 0x214c06e80108027 0x1443040118016 0x117c60a8b810c26))) (q (q (w 0x19bc259859a800b 0x61c11b84e705ca 0x3740dc88c7030a 0x203421a800e802b) (w 0x5443b88431102 0x1514442800510da 0x27fc0018c15027e 0x2e0418c80dd08be)) (q (w 0x214c004800b0026 0x33449040038022 0x1fcc1e1843f0912 0x16004887910d6) (w 0x220403281fb10d9 0xc6412f8459110a 0xc00580131702 0x220417b8876801f))))) (q (q (q (q (w 0x218443681e70023 0x2e0418c8003001e 0xe004800b0026 0x21b4442801110a5) (w 0x27f44ff893910c2 0xc645c0800303b6 0x1f6c004800b0026 0xc64440400384f2)) (q (w 0xa2c181400f8026 0xc006820703fa 0x4c0038852801b 0x1e00480030a3e) (w 0x2552007c00f0015 0x82c15081a30356 0x1fcc05780b705e2 0x14243a282e9000a))) (q (q (w 0x604442800f0786 0x4c12c8319001a 0x13fc00383f1087e 0x2400580030042) (w 0x1f6c00b8064800b 0x2214007886d1702 0x1c0098259001a 0xe0058003000a)) (q (w 0xb1c0014005856e 0x2e1628002800f 0x1f6c441845f11c5 0x214c0058013000e) (w 0x240b8400d9102 0x24e4000809a801f 0x167c44281d703ee 0xb140018009001a)))) (q (q (q (w 0x89c17d40018006 0x1c3ef886501ba 0x4c12c807d0292 0x60058001110a) (w 0x73c08185d10ee9 0x1f7c43d82c11676 0xf0c0eb8149000e 0x4131800f10da)) (q (w 0x60018009001a 0x167c00081f7013d 0xb140048003001a 0xc02a88530006) (w 0xa003c3f10003 0x2d9c54f400b8f12 0xc009800b0cee 0xadc00c87d0801b))) (q (q (w 0xc006800b058a 0x1ac001400f8012 0x1f640fc87dc8023 0x4416288850fae) (w 0x2c006800f04b2 0x2400080030026 0x360058013144a 0x2ae43a283a51019)) (q (w 0xcf42a7846505be 0x1b421681490c3a 0x21b4430884310ee 0x18dc0098677000a) (w 0x4005800d03ce 0x160048003000e 0x218443b80bb1101 0x1c00681e7000a))))))) (w 0xc02a80010012 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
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
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h36 h51 h64 h100 h115 h122 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4003 u51 51) u115 115)
  have u81 := (R (R Z4004 u51 51) u115 115)
  have u33 := (R (R Z4089 u51 51) u115 115)
  have u97 := (R (R Z4090 u51 51) u115 115)
  have u53 := (R (R Z4148 u51 51) u115 115)
  have u117 := (R (R Z4149 u51 51) u115 115)
  have good : Claims4 f s2753261 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3964,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1031,Z2142,(R u57 Z2953 57)⟩,⟨⟨Z344,(R (R Z4150 u51 51) u115 115),Z344,Z344⟩,(R u121 Z1268 121),Z2335,Z3307⟩,⟨Z539,Z1545,(R Z2456 u64 64),Z3619⟩,⟨Z749,(R u37 Z1911 37),Z2797,Z3840⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4031,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1085 21),(R Z2217 u123 123),(R (R Z3104 u92 92) u122 122)⟩,⟨(R u1 Z417 1),(R (R Z1338 u92 92) u122 122),Z2358,Z3341⟩,⟨Z564,Z1596,Z2541,Z3708⟩,⟨(R u32 Z783 32),(R u37 Z1971 37),Z2860,Z3879⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4057,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1133 21),Z2235,(R Z3182 u64 64)⟩,⟨Z479,(R u32 (R u28 Z1406 28) 32),Z2385,Z3446⟩,⟨Z619,(R u36 Z1728 36),(R Z2592 u122 122),Z3756⟩,⟨Z810,Z2025,Z2906,(R (R Z3911 u51 51) u115 115)⟩⟩,⟨⟨⟨Z181,(R (R Z4126 u51 51) u115 115),Z181,Z181⟩,(R u32 Z1199 32),Z2268,(R Z3235 u64 64)⟩,⟨Z503,(R u32 Z1503 32),Z2412,Z3524⟩,⟨Z690,(R u36 Z1829 36),(R (R Z2696 u100 100) u115 115),Z3797⟩,⟨Z927,(R u57 Z2074 57),(R u57 Z2926 57),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3972,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1040 u92 92),(R Z2167 u122 122),(R u57 Z3000 57)⟩,⟨⟨Z360,Z4162,Z360,Z360⟩,(R u121 Z1280 121),Z2341,Z3318⟩,⟨Z544,Z1553,(R Z2461 u64 64),Z3654⟩,⟨Z760,(R u101 Z1932 101),(R Z2804 u117 117),Z3860⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4039,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1104 85),(R Z2222 u123 123),(R u57 Z3112 57)⟩,⟨(R u65 Z443 65),Z1381,Z2367,Z3412⟩,⟨Z592,(R Z1600 u96 96),Z2562,Z3715⟩,⟨(R u32 Z787 32),(R u101 Z1986 101),Z2869,Z3883⟩⟩,⟨⟨⟨Z139,Z4063,Z139,Z139⟩,(R u85 Z1157 85),(R u36 Z2240 36),Z3200⟩,⟨Z488,(R u32 (R u28 Z1413 28) 32),Z2390,Z3460⟩,⟨(R Z643 u5 5),Z1756,(R u36 Z2659 36),Z3761⟩,⟨Z818,Z2031,Z2911,Z3918⟩⟩,⟨⟨⟨Z284,Z4132,Z284,Z284⟩,Z1205,(R u37 Z2285 37),(R Z3259 u123 123)⟩,⟨Z507,(R u32 Z1512 32),Z2417,Z3555⟩,⟨Z700,(R u36 Z1843 36),Z2765,Z3821⟩,⟨Z936,(R u121 Z2100 121),(R u121 Z2940 121),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3978,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1062 85),Z2191,(R u57 Z3015 57)⟩,⟨⟨Z402,Z4166,Z402,Z402⟩,Z1294,Z2345,Z3325⟩,⟨Z548,(R u32 Z1562 32),Z2477,Z3663⟩,⟨Z773,(R u101 Z1937 101),(R (R Z2829 u51 51) u53 53),Z3864⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4043 u51 51) u115 115),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1109 85),Z2226,(R u121 Z3137 121)⟩,⟨Z465,(R (R Z1391 u92 92) u123 123),Z2371,Z3425⟩,⟨Z604,(R u32 (R u28 Z1617 28) 32),Z2567,Z3721⟩,⟨(R u32 Z793 32),(R u101 Z1998 101),(R Z2884 u64 64),Z3896⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4116,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u85 Z1167 85),Z2252,(R Z3207 u122 122)⟩,⟨Z495,(R u85 Z1478 85),Z2395,Z3489⟩,⟨Z650,Z1765,(R u36 Z2664 36),Z3769⟩,⟨Z901,Z2051,(R u57 Z2917 57),Z3924⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4138,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1220,(R u101 Z2311 101),Z3291⟩,⟨Z522,(R u32 Z1516 32),Z2425,Z3570⟩,⟨Z719,(R u101 Z1889 101),Z2771,Z3825⟩,⟨Z979,Z2117,(R u121 Z2944 121),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4018,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1077 21),Z2195,(R (R Z3099 u122 122) u123 123)⟩,⟨Z406,Z1313,Z2349,Z3331⟩,⟨Z555,Z1572,Z2486,Z3670⟩,⟨Z777,(R u37 Z1959 37),Z2842,Z3874⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4049,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1128,Z2230,Z3178⟩,⟨Z475,(R u32 (R u28 Z1400 28) 32),Z2377,Z3433⟩,⟨(R Z614 u92 92),(R u36 Z1723 36),Z2583,Z3737⟩,⟨Z804,(R u36 Z2017 36),Z2897,Z3907⟩⟩,⟨⟨⟨Z173,Z4122,Z173,Z173⟩,(R u85 Z1171 85),Z2259,Z3225⟩,⟨Z499,(R u85 Z1488 85),Z2401,Z3517⟩,⟨Z671,(R (R (R Z1812 u97 97) u100 100) u115 115),Z2686,Z3778⟩,⟨Z922,(R Z2060 u100 100),(R u57 Z2922 57),Z3932⟩⟩,⟨⟨⟨Z331,Z4144,Z331,Z331⟩,(R Z1232 u96 96),Z2329,Z3296⟩,⟨Z531,Z1533,Z2429,Z3615⟩,⟨Z724,(R u37 Z1906 37),Z2790,Z3829⟩,⟨(R u28 Z1000 28),Z2138,(R u57 Z2949 57),Z3958⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3965,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R Z1036 u92 92),Z2143,(R u57 Z2954 57)⟩,⟨⟨Z346,(R (R Z4151 u51 51) u115 115),Z346,Z346⟩,(R u121 Z1271 121),Z2336,(R Z3314 u96 96)⟩,⟨Z541,Z1546,(R Z2458 u64 64),Z3620⟩,⟨Z751,(R u37 Z1913 37),Z2799,Z3854⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4032,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1086 21),(R Z2219 u123 123),Z3105⟩,⟨(R u65 Z434 65),(R (R Z1340 u92 92) u122 122),Z2359,Z3372⟩,⟨Z565,Z1597,Z2548,Z3710⟩,⟨Z784,(R u37 Z1974 37),Z2862,Z3880⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4058 u51 51) u115 115),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1144 21),Z2236,Z3183⟩,⟨Z480,(R u32 (R u28 Z1407 28) 32),Z2387,Z3447⟩,⟨Z621,Z1729,(R Z2593 u122 122),Z3758⟩,⟨Z812,(R u36 Z2028 36),Z2908,Z3914⟩⟩,⟨⟨⟨Z184,Z4129,Z184,Z184⟩,(R u32 Z1200 32),(R Z2270 u100 100),(R Z3236 u64 64)⟩,⟨Z504,(R u32 Z1504 32),Z2413,Z3525⟩,⟨Z694,(R u36 Z1839 36),(R (R Z2697 u100 100) u115 115),Z3810⟩,⟨Z929,(R u57 Z2080 57),(R u57 Z2927 57),Z3939⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3973,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R Z1041 u92 92),(R Z2168 u122 122),(R u57 Z3002 57)⟩,⟨⟨Z377,Z4163,Z377,Z377⟩,(R Z1282 u81 81),Z2342,Z3319⟩,⟨Z545,(R u32 Z1557 32),Z2464,Z3656⟩,⟨Z761,(R u101 Z1933 101),Z2806,Z3861⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4040,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1106 85),Z2223,(R u57 Z3117 57)⟩,⟨(R u65 Z447 65),Z1384,Z2368,Z3415⟩,⟨Z595,(R Z1603 u96 96),Z2563,Z3716⟩,⟨(R u32 Z789 32),(R u101 Z1988 101),Z2875,Z3885⟩⟩,⟨⟨⟨Z141,Z4064,Z141,Z141⟩,(R u85 Z1158 85),(R u36 Z2241 36),Z3204⟩,⟨Z489,(R u28 Z1418 28),Z2391,Z3462⟩,⟨Z645,Z1758,(R u36 Z2661 36),Z3762⟩,⟨Z821,Z2045,(R u57 Z2914 57),Z3919⟩⟩,⟨⟨⟨Z287,Z4133,Z287,Z287⟩,Z1214,(R u37 Z2291 37),(R Z3260 u123 123)⟩,⟨Z512,(R u32 Z1513 32),Z2418,Z3564⟩,⟨Z705,(R u36 Z1844 36),Z2766,Z3822⟩,⟨Z967,(R u121 Z2102 121),(R u121 Z2941 121),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3979,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1066 85),Z2192,Z3052⟩,⟨⟨Z403,Z4167,Z403,Z403⟩,(R u28 Z1299 28),Z2346,Z3326⟩,⟨Z550,(R u32 Z1563 32),Z2478,Z3665⟩,⟨Z774,(R u101 Z1938 101),(R (R Z2832 u51 51) u53 53),Z3866⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4046,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1110 85),Z2227,(R u121 Z3138 121)⟩,⟨Z466,(R (R Z1392 u92 92) u123 123),Z2372,Z3427⟩,⟨Z606,(R u32 (R u28 Z1618 28) 32),Z2571,Z3722⟩,⟨(R u32 Z794 32),(R u101 Z2000 101),(R Z2885 u64 64),Z3897⟩⟩,⟨⟨⟨(R u36 Z159 36),(R (R Z4117 u51 51) u115 115),(R u36 Z159 36),(R u36 Z159 36)⟩,(R u85 Z1168 85),Z2253,(R Z3209 u122 122)⟩,⟨Z496,(R u85 Z1481 85),Z2398,Z3495⟩,⟨(R Z665 u69 69),(R u36 Z1770 36),(R u36 Z2666 36),Z3773⟩,⟨Z903,Z2052,(R u57 Z2919 57),Z3929⟩⟩,⟨⟨⟨Z308,Z4139,Z308,Z308⟩,Z1221,(R u101 Z2313 101),Z3292⟩,⟨Z525,Z1518,Z2426,Z3583⟩,⟨Z720,(R u101 Z1891 101),(R Z2776 u53 53),Z3826⟩,⟨(R (R Z985 u81 81) u115 115),Z2130,(R (R (R u121 Z2945 121) u122 122) u123 123),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4023,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1079 21),Z2196,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨(R u1 Z408 1),Z1331,Z2353,Z3333⟩,⟨Z557,Z1591,Z2487,Z3672⟩,⟨Z779,(R u37 Z1960 37),(R (R Z2855 u115 115) u117 117),Z3875⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4054,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1129,(R u36 Z2231 36),(R Z3179 u64 64)⟩,⟨Z476,(R u32 (R u28 Z1401 28) 32),Z2379,Z3439⟩,⟨(R Z615 u92 92),(R u36 Z1724 36),Z2586,Z3739⟩,⟨Z805,Z2019,Z2900,Z3908⟩⟩,⟨⟨⟨Z175,Z4123,Z175,Z175⟩,Z1182,Z2261,(R Z3232 u64 64)⟩,⟨Z500,Z1496,Z2402,Z3519⟩,⟨Z676,(R (R (R Z1814 u97 97) u100 100) u115 115),Z2688,Z3780⟩,⟨Z923,Z2064,(R u57 Z2923 57),(R (R Z3933 u51 51) u115 115)⟩⟩,⟨⟨⟨Z333,Z4145,Z333,Z333⟩,(R u57 Z1251 57),Z2330,Z3301⟩,⟨Z532,Z1536,Z2430,Z3616⟩,⟨Z737,(R u37 Z1907 37),Z2792,Z3830⟩,⟨Z1012,Z2139,(R u57 Z2950 57),Z3959⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3970,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1037 u92 92),(R Z2164 u122 122),(R u57 Z2955 57)⟩,⟨⟨(R Z349 u69 69),(R (R Z4152 u51 51) u115 115),(R Z349 u69 69),(R Z349 u69 69)⟩,(R u121 Z1274 121),Z2339,(R Z3315 u96 96)⟩,⟨Z542,(R Z1547 u96 96),(R Z2459 u64 64),Z3652⟩,⟨Z756,(R u37 Z1915 37),(R Z2802 u117 117),Z3858⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4033,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1102,(R Z2220 u123 123),(R u57 Z3106 57)⟩,⟨(R u65 Z437 65),Z1341,Z2361,Z3390⟩,⟨Z566,Z1598,Z2551,Z3712⟩,⟨(R u32 Z785 32),Z1983,Z2863,Z3881⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4061,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1145 21),(R u36 Z2237 36),(R Z3184 u64 64)⟩,⟨Z481,(R u32 (R u28 Z1411 28) 32),Z2388,Z3449⟩,⟨Z622,Z1732,Z2647,Z3759⟩,⟨Z814,(R u36 Z2029 36),Z2909,Z3915⟩⟩,⟨⟨⟨Z262,Z4130,Z262,Z262⟩,Z1201,(R Z2271 u100 100),Z3247⟩,⟨Z505,Z1507,Z2414,Z3528⟩,⟨Z697,(R u36 Z1840 36),Z2753,Z3816⟩,⟨(R Z932 u81 81),(R u121 Z2093 121),(R u57 Z2929 57),Z3940⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z3974 u51 51) u115 115),Z35,Z35⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z2169 u122 122),(R u57 Z3011 57)⟩,⟨⟨Z400,Z4164,Z400,Z400⟩,Z1288,Z2343,Z3321⟩,⟨Z546,(R u32 Z1559 32),Z2470,Z3658⟩,⟨Z771,(R u101 Z1934 101),Z2814,Z3862⟩⟩,⟨⟨⟨Z87,Z4041,Z87,Z87⟩,(R u85 Z1107 85),Z2224,(R u57 Z3118 57)⟩,⟨Z455,(R (R Z1389 u92 92) u123 123),Z2369,Z3420⟩,⟨Z598,(R u32 Z1609 32),Z2565,Z3718⟩,⟨Z790,(R u101 Z1995 101),(R Z2880 u64 64),Z3886⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4114,(R u36 Z148 36),(R u36 Z148 36)⟩,(R u85 Z1159 85),(R u36 Z2243 36),(R Z3205 u122 122)⟩,⟨Z491,(R u21 Z1449 21),Z2392,Z3463⟩,⟨Z647,(R (R Z1760 u97 97) u100 100),Z2662,Z3763⟩,⟨(R Z827 u96 96),Z2046,(R u57 Z2915 57),Z3922⟩⟩,⟨⟨⟨Z288,(R (R Z4134 u51 51) u115 115),Z288,Z288⟩,Z1215,Z2299,(R Z3262 u123 123)⟩,⟨Z516,(R u32 Z1514 32),Z2420,Z3568⟩,⟨Z713,(R u37 Z1875 37),Z2768,Z3823⟩,⟨Z968,(R u121 Z2106 121),(R u121 Z2942 121),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3980,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2193,(R Z3073 u64 64)⟩,⟨Z404,(R u28 Z1300 28),Z2347,Z3327⟩,⟨Z551,Z1569,Z2482,Z3666⟩,⟨Z775,(R u101 Z1939 101),Z2840,Z3868⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4047,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1111 85),(R u36 Z2228 36),(R u121 Z3144 121)⟩,⟨Z469,(R u32 (R u28 Z1395 28) 32),Z2374,Z3428⟩,⟨(R Z612 u92 92),(R (R u32 Z1630 32) u64 64),Z2579,Z3724⟩,⟨(R u32 Z796 32),Z2011,Z2886,Z3901⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4120,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u85 Z1169 85),Z2255,(R Z3210 u122 122)⟩,⟨Z497,(R u85 Z1482 85),Z2399,Z3496⟩,⟨(R Z669 u69 69),(R u36 Z1774 36),(R Z2669 u51 51),Z3774⟩,⟨(R Z904 u17 17),Z2057,(R u57 Z2920 57),Z3930⟩⟩,⟨⟨⟨Z309,Z4140,Z309,Z309⟩,Z1227,(R u101 Z2317 101),Z3293⟩,⟨Z528,Z1519,Z2427,Z3613⟩,⟨Z721,(R u101 Z1895 101),(R Z2777 u53 53),Z3827⟩,⟨(R (R Z988 u81 81) u115 115),Z2132,(R u57 Z2947 57),(R (R Z3954 u51 51) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4025,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1080 21),Z2200,(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨(R u1 Z411 1),(R (R Z1336 u92 92) u122 122),Z2354,Z3335⟩,⟨Z558,Z1592,(R (R (R (R Z2511 u17 17) u33 33) u51 51) u53 53),Z3680⟩,⟨(R u32 Z780 32),(R u37 Z1961 37),(R (R Z2858 u115 115) u117 117),Z3876⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4055,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1131 21),(R u36 Z2232 36),(R Z3180 u64 64)⟩,⟨Z477,(R u28 Z1404 28),Z2382,Z3441⟩,⟨(R Z616 u92 92),(R u36 Z1726 36),(R Z2589 u122 122),Z3742⟩,⟨Z807,Z2020,Z2901,Z3909⟩⟩,⟨⟨⟨Z178,Z4124,Z178,Z178⟩,(R u32 Z1191 32),Z2262,(R Z3233 u64 64)⟩,⟨Z501,Z1500,Z2409,Z3521⟩,⟨Z677,(R u36 Z1819 36),Z2691,Z3782⟩,⟨Z924,(R u57 Z2067 57),(R u57 Z2924 57),Z3936⟩⟩,⟨⟨⟨Z334,Z4146,Z334,Z334⟩,(R Z1256 u17 17),Z2332,Z3302⟩,⟨Z533,Z1543,Z2432,Z3617⟩,⟨Z747,(R u37 Z1908 37),Z2793,Z3833⟩,⟨Z1019,Z2140,(R u57 Z2951 57),Z3960⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3971,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1039 u92 92),(R Z2166 u122 122),(R u57 Z2956 57)⟩,⟨⟨(R Z352 u69 69),(R (R Z4153 u51 51) u115 115),(R Z352 u69 69),(R Z352 u69 69)⟩,(R u121 Z1277 121),Z2340,Z3317⟩,⟨Z543,(R Z1550 u96 96),(R Z2460 u64 64),Z3653⟩,⟨Z757,Z1931,(R Z2803 u117 117),Z3859⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4034,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1103 85),(R Z2221 u123 123),(R u57 Z3111 57)⟩,⟨(R u65 Z441 65),Z1353,Z2365,Z3399⟩,⟨Z587,Z1599,Z2560,Z3713⟩,⟨Z786,(R u101 Z1985 101),Z2866,Z3882⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4062,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1156 85),(R u36 Z2238 36),Z3199⟩,⟨Z486,(R u32 (R u28 Z1412 28) 32),Z2389,Z3458⟩,⟨(R Z639 u5 5),Z1755,Z2658,Z3760⟩,⟨Z816,(R u36 Z2030 36),Z2910,Z3917⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4131,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u32 Z1202 32),(R u37 Z2284 37),(R Z3258 u123 123)⟩,⟨Z506,(R u32 Z1511 32),Z2415,Z3546⟩,⟨Z698,(R u36 Z1842 36),Z2764,Z3820⟩,⟨(R Z934 u81 81),(R u121 Z2096 121),(R u121 Z2939 121),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3977,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1060 85),Z2170,(R u57 Z3012 57)⟩,⟨⟨Z401,Z4165,Z401,Z401⟩,(R u28 Z1290 28),Z2344,Z3322⟩,⟨Z547,(R u32 Z1560 32),Z2471,Z3661⟩,⟨Z772,(R u101 Z1936 101),Z2815,Z3863⟩⟩,⟨⟨⟨Z88,Z4042,Z88,Z88⟩,(R u85 Z1108 85),(R u36 Z2225 36),(R u121 Z3132 121)⟩,⟨Z459,(R (R Z1390 u92 92) u123 123),Z2370,Z3424⟩,⟨Z600,(R u32 (R u28 Z1612 28) 32),Z2566,Z3719⟩,⟨(R u32 Z791 32),(R u101 Z1996 101),(R Z2881 u64 64),Z3895⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4115,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u85 Z1166 85),Z2250,(R Z3206 u122 122)⟩,⟨Z492,(R u85 Z1475 85),Z2394,Z3467⟩,⟨Z648,(R (R Z1761 u97 97) u100 100),(R u36 Z2663 36),Z3764⟩,⟨Z883,Z2047,(R u57 Z2916 57),Z3923⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4137,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1218,(R u101 Z2304 101),(R Z3263 u123 123)⟩,⟨Z519,(R u32 Z1515 32),Z2421,Z3569⟩,⟨Z718,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2770,Z3824⟩,⟨Z970,(R Z2112 u97 97),(R u121 Z2943 121),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4017,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1076,Z2194,Z3095⟩,⟨Z405,(R u28 Z1302 28),Z2348,Z3328⟩,⟨Z554,Z1571,Z2484,Z3668⟩,⟨Z776,(R u101 Z1941 101),Z2841,Z3873⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4048,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1112 85),Z2229,Z3158⟩,⟨Z472,(R u32 (R u28 Z1399 28) 32),Z2375,Z3430⟩,⟨Z613,Z1712,Z2580,Z3735⟩,⟨(R u32 Z797 32),(R u36 Z2016 36),Z2896,Z3902⟩⟩,⟨⟨⟨Z172,Z4121,Z172,Z172⟩,(R u85 Z1170 85),Z2256,Z3211⟩,⟨Z498,(R u85 Z1487 85),Z2400,Z3508⟩,⟨(R Z670 u69 69),Z1809,Z2684,Z3776⟩,⟨Z920,(R Z2058 u100 100),(R u57 Z2921 57),Z3931⟩⟩,⟨⟨⟨(R Z323 u5 5),(R (R Z4141 u51 51) u115 115),(R Z323 u5 5),(R Z323 u5 5)⟩,(R Z1230 u96 96),Z2325,Z3295⟩,⟨Z530,Z1532,Z2428,Z3614⟩,⟨Z723,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2778 u53 53),Z3828⟩,⟨Z989,Z2135,(R u57 Z2948 57),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R (R Z4027 u51 51) u115 115),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1083 21),Z2203,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨(R u1 Z414 1),(R (R Z1337 u92 92) u122 122),Z2356,Z3339⟩,⟨Z560,Z1595,(R (R (R (R Z2537 u81 81) u97 97) u115 115) u117 117),Z3707⟩,⟨Z781,(R u37 Z1970 37),Z2859,Z3878⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4056,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1132 21),(R u36 Z2234 36),(R Z3181 u64 64)⟩,⟨Z478,(R u32 (R u28 Z1405 28) 32),Z2383,Z3445⟩,⟨(R Z617 u92 92),(R u36 Z1727 36),(R Z2591 u122 122),Z3746⟩,⟨Z808,(R u36 Z2022 36),Z2902,Z3910⟩⟩,⟨⟨⟨Z179,Z4125,Z179,Z179⟩,(R u32 Z1197 32),Z2265,(R Z3234 u64 64)⟩,⟨Z502,(R u32 Z1501 32),Z2411,Z3522⟩,⟨Z678,(R u36 Z1821 36),(R (R Z2694 u100 100) u115 115),Z3783⟩,⟨Z926,(R u57 Z2070 57),(R u57 Z2925 57),Z3937⟩⟩,⟨⟨⟨Z335,Z4147,Z335,Z335⟩,(R u121 Z1265 121),Z2333,Z3304⟩,⟨Z536,Z1544,Z2435,Z3618⟩,⟨Z748,(R u37 Z1910 37),Z2794,Z3835⟩,⟨Z1025,Z2141,(R u57 Z2952 57),Z3963⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
