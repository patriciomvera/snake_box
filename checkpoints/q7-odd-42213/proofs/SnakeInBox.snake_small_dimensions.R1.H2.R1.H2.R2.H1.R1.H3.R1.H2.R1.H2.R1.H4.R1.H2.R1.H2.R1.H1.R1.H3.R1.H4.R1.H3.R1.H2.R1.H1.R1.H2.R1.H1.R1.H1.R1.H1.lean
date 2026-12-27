import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2753178 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 117659824472116) (lf 57349) (lf 57349)) (lf 56627600613383) (lf 745551) (lf 16712007864)) (node (lf 9961593105864873598982) (lf 12819243183) (lf 14295908548) (lf 3473689)) (node (lf 47832447000599) (lf 855784546461073558) (lf 15101321423) (lf 3490121)) (node (lf 846764701413228684) (lf 860289795624386718) (lf 128108608659625) (lf 3449251))) (node (node (node (lf 11074117765) (lf 126457259802696) (lf 11074117765) (lf 11074117765)) (lf 1384489) (lf 14027432077) (lf 8389501021)) (node (lf 10134659219) (lf 97318457409704) (lf 122060220711062) (lf 3227943)) (node (lf 118208171532423) (lf 4228341787) (lf 15101313184) (lf 3424599)) (node (lf 8191075032088930599054) (lf 55531042086981) (lf 138554371571884) (lf 92368640737296))) (node (node (node (lf 7305658333200028598407) (lf 138553498501216) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1433773) (lf 16040845519) (lf 1024097)) (node (lf 46730922074117) (lf 1482805) (lf 6376104027) (lf 3309875)) (node (lf 101715631349909) (lf 8389107765) (lf 130307766132933) (lf 3318163)) (node (lf 88521357598865) (lf 47834058006599) (lf 811091) (lf 86871887822876))) (node (node (lf 110511187370119) (lf 11611185293) (lf 5704933395) (lf 3383707)) (node (lf 99516071190661) (lf 1499191) (lf 68725718556701) (lf 3408193)) (node (lf 981886983952621714) (lf 1564735) (lf 1071984270166999238) (lf 3539303)) (node (lf 10773348923201055662084) (lf 44535120453701) (lf 8389566549) (lf 126454441230366)))) (node (node (node (node (lf 1106053) (lf 138550545711156) (lf 1106053) (lf 1106053)) (lf 10847144907794660253702) (lf 1794255) (lf 8389615675)) (node (lf 96217938911367) (lf 12819226767) (lf 14295793812) (lf 3326235)) (node (lf 47832447049751) (lf 101717107875993) (lf 14967070879) (lf 3260747)) (node (lf 52231030448159) (lf 516145) (lf 136904835899561) (lf 3162491))) (node (node (node (lf 1543577607) (lf 125358553464916) (lf 1543577607) (lf 1543577607)) (lf 10920940892388331929636) (lf 1695823) (lf 16980590828)) (node (lf 10403111059) (lf 1466419) (lf 48934106603545) (lf 3408169)) (node (lf 1253401) (lf 12819341499) (lf 6913040483) (lf 3359067)) (node (lf 2214846493) (lf 11953940565911115702276) (lf 16040911055) (lf 85772107743256))) (node (node (node (lf 40134925950983) (lf 1884262) (lf 40134925950983) (lf 40134925950983)) (lf 1417261) (lf 53331750412361) (lf 3195139)) (node (lf 46732801187861) (lf 11363464594523139899412) (lf 8255168603) (lf 3506485)) (node (lf 828750302635278484) (lf 68723570810909) (lf 1044961022799544484) (lf 3162467)) (node (lf 123705863938193) (lf 56630687883271) (lf 2056419) (lf 109961632350236))) (node (node (lf 110511187370117) (lf 15906218125) (lf 14698586323) (lf 3326217)) (node (lf 117108525670533) (lf 11437260579116744491030) (lf 53332690034775) (lf 3227973)) (node (lf 51131384569883) (lf 4228309023) (lf 66527500755045) (lf 3211631)) (node (lf 99517145063557) (lf 99135754527527676485877768) (lf 7852433461) (lf 100066832859176)))) (node (node (node (node (lf 1409359877) (lf 125356540198966) (lf 1409359877) (lf 1409359877)) (lf 96218610196615) (lf 6241787981) (lf 16980599003)) (node (lf 82209907429028706310520840) (lf 26941189333009) (lf 103367511432038939215151174) (lf 3522847)) (node (lf 100615582834835) (lf 136901614280873) (lf 8265145767599913156766) (lf 3342673)) (node (lf 86441664369572614550798350) (lf 401441) (lf 1049465172316979368) (lf 3309947))) (node (node (node (lf 4764917767) (lf 125358687682646) (lf 4764917767) (lf 4764917767)) (lf 6789194545579406164104) (lf 7449731143) (lf 16040845503)) (node (lf 15944596496403) (lf 3959873587) (lf 66526426882121) (lf 3162411)) (node (lf 10330573015638421454868) (lf 9224227824150620029082) (lf 1876069) (lf 3244381)) (node (lf 6509830175) (lf 117111478853765) (lf 974965) (lf 100065759117336))) (node (node (node (lf 40133852274697) (lf 138555109113976) (lf 40133852274697) (lf 40133852274697)) (lf 4094009381) (lf 123709085573265) (lf 3293443)) (node (lf 99516071190675) (lf 11363716799950764670996) (lf 53332555817045) (lf 3473719)) (node (lf 32437673631771) (lf 103915996946589) (lf 108203214782563847118798918) (lf 3391845)) (node (lf 29140078370853) (lf 127007486189767) (lf 1859763) (lf 1277980))) (node (node (lf 110512261243017) (lf 4228259887) (lf 981902380739747986) (lf 3522833)) (node (lf 1237015) (lf 11437512784544503480342) (lf 52232641437727) (lf 3162439)) (node (lf 85837127663781805736280076) (lf 11732412989545260630046) (lf 66527500754985) (lf 3342703)) (node (lf 810742502202318980) (lf 1044949476249747652) (lf 7986798679) (lf 125355600674856)))) (node (node (node (node (lf 4630683653) (lf 138550679928886) (lf 4630683653) (lf 4630683653)) (lf 127004935774343) (lf 5167947789) (lf 16846119099)) (node (lf 7674638256168252833928) (lf 3288702993) (lf 103367511432038939215052822) (lf 3309861)) (node (lf 118207768879239) (lf 1116994424494424216) (lf 6510321753) (lf 3490133)) (node (lf 122608365609119) (lf 55530505183301) (lf 1639378441399271468) (lf 3506557))) (node (node (node (lf 13355786375) (lf 125359358771296) (lf 13355786375) (lf 13355786375)) (lf 385069) (lf 14027448519) (lf 15973728446)) (node (lf 46732801122323) (lf 12550840499) (lf 48933972287513) (lf 3309867)) (node (lf 88520954929301) (lf 33539064504349) (lf 107598678076773038304280612) (lf 3162463)) (node (lf 2214797329) (lf 125908377182341) (lf 974931) (lf 126454038577176))) (node (node (lf 79791760533807327459983364) (lf 11879686309) (lf 941365585509941392) (lf 3416479)) (node (lf 117110136283283) (lf 846777897163571348) (lf 68725987057749) (lf 3162431)) (node (lf 87421711769747) (lf 851282596235411612) (lf 131407277777095) (lf 3359079)) (node (lf 55528088969221) (lf 127007083520135) (lf 8121131109) (lf 100066161770526))) (node (node (lf 95117487743109) (lf 4228243471) (lf 102762089264516544363790356) (lf 3277079)) (node (lf 30238650343447) (lf 855785096552530086) (lf 123710025195679) (lf 3342663)) (node (lf 86322065875085) (lf 105015642808479) (lf 57731139051561) (lf 3539315)) (node (lf 30239724216359) (lf 1044949476249747592) (lf 13872496543863466164312) (lf 138549740404776))))) (node (node (node (node (node (lf 155653) (lf 123157382692916) (lf 155653) (lf 155653)) (lf 56628540203047) (lf 181425459019852) (lf 16712007864)) (node (lf 87420906365063) (lf 16040468655) (lf 14295908500) (lf 3490073)) (node (lf 47830836371475) (lf 101717107974313) (lf 123710025097375) (lf 3162443)) (node (lf 846764701413179532) (lf 4228358177) (lf 136904835915977) (lf 3473785))) (node (node (node (lf 11074183301) (lf 1638472) (lf 11074183301) (lf 11074183301)) (lf 26940786663461) (lf 15906480325) (lf 8389369917)) (node (lf 10403094675) (lf 97318457409680) (lf 53332287348821) (lf 3309863)) (node (lf 118209782210711) (lf 8254906427) (lf 123709957996704) (lf 3473751)) (node (lf 8191210140627843104918) (lf 55531042021381) (lf 1957999) (lf 109960827043856))) (node (node (node (lf 1122313) (lf 126459138850916) (lf 1122313) (lf 1122313)) (lf 1532077) (lf 14966972559) (lf 991329)) (node (lf 46732801155093) (lf 33538661834773) (lf 8255152219) (lf 3375413)) (node (lf 101715094446217) (lf 4094009373) (lf 130307497435301) (lf 3342687)) (node (lf 123705863954585) (lf 56630687899719) (lf 811059) (lf 92369446043676))) (node (node (lf 110512261111943) (lf 15906218149) (lf 5839151123) (lf 3178761)) (node (lf 117108257235077) (lf 34638307680279) (lf 105181121531399715726917660) (lf 3522881)) (node (lf 1286173) (lf 4228341815) (lf 1071984270166999206) (lf 3178861)) (node (lf 10773348927599370608644) (lf 40136939708425) (lf 8389566517) (lf 1294366)))) (node (node (node (node (lf 1204357) (lf 109963377180726) (lf 1204357) (lf 1204357)) (lf 10847144912192706764806) (lf 14631420108) (lf 8255135803)) (node (lf 927837190414786694) (lf 16040583343) (lf 1761367) (lf 3490077)) (node (lf 47832446984199) (lf 136901614297257) (lf 14967038159) (lf 3293515)) (node (lf 34636696870935) (lf 4094042145) (lf 128108474212521) (lf 3187075))) (node (node (node (lf 2617319431) (lf 1736788) (lf 2617319431) (lf 2617319431)) (lf 10920940888539839889416) (lf 5436465223) (lf 139105000063164)) (node (lf 14161207443) (lf 3691421747) (lf 53332287348809) (lf 3457321)) (node (lf 18143619768341) (lf 12685107379) (lf 194620404039779) (lf 3391835)) (node (lf 18144022437905) (lf 117111747322053) (lf 16040911023) (lf 86871619387416))) (node (node (node (lf 22541666164741) (lf 138553901154406) (lf 22541666164741) (lf 22541666164741)) (lf 3288703013) (lf 53331750395977) (lf 3227907)) (node (lf 46732801122309) (lf 11363716799950764785700) (lf 8255135771) (lf 3522869)) (node (lf 828746454143238280) (lf 103916399665309) (lf 1062975421309026468) (lf 3309923)) (node (lf 123705863905425) (lf 12027664488512367419398) (lf 2056403) (lf 123155772080156))) (node (node (lf 110512261111941) (lf 8707709976289488437388) (lf 14295916691) (lf 3244301)) (node (lf 117110136348821) (lf 11437512784544503578662) (lf 53332690001999) (lf 3260741)) (node (lf 51129505521685) (lf 4228243487) (lf 57731273498697) (lf 3244399)) (node (lf 125906229469349) (lf 99135754527527676485861384) (lf 8121147495) (lf 109962437656616)))) (node (node (node (node (lf 4630585349) (lf 126456051843126) (lf 4630585349) (lf 4630585349)) (lf 127005338443943) (lf 7315529805) (lf 16980598971)) (node (lf 82209907429036952849072140) (lf 3288719377) (lf 103366625961301253300994070) (lf 3178789)) (node (lf 87421443301511) (lf 136901614280857) (lf 1843297) (lf 3375445)) (node (lf 88521357615255) (lf 1441185969645944864) (lf 1941613) (lf 3342715))) (node (node (node (lf 4765048839) (lf 126458199326806) (lf 4765048839) (lf 4765048839)) (lf 8560118005452542083208) (lf 5302181903) (lf 16779165918)) (node (lf 29138736029715) (lf 3691405331) (lf 48934106505241) (lf 3195179)) (node (lf 10330573011789929414664) (lf 1548349) (lf 55531981545509) (lf 3277149)) (node (lf 18143888220177) (lf 125907571875973) (lf 958563) (lf 109961363914776))) (node (node (lf 40134926016521) (lf 3020201997) (lf 123709085556937) (lf 3318163)) (node (lf 117108257235091) (lf 103916265447573) (lf 68725718605909) (lf 3506487)) (node (lf 50029859676187) (lf 139100905971885) (lf 108203214782563847118798886) (lf 3457381)) (node (lf 55528357437477) (lf 113812943986823) (lf 1728691) (lf 138548935098396))) (node (node (lf 24740957921293) (lf 7449485359) (lf 1744981) (lf 3490067)) (node (lf 17044108140563) (lf 93696104730988573316399126) (lf 12913153249393756454942) (lf 3211591)) (node (lf 85837127663781805736230924) (lf 105015911309471) (lf 57731273269289) (lf 3482023)) (node (lf 1026915284316102788) (lf 936859236700815496) (lf 7986798647) (lf 126455112319016)))) (node (node (node (node (lf 4630814725) (lf 116561655005256) (lf 4630814725) (lf 4630814725)) (lf 127005875364007) (lf 7315628109) (lf 2072701)) (node (lf 1543675923) (lf 3288670225) (lf 122060220809414) (lf 3326245)) (node (lf 100615985488019) (lf 1531963) (lf 106389051217826615441096736) (lf 3539285)) (node (lf 122606218076311) (lf 55531042054213) (lf 139104127590605) (lf 3383707))) (node (node (node (lf 11208351879) (lf 126458870415456) (lf 11208351879) (lf 11208351879)) (lf 483373) (lf 14966989007) (lf 137454927200446)) (node (lf 29139004497941) (lf 12550856883) (lf 66526426865689) (lf 3326251)) (node (lf 88520954929289) (lf 68723570860061) (lf 107598678058756990325784612) (lf 3211615)) (node (lf 6509830169) (lf 1026932878649892996) (lf 974899) (lf 1245208))) (node (node (lf 79791760605864921497911300) (lf 12685025453) (lf 1728595) (lf 3482023)) (node (lf 86321931657349) (lf 828761849185206420) (lf 53332555767837) (lf 3211583)) (node (lf 102815008792731) (lf 1135011022429913244) (lf 131407277777063) (lf 3408231)) (node (lf 55528894341157) (lf 127008023044231) (lf 8121131093) (lf 109961766567966))) (node (node (lf 112710479126669) (lf 7449600047) (lf 102762974726248130400632852) (lf 3293463)) (node (lf 47830836387863) (lf 855785096552530070) (lf 123710025162959) (lf 3375433)) (node (lf 103914654638229) (lf 12819292335) (lf 66527500509225) (lf 3252619)) (node (lf 56628003282983) (lf 1044949476249731208) (lf 2040040) (lf 100067638165556))))) (node (node (node (node (node (lf 155655) (lf 125356405981236) (lf 155655) (lf 155655)) (lf 56628540137479) (lf 1695949) (lf 2056315)) (node (lf 96217938927759) (lf 11745419407) (lf 117112082825364) (lf 3522841)) (node (lf 47832446984211) (lf 101717107974297) (lf 15101321375) (lf 3195211)) (node (lf 1302559) (lf 516157) (lf 136904835915945) (lf 3506553))) (node (node (node (lf 13221666949) (lf 138551887888456) (lf 13221666949) (lf 13221666949)) (lf 22542605918217) (lf 15906480269) (lf 68726792364093)) (node (lf 12013707411) (lf 97318457376912) (lf 48934106603593) (lf 3326247)) (node (lf 118209782145159) (lf 8254873627) (lf 123709957996704) (lf 3490135)) (node (lf 8191210140627843072142) (lf 11953868503918762827780) (lf 201218077802574) (lf 125353990062096))) (node (node (node (lf 22541666164743) (lf 1867876) (lf 22541666164743) (lf 22541666164743)) (lf 1532079) (lf 16040714383) (lf 3162371)) (node (lf 29139004465157) (lf 29140480991253) (lf 6241869851) (lf 3391797)) (node (lf 6789122479188201341064) (lf 8389107741) (lf 1062977070778040516) (lf 3375457)) (node (lf 123705863954577) (lf 47833655336967) (lf 679987) (lf 98966515908636))) (node (node (lf 110510650499205) (lf 12684992653) (lf 6107586579) (lf 3211529)) (node (lf 117110136316053) (lf 30239992635415) (lf 105181121517887267174711324) (lf 3547567)) (node (lf 33537051025429) (lf 4228341791) (lf 1044962122311188646) (lf 3309933)) (node (lf 99517413531813) (lf 99135754527527676485877828) (lf 7852564565) (lf 138549069316126)))) (node (node (node (node (lf 9798992004) (lf 117659958689846) (lf 9798992004) (lf 9798992004)) (lf 10847144912193109417990) (lf 1679437) (lf 1702428837122097210)) (node (lf 927837191354310790) (lf 16040452239) (lf 48934106488855) (lf 3522845)) (node (lf 84022336846697872777953286) (lf 136901614297241) (lf 14967038111) (lf 3342667)) (node (lf 34636696838159) (lf 499761) (lf 136904835670185) (lf 3219847))) (node (node (node (lf 4764803079) (lf 136353669906516) (lf 4764803079) (lf 4764803079)) (lf 10920940892388331929608) (lf 6376005711) (lf 16980590780)) (node (lf 12013756563) (lf 3959857203) (lf 66526963769431) (lf 3506473)) (node (lf 13745439023113) (lf 12685107355) (lf 15504023779) (lf 3178845)) (node (lf 2214846489) (lf 125907840344261) (lf 16040714415) (lf 92369177608216))) (node (node (node (lf 40133852209157) (lf 2031736) (lf 40133852209157) (lf 40133852209157)) (lf 4094042157) (lf 12396644407632502292496) (lf 3252619)) (node (lf 83417800140907063963435012) (lf 11363716799950764785684) (lf 104576584825608357357961242) (lf 3359031)) (node (lf 828750302635278472) (lf 139100906021045) (lf 57731273252903) (lf 3342691)) (node (lf 725166411895472272) (lf 12027736546106405347334) (lf 2056371) (lf 125354795368476))) (node (node (lf 92919001391241) (lf 1433647) (lf 14698602707) (lf 3244303)) (node (lf 117110136283269) (lf 11437512784544503578646) (lf 53332690001951) (lf 3293509)) (node (lf 51129237020685) (lf 34638576148511) (lf 57731273498665) (lf 3260783)) (node (lf 125906229502117) (lf 128107132035269) (lf 8121147479) (lf 117659019165736)))) (node (node (node (node (lf 4630618117) (lf 1490998) (lf 4630618117) (lf 4630618117)) (lf 100616656707719) (lf 6241755205) (lf 2056411)) (node (lf 7674566190327676371080) (lf 3288703017) (lf 103367511432038939215151126) (lf 3195173)) (node (lf 100615985504407) (lf 136901614182553) (lf 6510338141) (lf 3391829)) (node (lf 105014166282391) (lf 1613893) (lf 68726792429645) (lf 3391869))) (node (node (node (lf 10134560903) (lf 1753174) (lf 10134560903) (lf 10134560903)) (lf 8560118009301034123400) (lf 7449862223) (lf 16779165886)) (node (lf 46730922074131) (lf 11289668611578937106450) (lf 66526426882073) (lf 3244331)) (node (lf 10330573015638421454856) (lf 4094124085) (lf 57731139018789) (lf 3293533)) (node (lf 2214830105) (lf 125908377247941) (lf 958547) (lf 123155503644696))) (node (node (lf 40134926082057) (lf 7315365933) (lf 123709085556881) (lf 3326211)) (node (lf 99516339626131) (lf 101716973625493) (lf 51133398294557) (lf 3522871)) (node (lf 10404369013426501156891) (lf 139100905971869) (lf 108203214755541699262988326) (lf 3506533)) (node (lf 29139809902597) (lf 127008023060679) (lf 137454121795762) (lf 92369580261406))) (node (node (lf 9887797121270329483268) (lf 3154436111) (lf 51132995510293) (lf 3178773)) (node (lf 30238247673875) (lf 105015777091735) (lf 123710025195735) (lf 3227975)) (node (lf 88521223397525) (lf 12819325111) (lf 66527500738633) (lf 3359091)) (node (lf 1026919682631049348) (lf 8560226109437932765320) (lf 7986667575) (lf 1376296)))) (node (node (node (node (lf 10000343173) (lf 123158724870216) (lf 10000343173) (lf 10000343173)) (lf 127005875298439) (lf 14027432133) (lf 8389615725)) (node (lf 3422740499) (lf 97318524493969) (lf 122060220809366) (lf 3162407)) (node (lf 118209782145171) (lf 4228358203) (lf 123710025113761) (lf 3359063)) (node (lf 122608365592731) (lf 46734143692805) (lf 139104127590573) (lf 83572547584016))) (node (node (node (lf 13355901063) (lf 1835104) (lf 13355901063) (lf 13355901063)) (lf 483375) (lf 16040730831) (lf 8389599329)) (node (lf 46731190542357) (lf 12282388627) (lf 53332287234073) (lf 3391789)) (node (lf 101715631349911) (lf 4094074925) (lf 107598678076773038304034852) (lf 3244383)) (node (lf 88521357631641) (lf 1026937276964839556) (lf 1007715) (lf 136349643374616))) (node (node (lf 110510650499207) (lf 15906250925) (lf 5839167571) (lf 3514795)) (node (lf 99516339658901) (lf 846776247694688404) (lf 68725718556749) (lf 3350935)) (node (lf 120407194837147) (lf 1135011022429847708) (lf 128108608413863) (lf 3457383)) (node (lf 55528894275589) (lf 1035941177416278150) (lf 8121131061) (lf 123155906297886))) (node (node (lf 25840603766799) (lf 91277957943850287122137102) (lf 102762974708232082422267924) (lf 3375385)) (node (lf 30238247673863) (lf 828762948696850582) (lf 15101321431) (lf 3408201)) (node (lf 720662262378037388) (lf 12819292319) (lf 136904835916005) (lf 3375481)) (node (lf 30239321546759) (lf 647245) (lf 16712007864) (lf 109963242962996))))) (node (node (node (node (node (lf 141838207991812) (lf 1474612) (lf 141838207991812) (lf 141838207991812)) (lf 10846928735012546469894) (lf 1794253) (lf 8389615707)) (node (lf 113810124972175) (lf 16040452263) (lf 117112082825364) (lf 3244315)) (node (lf 47830836371463) (lf 136901614297269) (lf 14967070935) (lf 3244363)) (node (lf 18144022454295) (lf 4228259873) (lf 136904835899593) (lf 3539321))) (node (node (node (lf 13221798021) (lf 117661971955796) (lf 13221798021) (lf 13221798021)) (lf 26940786647049) (lf 1062963875027648652) (lf 114852565098911132447113276)) (node (lf 14161191059) (lf 97318323159184) (lf 66526426882133) (lf 3375401)) (node (lf 6715326495144419672198) (lf 94905178124558541550665754) (lf 15101198496) (lf 3539287)) (node (lf 1318945) (lf 11953940561512800755716) (lf 201218077605934) (lf 1179664))) (node (node (node (lf 40133852209159) (lf 138553766936676) (lf 40133852209159) (lf 40133852209159)) (lf 12483674284) (lf 1712209) (lf 3187075)) (node (lf 46731190509573) (lf 33538661720085) (lf 6376087635) (lf 3473717)) (node (lf 720660063086346376) (lf 33538661785629) (lf 1062977070778040484) (lf 3514795)) (node (lf 123705863938201) (lf 56630687948871) (lf 111830139851395718072385586) (lf 100066027552796))) (node (node (lf 92919001325701) (lf 15906349229) (lf 14430150867) (lf 3227913)) (node (lf 99516339626117) (lf 34638307581975) (lf 1826911) (lf 3178821)) (node (lf 51129237069845) (lf 4228309039) (lf 1908841) (lf 3342701)) (node (lf 125905692598437) (lf 99135754527523827993837576) (lf 7852564533) (lf 98967321215016)))) (node (node (node (node (lf 1089541) (lf 123157516910646) (lf 1089541) (lf 1089541)) (lf 100617059377319) (lf 5436448837) (lf 2072827)) (node (lf 1187857) (lf 3288719401) (lf 52232641372183) (lf 3440927)) (node (lf 87421443301523) (lf 101716973658265) (lf 14966972575) (lf 3178833)) (node (lf 86441664369572614550798358) (lf 499745) (lf 1117020816129425576) (lf 3277179))) (node (node (node (lf 2617434119) (lf 123159664394326) (lf 2617434119) (lf 2617434119)) (lf 10920940892388331913224) (lf 6375989319) (lf 16980476092)) (node (lf 1220629) (lf 3557187603) (lf 53332287348761) (lf 3522857)) (node (lf 10330320810210796666888) (lf 12550824091) (lf 15436906723) (lf 3195229)) (node (lf 2214846481) (lf 125908377215173) (lf 131407076245678) (lf 98966247473176))) (node (node (node (lf 22541666230281) (lf 2064508) (lf 22541666230281) (lf 22541666230281)) (lf 7315267629) (lf 123709085573321) (lf 3260675)) (node (lf 86321931657363) (lf 11363716796102272647188) (lf 1126021967331868826) (lf 3408183)) (node (lf 828750302635262088) (lf 139100906021021) (lf 56631493189671) (lf 3375461)) (node (lf 1351717) (lf 118211393167559) (lf 1859795) (lf 126454307012636))) (node (node (lf 110511187435657) (lf 3288719399) (lf 14430134419) (lf 3326223)) (node (lf 6641530511650192507012) (lf 11437512780695877238806) (lf 52232909938719) (lf 3342661)) (node (lf 51131384569877) (lf 34638307647519) (lf 66527500755017) (lf 3285391)) (node (lf 125906229436549) (lf 128106595131529) (lf 8121147447) (lf 123156577386536)))) (node (node (node (node (lf 2483200005) (lf 136351656640566) (lf 2483200005) (lf 2483200005)) (lf 127005875314855) (lf 7315497029) (lf 2056379)) (node (lf 7674638247921714299016) (lf 26941055115281) (lf 103367511405016791359471638) (lf 3227941)) (node (lf 100615582834823) (lf 833265998702641304) (lf 53332690051105) (lf 3473749)) (node (lf 122606352326807) (lf 46734412161093) (lf 68726792429613) (lf 3416479))) (node (node (node (lf 11208302727) (lf 136353804124246) (lf 11208302727) (lf 11208302727)) (lf 8560118009301034107016) (lf 6375989263) (lf 16779034814)) (node (lf 46731190509587) (lf 12282405043) (lf 53332287332377) (lf 3260715)) (node (lf 10330573015638421438472) (lf 4094124061) (lf 107598678076773038304280644) (lf 3342685)) (node (lf 2214830097) (lf 117111747289221) (lf 958515) (lf 125354526933016))) (node (node (lf 79790579942186610048679940) (lf 90673421238059478307602444) (lf 123709085524113) (lf 3350935)) (node (lf 117108525670547) (lf 846777897163571364) (lf 53332555767885) (lf 3359035)) (node (lf 10404369013426501148690) (lf 139100905906333) (lf 108203214782563847118569510) (lf 3539301)) (node (lf 55528894308389) (lf 118210990497927) (lf 8389599349) (lf 98966650126366))) (node (node (lf 9887797121271134789636) (lf 7449468967) (lf 102762974726248130400632900) (lf 3227927)) (node (lf 47830433718291) (lf 105015642742935) (lf 15101321435) (lf 3260743)) (node (lf 103914654638235) (lf 12819325087) (lf 66527500738601) (lf 3391859)) (node (lf 1368103) (lf 1044945627757707400) (lf 2039929) (lf 136350717116456)))) (node (node (node (node (lf 13221568645) (lf 125357748158536) (lf 13221568645) (lf 13221568645)) (lf 1035923583082487942) (lf 15906513101) (lf 68727732019293)) (node (lf 82814444134824463330082835) (lf 97318390276241) (lf 118211594469526) (lf 3211559)) (node (lf 100615985488007) (lf 8254890043) (lf 15101313232) (lf 3408215)) (node (lf 7010483411371519295630) (lf 55530236715013) (lf 130307430383788) (lf 86871082516496))) (node (node (node (lf 13356032135) (lf 136354475212896) (lf 13356032135) (lf 13356032135)) (lf 163831125229612) (lf 16040714439) (lf 1024121)) (node (lf 29138736029701) (lf 837769598330101906) (lf 1794139) (lf 3522863)) (node (lf 88520954912905) (lf 4094074909) (lf 130307766132963) (lf 3277151)) (node (lf 123705863954589) (lf 1630279) (lf 1007667) (lf 138548666662936))) (node (node (lf 92919001325703) (lf 12684992677) (lf 6107603027) (lf 3547567)) (node (lf 117108525703317) (lf 846777897163456660) (lf 51132995575837) (lf 3375425)) (node (lf 837756402579759250) (lf 1135011022027194524) (lf 131407143297191) (lf 3506535)) (node (lf 10773132750418941878276) (lf 1646665) (lf 8389566565) (lf 125354929586206))) (node (node (lf 9961593105863934074886) (lf 11879702695) (lf 102762974726248130400518164) (lf 3408153)) (node (lf 47830433718279) (lf 855785096552431766) (lf 123710025162911) (lf 3457353)) (node (lf 846764701413228692) (lf 12819226783) (lf 128108608659657) (lf 3408249)) (node (lf 56628540153895) (lf 745549) (lf 2039992) (lf 116560312827956))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x214e1e184ab0921 0x21561e384eb0921 0xb7a42bc2b705f5 0x125242cc0e703d2) (w 0x1e5c3a8485b88ba 0x12642dc849290bb 0x19f4330871d0927 0x30c1664499826a)) (q (w 0x126a42fc2ab0bd2 0x1e6c38e48618a16 0xbba37dc6fb10c7 0x1d7436985550b86) (w 0x1c8c392865b0cba 0xf0c2b981ff0926 0x1e6c366465b8bea 0xbb4433c67d10cb))) (q (q (w 0x21a606182ab0262 0x22a3cac7970f29 0x12a4098486b851a 0x172c319486d8202) (w 0x5d4051815e90df 0x21c6431867c82eb 0x21ce2dd85c50929 0x21d631485cb0905)) (q (w 0x21de08482ab05d9 0x125a43cc60f0c51 0x11742fa84a50212 0x13ec1e784a090f7) (w 0x3b41d8848490fb 0xcfc05d82cc90ff 0x532440c5c50b6a 0x14a42a848838386)))) (q (q (q (w 0x221e0728482910b 0x1c4a444c58d0c05 0x18b2445c71d0f36 0x1dd42e3488d8c1e) (w 0xd4c31647758cc2 0x160c2fd488f8c1e 0x1d743b987229123 0x225643286c29127)) (q (w 0xbea44bc37d05fd 0x1e5c38a489986fa 0x1edc2c387bc9137 0x162c2a247bd8f66) (w 0x132c1928156913b 0x132e1ea849e864b 0x18aa44fc3ab0901 0xf5c25048a18c1e))) (q (q (w 0x229643286de9147 0xbaa0cfc1bd033d 0x122213cc27904ea 0x6f40d043ab8756) (w 0x22a636682ea914f 0xb22455c2ab059d 0x19ea164c2d10b6e 0x197434542d18ca6)) (q (w 0x201c072882a8ca7 0x1ae43a0870a8cf7 0xb7a345c23f0806 0x16d423f48ad83ca) (w 0xccc316447988f2 0x8fc32b86ba88ff 0x1b143cb877e8d77 0x22c62338482915f))))) (q (q (q (q (w 0x14ea459c21505fd 0xd5431648b58b86 0x19de3bd8676916f 0x22e63f383090ff5) (w 0x22e418783050fd1 0x22ee12c82469173 0x1b2245ec7970d89 0x230638c88bf8e8e)) (q (w 0x1c5a461c47d059e 0x11f4462c7530ee6 0x183c45b48c78a76 0x232e1ba82469193) (w 0x1f72466c7470e31 0x18ba467c1c7037a 0x226c3bf48d18b26 0x70c29048d388fa))) (q (q (w 0x235e3cd875891ab 0x11f246cc611099d 0x1ae411f48db8b8a 0x70c28285248d73) (w 0x1be037814691bb 0x1aa22aec55d0bf5 0x152246fc6c50f2e 0x171416648e1875e)) (q (w 0x2396307863291c7 0x192a3cec0530f39 0x1c35a88e78ef6 0x152413185a091d3) (w 0xd4c12348eb8a8a 0x239c38348ed869a 0x1c1a473c403000e 0xadc16d48ef8ef6)))) (q (q (q (w 0x23ce2cd854491e3 0x91a47ac2ab05d5 0x195247bc34f06ae 0x170429b46558cae) (w 0x196438a875108ee 0x196615d85d48caf 0x1b4c3a8c7470e49 0x23ee0eb822891f3)) (q (w 0x11ea47ec2bb048d 0x23fe2f484db0192 0x1974364834110bd 0x17d4248465d8e32) (w 0x17d443b471988ba 0x240630b824690ef 0x1c02481c8f905dd 0xfa435687018e8e))) (q (q (w 0x197c34246ad845a 0x24161cd84768d0b 0x1a483c0bd0f89 0x22a2325c64d0c96) (w 0x15e41f3464d8cc2 0xe6c40248a980aa 0xe6c40549098ffa 0xadc16b490b9022)) (q (w 0x1abe32f86ae921b 0x91a36ac65f0da9 0x197c365490f8426 0x1b2e474823e8cbf) (w 0x211235ac6b5047d 0x1c1c20148e98af2 0xd441a582468e0f 0x24460ae84ce8697)))))) (q (q (q (q (q (w 0x19fa489c6150a12 0x4dc362c6c50f2e 0x245e05e87c8922b 0xb6248cc02305b1) (w 0x30c167425f84be 0x1dcc37f491b8bd2 0x241a48ec6810dff 0x2b415f49078186)) (q (w 0x247e183890c815b 0x19fa2a3c59d0a8d 0x191400349219136 0x218c36146458c8e) (w 0x1aae3b986aa8c8f 0x21c424b49238d02 0x11742fa810110da 0x249e4818496924b))) (q (q (w 0x4c248dc65f1235 0x4d2494c47b1242 0xda4178492b81fa 0x183c31a492d8bea) (w 0xbc42dd82e8925f 0x1f62178c36105d3 0x2ec3e8493181f6 0x24d61dc85489267)) (q (w 0x8aa49bc641109d 0xbba49cc1d70af2 0x3e4330c6610d9a 0x1a0c45f82cc9277) (w 0x247409a48bf8b62 0x24e602a8938923b 0x24f623582bd0ba9 0x1a9a49fc313100d)))) (q (q (q (w 0x1b3636689418f36 0x1272493c5f5124d 0xa14045494388ce 0x2516038814e8117) (w 0x17d417988f9092d 0xd6c121835e85e7 0x1ffc25488008487 0x2254166435b8f5e)) (q (w 0x1ffe1ca848886bf 0x1212400c6af0451 0x1e6c3a7489588ce 0x25262e18538928f) (w 0x12a4492494b859e 0x125c2e08550924b 0x253e05e87c6929b 0x1a2a4a8c4e108f5))) (q (q (w 0x15920a9c15102a6 0x16ac12349538a5a 0xadc48c891e92ab 0x11b427a849a9233) (w 0x216c445847a92af 0x15402787a292b3 0x256e28286368f47 0x125a4aec5e508f9)) (q (w 0x1d6a4afc5571126 0x17042aa49618f2e 0x1bee37d83e692c7 0x170c3a3875f0aa9) (w 0x17c424b82f30e4a 0x1c96229852685e7 0x14da4b2c7470ea9 0x164c31548c5918a))))) (q (q (q (q (w 0x1d763b9875c92cf 0x1d6238ac9610e29 0x1dcc3a947599282 0x1dce4b184968ea7) (w 0x14ea4a0c8630ef9 0xf0c4114961872a 0x251c38e4963906a 0xf0c1cd84970a76)) (q (w 0xa0445d49478a52 0x25a62e882d69177 0x149a4b5c5d105b5 0x1954003496d883e) (w 0x25be27a84a08cab 0x21124b8c4fd0941 0xf0c17949738aee 0x205408487e292eb))) (q (q (w 0x25e604281a492ef 0xb6a465c37b1195 0x59c0c7497b83de 0x1c4c347847d08ee) (w 0x1c74390879b0f02 0x1174252839b092a 0xa1c17c418f8bca 0x183c1bd86350d1f)) (q (w 0xd4c1a682470e3b 0x1e0629485528e43 0x127212fc25f05b5 0xa6c3d3497d89fa) (w 0x1b8e37286e292ff 0x15524c0c8cb10ad 0x26161e189838a52 0x26120c7c1a9031d)))) (q (q (q (w 0xadc39049858be2 0x25964b286828e43 0x175c253845d12a1 0x26262738520930f) (w 0x262e2f480c912a1 0x1a424acc45d12b1 0x150431446918dca 0x100c47786e8931b)) (q (w 0x18fc42748ef874e 0x15ee2bd8822931f 0x264615b81151131 0x264e3f281091031) (w 0x265631485c90a95 0x240412383770c6d 0x1f840848812932f 0x20941cd88469333))) (q (q (w 0x21ae222886a9337 0x2b2045c03b0115 0xc144c840ad865e 0x22ae2ee88aa865f) (w 0x261248cc3071231 0x17c442949858ad6 0x21562f8885490a7 0x2542496c1091259)) (q (w 0x17c44af49518bc2 0x251e2f8894692bf 0x1a328c651000d 0x193c00346498c92) (w 0x27e339809e800f 0x8fa327c6b1047d 0x1adc11f46738d66 0x95e35e8256847f))))))) (q (q (q (q (q (q (w 0xad213ec6bf04f9 0x1b5c19342b58d82 0x1ac63818402864f 0x100a359c7050805) (w 0x1c2c20146b78e12 0x100e38684028d7b 0x133235fc7290999 0x1d3429544cd8e56)) (q (w 0x1b5e3a5852a8d83 0x171a295c7490a55 0x1de42e347038eee 0x1c163c7860c8b8f) (w 0x1832384c7930c19 0x1e24306470b8f22 0xc9e3cd83268c1b 0x95a35fc79b0d7d))) (q (q (w 0x1e5c26642578f2e 0x1c0e3cb8702899b 0x27a341c7470d05 0x1b94346409f8e8e) (w 0x19c637286708d1b 0x1b6213ec6e504f9 0x1e2c34e46d98f16 0x1b963c586f08d3b)) (q (w 0x193a378c78b0e71 0x1e2c358464f8f16 0x14ae3c5852a8d63 0x1a52306c78b0c19) (w 0x1e3439746958f1a 0x19263c686488e1b 0x1aca339c78d0ce5 0x1dec33346b38f1a)))) (q (q (q (w 0x1a5e3bd86968ccf 0x1ba2350c77b0d41 0x1dec37a46e98ef6 0x1ca63b7876c8deb) (w 0x1bda375c76f0dd5 0x1dbc00346f78ede 0x8fe3b7823e800f 0x1bb235bc76f0d6d)) (q (w 0x1d0439a46ed8e82 0x19463a086508e57 0x19ba35ec7410d79 0x1b7434d466f8dba) (w 0x1a2636e86888d37 0x19a2352c6dd0d49 0x15ac4a346698dba 0x1cbe0eb894a8dbb))) (q (q (w 0xda443b88a50725 0x1ce60eb853c8e6b 0x1d060eb88b50595 0x1d1e19f83410fa5) (w 0x75415782ad0d95 0x1d023a4c2c9059a 0x1d062f388bd10ba 0x1d2e08b81110019)) (q (w 0x1d361b4810905d9 0xbb23b6c2170ac9 0x1404205476f8daa 0x99c316477789ee) (w 0x172c3bdc59f0ef3 0x21d424184890846 0xa0614082a28f13 0x185c12f835d05b1))))) (q (q (q (q (w 0x22bc166435d8b9a 0x1e2e46582fa8c2f 0x1e3606488d30bf1 0x14ec12784170d15) (w 0xa2c1c0478f8a72 0x1e4630788e50c6e 0x124c23183c50c95 0x13bc35e4493892a)) (q (w 0xaac3a6479389e2 0x1e6e4038797902a 0x229615b81e905b5 0x22be2f684a710b5) (w 0x18a245ac5691091 0x11ac006477b8ef6 0x1f6c1b4880a91a7 0x17642ee8804928f))) (q (q (w 0x1204211877a9297 0x267643c860f1323 0x21da39ac33f0e69 0xd7e1b482ab06be) (w 0x267e36387530a71 0x239a4d0c6e70749 0x11e24d1c46108be 0x2f44d2c1371242)) (q (w 0x236c16644db89b6 0x1b2a46dc8bd1136 0x18da4d3c1fb0402 0x3d432549a98c1e) (w 0x26b60ff87809357 0x11ea4d7c4d10805 0x3f432a49b1817a 0x4dc09a80c1016a)))) (q (q (q (w 0x3d405a81309367 0x12c0228654936b 0xbb24d9c9b51366 0x3d607a89b58566) (w 0x26a24dbc20d0451 0x234429b49b98a1a 0x2d407981309377 0x26f62e282ec81e7)) (q (w 0xfd24dfc6130c59 0x7fc2aa43f58ab6 0x3b4241455b8a52 0x1541cd83ea9383) (w 0x27160fe82ee9387 0x6024d5c0fd1355 0x484451416182c2 0x1ac43b185988243))) (q (q (w 0x1c3e358870e8303 0x1bba451c24f0b31 0x271e00c83a50caa 0x15524e4c37d1351) (w 0x9bc3c049cb8062 0x30409b427384e6 0x1d4c3c149cd8096 0x17ac29485f90a72)) (q (w 0xbc4e547838bb2 0x273e34287869397 0x14da4e8c36105d5 0x106c29e49d38a52) (w 0x2c427249d5882a 0x1adc3258733016a 0x173431640b18e0e 0x106c29b44e585ba)))))) (q (q (q (q (q (w 0x17ae2f5898293af 0xfa24c1c5930c51 0x11449549d980aa 0x276e00b822a9257) (w 0x8b24eec6830261 0x8ba4efc6810d56 0x5c24f0c1371246 0x104c32b49e380ea)) (q (w 0x3e41774413881e 0x27960fb83008caf 0xa3e14782950d71 0x127a046c08d012d) (w 0x11da4f3c3d7024a 0x190c42649e988be 0x27b6342813493d7 0x27be1f580f91239))) (q (q (w 0x8b24f8c5f31359 0x10c42aa47598eb2 0x17cc294856d135a 0xdbc36549ad83fe) (w 0x195c17482b10566 0x93c29c49f381f2 0x27cc2db81d30452 0x1b54357885d0cae)) (q (w 0x17fa32bc7610eb6 0x259409b49f3860e 0x243448c81f292cb 0xf409341f3860e) (w 0x1d8248cc49d0936 0x219c17449f58daa 0x226c23e49f7826a 0x193632686a693f3)))) (q (q (q (w 0x27ee1b480f913ed 0x17cc0ff87590aa9 0x208a3acc56d0a52 0x248c09a49fd80aa) (w 0x27cc40a4923845a 0x213a500c9eb13ff 0x136c3e886411192 0xb4c31644db8736)) (q (w 0x17fc427860f0906 0x27ac41584670c82 0x208c4fe884509b6 0x136c25e882289b7) (w 0xacc49d867c89b7 0x1bcc37c86491366 0x195c4d685550796 0x17cc294804b008a))) (q (q (w 0x6ec26d43cb83fe 0x195e42e853689b7 0x3249dc3cf0815 0x119c43f49b381b2) (w 0xfe400f83f090ff 0x281606c84849407 0x24dc307889f0ef5 0xa2c2d74a0788ce)) (q (w 0x282e4d488e51413 0x3e41b483cb13ed 0x10143bd43cb83fe 0xf2c3f1850d1416) (w 0x21144158849096e 0x160c307856707be 0x281c4f584db0bf6 0xf2e26d89371402))))) (q (q (q (q (w 0x128226dc33312cd 0xfca2c1c3d7024a 0x6ec1e54967877a 0xc1c39081f28797) (w 0xf2e1e5883483e7 0x7cc3158263123d 0x7ce183860f0e42 0x14da315c0bd12a1)) (q (w 0xe662ef83990b2a 0x11da48fc4230775 0xbaa3aac755119a 0x27de2f983670406) (w 0x19444d5820505dd 0x169a4d5c6b90d6a 0x83c17c47698ed2 0x281e283849a9403))) (q (q (w 0x283607c836905d1 0x158a4d5c5f31355 0xf722aec5610aba 0x28462ac8a0f887e) (w 0x432055c0ab08e1 0x1492509c0070cf2 0x285e2818a15889e 0x175250cc63f0ff1)) (q (w 0xdc0a5447188e2 0x157c10f403785fa 0x3201fc03f050e 0x424457406180c2) (w 0x52401a814e8abf 0x191437383a69437 0x1734435863a943b 0x24162f2890490d7)))) (q (q (q (w 0x127a347c28b0d1d 0x3540064a1f88ce 0x28862f8885a81ab 0x288e2be852d0ab9) (w 0x289607b80ff0ca9 0x124e38384030926 0x1202513c8930aa9 0x1a3c4804a2988ce)) (q (w 0x240646586390c6e 0x2532515c3af0901 0x11f24a6c86311ae 0x39c06a48c5918a) (w 0x65c0cd817c81ab 0x1304263847a81cf 0x66e0808496832f 0x120a516c8650ef9))) (q (q (w 0x17ea517c481004a 0x71c2904a318b0e 0x28d60dd81309467 0xb3251bc4470a45) (w 0xa340d24a399182 0xec42444a3b8c72 0x7bc16e4a3d81d2 0x16a41e88560947f)) (q (w 0xc3c0f582de87a3 0x290606482cc8ac3 0x121a521c26303e1 0xebc24245438a86) (w 0x1dbe3b78726890b 0x2232522c3151111 0xdfc4ad4a478666 0x197c3ab4a498c1e)))))))) (q (q (q (q (q (q (q (w 0x293643881309497 0x1ba527c43f11c9 0x1b0c166406f8382 0x1b40a24a518eea) (w 0x159c2fd406d8382 0x294e2be85fa8383 0x149252ac70107cd 0xf424e4a57838a)) (q (w 0x108c2cf403d8936 0x296e18a85fe94b3 0x148252ec4670079 0x16242fe4a5f837e) (w 0x298e273851e94c3 0x15042fd4a65888e 0x21d63c488750912 0x1482533c05f1105))) (q (q (w 0x18da534c1c30a0a 0x285c504c6331412 0x29b6233889e94d7 0xf2537c0df0905) (w 0x25b43174a718b96 0x48627f812094e7 0x122253ac2ab0599 0x29e60728a77875e)) (q (w 0x17e253dc4fd0a3d 0x17e253ec5ef0aee 0x121253fc5db094e 0x14b42a44a8188d6) (w 0x2a160da81309507 0x1c9246cc4f511b1 0x28e423e4a87834e 0x13dc30a84ce9473)))) (q (q (q (w 0x10ec21e86389513 0x12042e586289517 0x2a3e20e841f151b 0x17fa548c44f0a3d) (w 0x141452b43138626 0x2a4e236803c94af 0x126a54ac5850c01 0x3944584a9787ba)) (q (w 0x2a6e236849c9533 0x173c2a48a430a89 0x2a7610b82329487 0xda540c0d31501) (w 0x260c29b4037822e 0x2a861628702953f 0xbf2551c30d0bfd 0x218c2484aa5842e))) (q (q (w 0x2aa6038814c954f 0xc02130c26103e1 0xc0c16c4aab86fa 0xc0c0f588f0955b) (w 0x20c42f8884291e3 0x2abe061886c9063 0x1b2a558c87305dd 0x27dc17783630136)) (q (w 0xae416b49f785d6 0x9dc10342d783d6 0x1db2103c5510aaa 0x16c4176476d8a5a) (w 0x32c32a45b18b6e 0x11b446c4ab38172 0x2ad62e5895a91b3 0x2ade22784530815))))) (q (q (q (q (w 0x24ba2b7c56f1091 0x17742fc4ab99196 0x2af643982ec9577 0x218c43281010bea) (w 0x2b061948246957f 0x2b0e316862904ce 0x23b447b8933100d 0x281e2368a069267)) (q (w 0xaac157801b1425 0x2b1623a82cd0592 0x7823b6c5810ed9 0x194434b810b138a) (w 0x16ba34bc6b90d6a 0x125a146c28d088a 0x1b5443182ef0066 0x111608587870efa))) (q (q (w 0x17e24e2c42b0799 0x1b724e7c131139e 0x96c11846dd88ba 0x2b1e0d489ce84b7) (w 0x229618180e11149 0x2392564c4e70929 0x26a2565c4e70b46 0x1d742a94acd89fa)) (q (w 0x28b41774acf8da2 0x2b4618885fe945b 0x512569c4670909 0x151256ac11700be) (w 0xc2c3004ad7883e 0x234619988d095b3 0x2b6e21282690b3d 0x51a3ffc0af0ffd)))) (q (q (q (w 0x10ec2934add80e2 0x2b7e1bc81a48877 0x17aa570c6610d85 0x17b453f45eb8ad2) (w 0x29f62ec8a7c94ff 0x1d3256ac30915a9 0x179c39c474d8bea 0x1cd60d487348e73)) (q (w 0x1e0a1aec60f06b9 0x17d40cd45698ad2 0x1b7625286dc8337 0x270a3c1c5e911b5) (w 0x179420948db8af2 0x25362f8894c8827 0x1cba222c5f50889 0x17d4558472f8bce))) (q (q (w 0x1e362ed878c9387 0xa961528241054d 0x1b72153c56d13e1 0x12e446d46dd8bca) (w 0x104e208841291b7 0x27c606a805d0f41 0x268c55989af08ed 0xf9c22584490092)) (q (w 0x100a225c0cb07ca 0x14ea268c4d109ae 0x135e29481d70bce 0x18bc27285cb0a85) (w 0x150e07583550c5a 0x172c1318a59090d 0xd5445b84e50c5e 0x1e743d944e581d6)))))) (q (q (q (q (q (w 0x2a8423e479d8f46 0x18bc56d81828f47 0x177430b8aba935f 0x26c4e586ca8c2f) (w 0xb3c1658271063a 0x197c47a82ef0452 0x17cc15586d50d5e 0x934165427183fe)) (q (w 0x1abc32f82710452 0x8a2138c1ff0556 0x15b4139827b0c9a 0x9ee15381ff0be6) (w 0x644e5809b0ca1 0x2194167853b05de 0x1aa435388bd10ba 0x17cc29482ab0bce))) (q (q (w 0xc760ff856d03ae 0x197c1388011059d 0x11842e342718556 0x228c32883a50c0e) (w 0x1e3c00983e3082e 0x9c43ab853b0a72 0xc741158229005a 0x1ae432786ed0ec6)) (q (w 0x15b42aa89ad0bce 0x9ec29485f303fe 0x171a13dc1d70556 0x171a18ec60b08ca) (w 0x1ba430483a51346 0x118620b87070302 0x171c322845f1341 0x9ec230860b063a)))) (q (q (q (w 0x14e41f18417049e 0x179c13887570a76 0x8ac0168229135a 0x17cc0ff856d0aaa) (w 0x1dac2d3424f8a52 0xc760ee82ce84e3 0x117e10080450455 0x270a230c7151309)) (q (w 0x149a232c86510c6 0x2acc26845c788ae 0x19362f4890508fa 0x12cc23180f7092d) (w 0x14ea353c5f10786 0x1b2e2f382cf1496 0x1ba6098887110b5 0x14a438ac3c30aa1))) (q (q (w 0x1dae08081328ec7 0x1efc40c832f0fc9 0x170c167478f9012 0xf1c47349a18b66) (w 0x288424880f71387 0x1acc39d84f29397 0x17c41e184969443 0x26ce07689b294b3)) (q (w 0x2a8608282b305dd 0x33632286750199 0x1df2125c24b03c5 0x12d40808a7d08ca) (w 0x25064a08a7e8ceb 0x15d441148af915e 0x17bc4064575908a 0x16ac31d480d8bda))))) (q (q (q (q (w 0x205c2fa88369563 0x10ec290480d901a 0x41408580cc8877 0x140429148178202) (w 0x21743974adb889e 0x2aec3c3877f0cbe 0x2ab225dc4bb0186 0x9945604aad856e)) (q (w 0x229c0be817f0512 0xe425042658346 0xf544ab4289806a 0x2402e896687ab) (w 0x255e37c83cc914f 0x259e3bd859d0c51 0x2b0607d81ad0269 0x2b8e3df83091031))) (q (q (w 0x14b410b85810ac5 0x14e420b859895cb 0x75c2f3852909ae 0x198e322866295cf) (w 0x2ba60f086510d31 0x2bae2fa81010dd1 0xf041f24aed817a 0x170c2a943e58892)) (q (w 0x2bbe36a88d705de 0x2bc6237811d0939 0x17e2579c1d7059d 0x173431445ef8bde) (w 0x9a4133818295eb 0x2be6254885a95ef 0xf0c1e28ab30d81 0x6b407d86e895f7)))) (q (q (q (w 0x904122835895fb 0x2436181890c95ff 0x1c1a580c09b0199 0x23f2581c4eb09d2) (w 0x23f617f82fb041e 0x2902582c8cb0c75 0x239a520c5e9067e 0x31c05b8b07872e)) (q (w 0x175c258898708ee 0x175e1e283c108ba 0xec61d880e30911 0xaac2fa810105d9) (w 0x1c1c37a83cc9613 0x29f440087868deb 0x2c2e08482f29003 0x23d2366c6cd0459))) (q (q (w 0x30c0994b0d83fe 0x2c463428132961f 0x2c4e52e8467152d 0x19d258ac5c30e29) (w 0x7fc116467583fe 0x224e4498852962f 0x66a4abc65512ad 0x3258cc2ef0b8a)) (q (w 0x66a012c0250146 0x1e1c36a8101137a 0x28ba051c77d10c6 0x123c17449bd88ce) (w 0xabc4d34b1b8bd6 0x198c02c4b1d855a 0xf2408587728cc7 0x2c7e1be895a8ee7))))))) (q (q (q (q (q (q (w 0x1b540ff8b1b0ce9 0x19d63be88d70f0e 0x1a8a58dc9a70451 0x1202103c2070ca2) (w 0x30c3c14b218776 0x179c1654b238972 0xe6c3c14b2583ae 0x134c4f44b278186)) (q (w 0x269c2aa4b298736 0x74c14a822e9657 0x1c3e387844c965b 0x2cbe0ec83a30a75) (w 0x2cc610083c90bd5 0x2c62599c30310ad 0xae080802d0056 0x55258cc0330ca9))) (q (q (w 0x16f42a941558642 0x81610287728643 0xb2c11482a913c9 0x4ca3b9c65f0d5e) (w 0x8b24f2c04501fe 0x2cd61e6802d0066 0x22bc24880311601 0x218c253845d0bda)) (q (w 0xcc259bca7f0efa 0x102c0ac861906e6 0x21c006834b048e 0x21615b8083010a) (w 0x273a043c5051391 0xcc62f681ad01f6 0x125a1b9ca1d08ed 0x186651286550792)))) (q (q (q (w 0x100c1d384c113d1 0xa1410f49e98dde 0x2aac1be81a50076 0x23244254285837e) (w 0x275c23b4b398f9e 0x2aac3e049d78742 0x23244c74b3b8f8e 0x10c42d34b3d8fa2)) (q (w 0x15a411187810bd6 0x9cc3b387711146 0x17ae2d3855284e7 0x1dd2451c5050fc9) (w 0x8943c04b3f8986 0xa1628282848f03 0x138a5a0c1b900b5 0x138a35bc6b70e66))) (q (q (w 0x124451281970e6e 0x10543be8863092e 0x226c22e847b08fa 0x10042714b438efe) (w 0x1be439b8b35168b 0x205404387e2968f 0xcc45a4c98f107a 0x13ca5a5c5db094e)) (q (w 0x138a378c42f0de2 0xcc4378872d0c7e 0x117423e847b082a 0x1dfc44d81970c86) (w 0x1bc62ed84a714fe 0x16a5a5c6431695 0x2cf25a6c4030cd2 0x2d2e5a58b4f817a))))) (q (q (q (q (w 0xf1420984c10161 0x226c22e88db120a 0x3043c287010efe 0x2ca41e640b1885e) (w 0x2ca632a86f90806 0x239a50cc8c91431 0x1bd45a8c1ff1542 0x10541cd83a30056)) (q (w 0x11ec23e876b032e 0x1e1c34286d50bb6 0x66c217877f1136 0x40457c84a708ba) (w 0x17b453f877d10c6 0x192c1b3827096a7 0x235c5988675054e 0x104c59442718efa))) (q (q (w 0x226c4ab88db0162 0x10bc3c287010efe 0x8b2058c0b50182 0x7f402282e9070e) (w 0x2d413880b11256 0x1b542ed8b530182 0x10bc3c386af0d0a 0x2be4253845d0336)) (q (w 0x29fc3be88630202 0xac5a640458bda 0x10541cd83a30372 0x11f4436876b032e) (w 0x66c21785db08f6 0x40457c84a708ba 0x28643e140b18bda 0x1df443180b1017a)))) (q (q (q (w 0x1b54342877f1136 0x2d2c0228a7f0f0e 0x8bc137820c808b 0x10bc35840b18456) (w 0x65c2718b430e5a 0x117423d847d082a 0x1342138c77f1136 0x145c27589cf144a)) (q (w 0x129c2ed847b0bda 0x29fc3bf889b08ba 0x104e019822a870f 0x6cc0d58155013d) (w 0x195402d80f50566 0xac20186890cd2 0x65c20a839b0746 0x11ec23e886d0ed6))) (q (q (w 0x11740cd842f0bb6 0x17b40808af9094e 0x78c11d82b481eb 0x1a6426180b10eea) (w 0x1541e084930d3e 0x287432486510d82 0x3fc07b8101144a 0x6ce20a88630922)) (q (w 0x273415ac391045d 0x2874249c0130036 0xadc55546758786 0x19d250cc8190fca) (w 0x124c0d94675882a 0x176c23d847d0cea 0x1e1c35786850582 0x129c248877f1136)))))) (q (q (q (q (q (w 0x1df4431845d0bda 0x22bc07f80f714fe 0x8b411c820c8367 0x124e058824b03c6) (w 0x8e412883710725 0xdc612581e30476 0x205415b88c91675 0x19d431f8a188ceb)) (q (w 0x1a641b8822b03ee 0x4b432486510db6 0x6cc05e80c10256 0x1abc37180450582) (w 0x3dc08080f10f0e 0x29fc45780fb01fe 0x4b635280b08257 0x28744ec842d0805))) (q (q (w 0x6ce24780f7144a 0x4c357801b0569 0x279420a81b3139a 0x1e14380847d032e) (w 0x11ec3c38685008a 0x226c22e84a70bb6 0xad60958a7f0efe 0x23ba33ac3911399)) (q (w 0x4cc21780550096 0x65c20a82b5092e 0x17b42ed847b08fa 0x1a1402284a708ba) (w 0x218c3bf889b0f0e 0x4ae0958a7f0efa 0x124a15ac70b0ee9 0x1924328869f0d32)))) (q (q (q (w 0x2c5c125822a8db7 0x19444ab869903fe 0x4ae5a7812a939b 0x2766115824b0459) (w 0x20c0d081790129 0x20e3d080d513e2 0x1ec123808515bd 0x5fc0c181ed02b6)) (q (w 0x28fc006407b85ba 0x86c0ac80d50696 0x141414281a3043a 0x1f0c0df837d1556) (w 0xcc43ea80450fe2 0xadc07885db094e 0x1fbc45781010fd2 0xf8c50e40858256))) (q (q (w 0x6d404240958026 0x3fc04a81370376 0x17b4457849101ee 0x218c3c38685008a) (w 0x11ec23e84150efa 0x226c22e84a70bb6 0x102a042ca7f0efe 0x1e840d1845502ba)) (q (w 0xfa4292805106fa 0x28742018429085a 0x1e143808045144a 0x117423d847d082a) (w 0x1dfc44d819709ce 0xcc43ea81bf14fe 0x3dc07885db094e 0x1fa4042848f01fe))))) (q (q (q (q (w 0x1ea04ac12b0202 0xde44bc407b856e 0x115c041807b0696 0x1fac09b81b90f42) (w 0x254007839d0026 0x1fc407881010fd2 0x11f43c38685008a 0x29fc3bf889b08ba)) (q (w 0x1f540df808509ce 0x4ac2ed84a70662 0x4c1f188ee801f 0x1ee24b8133085e) (w 0xe1c28b8013026d 0x11f423d87870d0a 0x29fc3bf889b08ba 0x1fe2041c5db094e))) (q (q (w 0x3c3e18951010e 0x4043f480830fde 0x1f54042819700f6 0x1a1402285ed0662) (w 0x10543be88630f0e 0x129c2ed847b08fa 0x29fc3bf889b08ba 0x65c03d400f8256)) (q (w 0x11ec23e841515f2 0xffc279404588ba 0x2d3c007408387fa 0x21644c87d6801f) (w 0x12ec0eb86250591 0x35607d8b48812b 0x200a07bc8af0202 0x1fec3eb8809010e)))) (q (q (q (w 0x75c19f82c88257 0x57631f812a82b7 0x9c20bccb530255 0x17b40eb82c9067e) (w 0x129c2ed87870cbe 0xcc40bc417f94fe 0x5e625385db02fe 0x279443181b300f5)) (q (w 0x1df42f6817900f7 0x1e1c34287850e02 0x11ec23e8415032e 0x226c22e84a70bb6) (w 0xfd20bcca7f0efe 0x3410f845700ca 0xa1c01d808b007e 0x173415e863b034a))) (q (q (w 0x10a4042837d112e 0x139c0788a250806 0x1bc424b403b8fae 0xcc43eb81bf0076) (w 0x200c48487c50ff6 0x17b4298809516a6 0x1df443187870cbe 0x11f420a8395032e)) (q (w 0x117425385db08f6 0x3dc18c8179130e 0x3c53f877f1136 0x1ea01dc5f70252) (w 0x11ec23e8415032e 0x17b42ed803b08ba 0x226c3c38685094e 0x1e14380877d0efe))))))))) (q (q (q (q (q (q (q (q (w 0x201a01dc0f714fe 0xec007803f8186 0x8bc34286748077 0x1174060847d0036) (w 0x176c253877f1136 0x12c53f87870d5e 0xb2201dc6430076 0x185a03dc33d03b6)) (q (w 0x22643fc82a90682 0xb45a04085810e 0x289424b8133139e 0x212045c5ed0cd2) (w 0x100c217849701e2 0x3d41cd87e90116 0x1b543c285ed0746 0x1df443187870d0a))) (q (q (w 0x117423d847d082a 0x226c07b81970fde 0x1f5418c8a7f0efe 0x17dc09484a70662) (w 0x176c00787e70186 0x2143f4408b8076 0x22c02280f10202 0x17b418c83310faa)) (q (w 0x1df443187870d0a 0xec3f380c30fde 0x3c53f877f1136 0x176c25385f70252) (w 0x23243df400f8c86 0x2102042c7af0f52 0x1c94205408b9192 0x24243e281c70876)))) (q (q (q (w 0x134c0428b3d1006 0x14c400784bf09aa 0x1ec404387aa812b 0x5e6082810301ef) (w 0xdfc3d8855f0f55 0x1ee42d5892f1572 0x5e432a8403078e 0xc4447888d11da)) (q (w 0x11742f684a70922 0x5e431f87be82f3 0x22bc00787af0f6a 0xe8c3be8863082a) (w 0x226c23d847d012a 0x129c2ed8a7f0efe 0x21c3ed417f88ba 0xcbc3ee41839016))) (q (q (w 0x40c5a441a1901e 0x100c32a81050347 0xe8c018847b082a 0x29fc3bf889b08fa) (w 0x6ce2ed84a708ba 0x20540f6c3051301 0x7b43e3421b911e 0x3c4307888f116e)) (q (w 0x5a4147839283db 0x138c0d4819102a2 0x194432283610e5a 0x1e3c182810310ae) (w 0x3c4007821b1032 0x10543c386910dc6 0x1df443184910062 0x11742f684a714fe))))) (q (q (q (q (w 0x86e04a83a3115e 0x25dc3bd841f11b9 0x876298860f0c52 0xb8410e8a691325) (w 0x5fc0d984330436 0x226c23d847d012a 0x124445785db0efe 0x129c53f877d10c6)) (q (w 0x201c41e845d0bda 0x1a8424940958c7e 0x5fe35887070d26 0x6ce3ba82e513b1) (w 0x1b0434986a50925 0xc14441421b8a56 0xd5402187c70f82 0x1dd42a7888d13b2))) (q (q (w 0xf1c47784c309aa 0xe9c377869b08ba 0x8f44db421d882a 0xa6c0db860d06e2) (w 0x100402c877503da 0x8741e684930dae 0x1bb404e80f108ba 0x414081878f0256)) (q (w 0x1a7436c8031143a 0x19a434d86e70dca 0x68420a83a70dde 0x287408281030256) (w 0x5fa095c031082a 0x27410d87750986 0x130c0d9409d8db6 0x194420186c10d32)))) (q (q (q (w 0xf0c04e81050caa 0x117409583c107c6 0xbf204ec031082a 0xaa440a812b860a) (w 0x6420bfc4c30eea 0x1fc0d4815306ca 0x19dc33784e3021a 0x1c1c201868b0e5a)) (q (w 0x4b4360407f8d62 0x642096c22b0a9e 0x4340d4836502a2 0x1c3433982d109c6) (w 0xf1c058869f0d46 0x4b40bf807f0866 0x9bc01880f108ba 0xa5414d822b03ee))) (q (q (w 0x115c46e407f845e 0x20f4411897f12ee 0x8bc403807f05c2 0xc1ce80130036) (w 0x1b8c45785db013a 0x10543c386910d5e 0x29fc3be88630922 0xe22e85ed094e)) (q (w 0x1fe1ce83c111cd 0x11ec23e863f0005 0x29fc2ed877f1136 0x2543dd845d094e) (w 0x15fc4a94003801e 0x27618f8774812b 0x211441180951091 0xe3218002812b)))))) (q (q (q (q (q (w 0x31c26a84df11cd 0x54e00889da825b 0x5fe0088017045d 0x6863df83051031) (w 0x6ce30788b70f8d 0x6cc0f6c2b70255 0x206210dc61b010a 0xfaa0f6c63f03da)) (q (w 0x1eea10ec3c10e1e 0x8ac0fb821b03da 0x3c459b8011002e 0x29fc3c386af115e) (w 0x8b4049805883db 0xdac1b2820d051e 0x10cc1e083c70322 0x199434f812d0856))) (q (q (w 0x59c50986490ca2 0x7b4063816b02da 0x19c434886af0136 0x218c24880310f0e) (w 0x17b42538a7f0efa 0x1f4202cc8af08ba 0x1bc41141679192 0x87407887a712ee)) (q (w 0x1eec42784dd09a6 0x440bf829b02ce 0x22bc23a80af166e 0x1e1438087870d5e) (w 0x11742f684a70922 0x1df4431805905c2 0x5e43da406f94fe 0x70c0e5879e82db)))) (q (q (q (w 0x14141bf897882f3 0x5e43d3897711da 0x5fe44680f10536 0x1ad40e983c70d81) (w 0x1c2c1148775025a 0xd8c1b382e305ce 0x5bc0b5845d0726 0x192c32a84e109aa)) (q (w 0xc404d80c70ca2 0x5b40bf883c82d7 0x137c26a855f05c2 0x218c248816b018e) (w 0x1b8c357845d094e 0x22bc53f877d0f0e 0x138442785db0bda 0xc007805900de))) (q (q (w 0x1be14886b480b3 0x5b60e8833d0591 0xb240b7c2550b31 0x1d020bfc1d70e5e) (w 0x2c20f6c73911a2 0x223210dc3e30786 0x263c3e8821d91ee 0xab435c821f84da)) (q (w 0x1b5c26184d50eea 0x74450e83c300fe 0x11742f685db03ae 0x194420a8a7f0efa) (w 0x188c0bf8a1c84ab 0x1a7c12a82c90436 0x1abc32a86490ece 0x105442e87870cbe))))) (q (q (q (q (w 0x1dfc44d847b08fa 0x218c24880310bb6 0x17b42538a7f0efa 0x1f7a0bfc8af08ba) (w 0x9564088839010e 0x4c164838d045d 0x11f40d1817f03aa 0x1174253877f1136)) (q (w 0x29fc3c386af0cbe 0xe9a0bfc5db115e 0x1ccc35886eb0782 0x68e20a84e30e5a) (w 0xf041e186bd0dad 0x9bc35e82b484df 0x5fc00142858782 0x198c0d7839282ff))) (q (q (w 0xa3c35a822d06d6 0xc9a148c6510c96 0x1b5c2a7829106ca 0x130c262877515f6) (w 0x32c05c865108ba 0xb1c16281d103ae 0x2ae44aa8848856b 0xc6c4c78967102a)) (q (w 0x2bec3ba86050e12 0x11742f685db0786 0x269c14842d18c7e 0x208c2e3883c8523) (w 0x69c0d782dd8f4e 0x235c2a982230726 0x20f40e582dc8447 0xe4c14d897f0f76)))) (q (q (q (w 0x88c2de8327030e 0xa4411e83650b4e 0x1034168818792ae 0xb1c15a84e307fa) (w 0x176c0eb81d1058a 0x1b8c3be80c90bda 0x284c53f87870d5e 0x1dc439b80b90196)) (q (w 0x88e31f80311566 0xa3c114821f0419 0x130c384421f855a 0x87c1658775066a) (w 0x17b42ed83c315f6 0x1abc3be80c908ba 0x2acc53f87870cbe 0x32c324869f0ca2))) (q (q (w 0x205210fc63f0172 0x6bc1c983610ee6 0xb0c147822f0cc6 0x194435786e3055a) (w 0x255c1fe8b46856b 0xcf419a8229134e 0x87c15a82cb071a 0x2e406580c90bb6)) (q (w 0x29fc3c3865f0d5e 0x1d0210fc63f1566 0x87c4ea853d02de 0x217407885db0446) (w 0x32c5098a7f0efe 0xc455987670172 0x1c1a0b7c63f08ea 0x1ba10fc4dd09a6))))))) (q (q (q (q (q (q (w 0x23dc316406f852e 0x9b44c787d10447 0x1dd4302860b0d6a 0xf0457d83970e0e) (w 0x32422e85ed0bb6 0xb140e88a7f0efa 0x28741fe8186852f 0x74416282c7052e)) (q (w 0x1abc371877d0bda 0x2e43258a130f0e 0xc455987710196 0x1dfc44d816f08ee) (w 0x129c2ed845d14fe 0xa3c12b8290830f 0x95e32882ad0586 0xe3419e83351635))) (q (q (w 0x10644ab82570596 0x86c50e83fd082e 0x197c35786e3030e 0x192434f8a130f0e) (w 0x11dc05c80cb0062 0x29fc3bf889b02de 0x61e25385db08ba 0xe4c201818b0999)) (q (w 0x198c10681af078e 0x166411782290472 0xab41618539051e 0x1abc37185bf0b86) (w 0x1d9c3288a130f0e 0x75c01886490d3e 0x24a0d7c77f10ba 0x1ad433189c504ea)))) (q (q (q (w 0x8bc1148ae700ee 0xe341c7833d066a 0xe6c1d081af0596 0x32431f818703ae) (w 0x1e1c338865f0d5e 0x2acc3b386f910ba 0x2e4018864b0cd6 0x12440b784770196)) (q (w 0x22bc2f6877d10c6 0x117453f877f1136 0x2c203bc4a70bb6 0x3c03b40b18cc6) (w 0x164403407782fe 0xe4c0c5817080b3 0x92c1a1825302df 0x269a0c3c1a903c6))) (q (q (w 0x6341c98343066e 0x8bc11486630126 0x5440b840938352 0x255c049838d051e) (w 0x28741fe840f0832 0x1a7c34c81870436 0x284c32486510352 0x16423b80191602)) (q (w 0x26c03b800f0bb6 0x1a3435786e302fe 0x1dfc44d87870ce2 0x1df443184910062) (w 0x11742f684a714fe 0xdac35a4093915e 0x198c116418786ca 0x1ad40c8807d04ea))))) (q (q (q (q (w 0x6a41c9833702ca 0x278a03ec64b030e 0xe34147829b02a2 0x11dc48283a100fa) (w 0x19440d4866b00b2 0x74c5808a130c96 0x1dc00785db002e 0x1abc371817f0136)) (q (w 0x226c3c3868d0d22 0x218c24880310efe 0x17b42538a7f0efa 0x54604988af08ba) (w 0x5ba0c5c07700b1 0x1f4331834300e6 0x1ce0d4809b045e 0x1cc14d82730161))) (q (q (w 0x284c32a86490d3e 0x241400c83a11602 0x24c0a8818b08ee 0x218c46b84910062) (w 0x1abc348868d1136 0x1dfc3be809b0dc6 0x18fc53f88af0f0e 0x129c22e85ed0bb6)) (q (w 0x1ce03b817f001e 0x1de304833b0c4d 0x2cfa03ec3fd1689 0x75c20a807f0dae) (w 0x129c455847b08fa 0x176c2f6845d0556 0x8941f540938786 0x138c1b1841111ea)))) (q (q (q (w 0x2bec3ba84c30e12 0x1cdc155845d03ae 0x7e435a40b188ea 0xcf419a81518452) (w 0x5be15582cb071a 0xd9c0fc827904f9 0x1fc3058697051e 0x2bec23b8775072e)) (q (w 0xf0c2d280930162 0x226c36a84a70782 0x1df43c287010efe 0x19442ed85ed08ba) (w 0x197c52086550ee2 0x75c1558a7f0f0e 0x105450e40b183a2 0x27da0bfc47b08fa))) (q (q (w 0x1f41b9418b83fe 0x62c4ab818d87fa 0x75c0e880b102fe 0x129c31f8a4102de) (w 0x1e1c32f86af0daa 0x29fc155877f1136 0x192c2ed85ed08ba 0x1c22058c6550e6e)) (q (w 0x2c20b7c4c3063e 0x22aa058c10b020a 0x5420c8c0cb03aa 0xb2c19e8335051e) (w 0x89447a41518556 0x195439b818c835f 0x197c0c880b0831b 0x102a058ca7f0f0e)))))) (q (q (q (q (q (w 0x26543d3859b08a2 0x1f8c2828523109e 0xe4c0d3883d108a 0x8b420182e7097e) (w 0xf8c1f083970122 0x2040968477072a 0x92c11c825104a6 0x11742ed81cf03c6)) (q (w 0x1abc3718109094e 0x1dfc44d87870ce2 0x192c336865514fe 0x41432883c10d32) (w 0x4b423b40818216 0x1dd2048c22f07c6 0x1d41728171064a 0x11dc1f183970456))) (q (q (w 0xe3414d839100b2 0x1a1c335868d0212 0xf0c32886d70c96 0x2cdc1e080810122) (w 0x218c24880b10006 0x1e1c357877f1136 0x29fc3be81050216 0x129c0078073115e)) (q (w 0xa542ed85ed08ba 0x1abc2ed80810122 0x2cdc3bf889b0f0e 0x3c08580b10006) (w 0x12441e088af020a 0x1cc53f877d10c6 0x1d622e85ed094e 0xb943ba86070bad)))) (q (q (q (w 0x138423b83e313b2 0x1abc2ed86d700ea 0x2cdc3bf889b0f0e 0x194434c80b10006) (w 0x22bc085800f020a 0x1df443184910786 0x17b4253807314fe 0x4b4482407588ba)) (q (w 0x42c08283c100ea 0x3c59b877f1136 0x218c24880b10006 0x17b42538a7f0efa) (w 0x1d603988af08ba 0xff450e816b08ed 0x78c11481ff12ae 0x414328869908ba))) (q (q (w 0x6dc0b840818216 0xffc4e681570cc6 0x5ac23b8a1d07fa 0x129c22e85ed0bb6) (w 0x1abc37181090efa 0x1dfc44d87870d1a 0x414325868714fe 0x8ec12882530216)) (q (w 0x218c2488b370102 0x1abc3bf889b08ba 0x29fc3be87870dc6 0x176c2f684a7115e) (w 0x100438487748123 0x7fc17289570dae 0x20411d80910452 0x1e1c35786e30bb6))))) (q (q (q (q (w 0x218c248877f1136 0x17b42538a7f0efa 0x194432a8b3708ba 0x206457810b020a) (w 0x218c24880b100b1 0x17b42538a7f0efa 0x11dc03988af08ba 0x198c4e683fd143a)) (q (w 0x1abc2ed80810536 0xc3bf889b0f0e 0x1df443184910162 0x11742f684a714fe) (w 0x22bc085800f020a 0xc82040c07500e6 0x94411c86270b4e 0x198c037822903c6))) (q (q (w 0x255c4e6807703fe 0x11dc50e83fd082e 0x1abc2ed808109c2 0x1dfc3ca889b0f0e) (w 0x2c40018b3711ae 0x29fc3be88630922 0x192c22e85ed094e 0x194434c86550ee2)) (q (w 0x22bc085800f020a 0xe4a037c07500e6 0x16fc17186bf02ca 0x4b4201818b036e) (w 0x20044eb866303a6 0x255c0ff8529162e 0x1ad203bc6550bb6 0xac417182e504fa)))) (q (q (q (w 0x69c0db82dc8103 0x1c24191831f0726 0x1004082810b0caa 0x1ad419b83928123) (w 0x198c0fc82e7036e 0x1dd4299822f0452 0x10c432580810122 0x1d403780770866)) (q (w 0x41408586d510ba 0x1b8c357816b08ee 0x2c40018b370f0e 0x22bc3be88630922) (w 0x1dfc44d85ed001e 0x176c22e807314fe 0x6dc1c94077894e 0x2cb4114866305ce))) (q (q (w 0x41403b81d30686 0x1e1c35786e30216 0x2c4001800f166e 0x29fc3be88630922) (w 0x22bc22e85ed094e 0x1be037807500e6 0x20f416e81790f75 0x1bc14d80750212)) (q (w 0x1be03988af001e 0x1d617583230ee9 0x11da037c63f00dd 0xc037801900b2) (w 0x1df443184910162 0x1dfc44d88af0bda 0x176c22e807314fe 0x2741664003894e)))))))) (q (q (q (q (q (q (q (w 0x9bc03f82af050a 0x190c001405988ba 0x167446589a88007 0x1be3078629102a) (w 0x1fa02cc3c500b1 0x2112039c397078a 0x2aca03bc4e700de 0x1cc2018497020e)) (q (w 0x13bc05c845d072e 0x190c420408189e2 0xc03b884e8123 0x13ac395807c80ef) (w 0x16640c0833f0eca 0x65c0b682c913aa 0x75c22e847b0e5e 0x2c60e187c0813b))) (q (q (w 0x125c0abc02d0825 0x13bc2018ab3020e 0x7b20b2c45d09e2 0x27243f1416b90ba) (w 0xe840b2881502e3 0x17b40eb84e702d6 0x1e1c357877f094e 0x59653f877d10c6)) (q (w 0x213a014c0290455 0x226c42e809d02ca 0x29fc3c3865f0efe 0x2762ed84a70006) (w 0x55c24b802f0051 0xbe04e80768053 0x862a5802104c1 0x2760e883470591)))) (q (q (q (w 0x19120abc2af0ca9 0x68c3968497020a 0x27a0b2c41509c6 0x155c36b409f820a) (w 0x100c0fc8775086a 0x195434b87050126 0x27c003865102fe 0x1b543c2833902d2)) (q (w 0x17b43be819111ae 0xaac1668197088a 0x176c23d847d082a 0x1dfc44d845d094e) (w 0x1e1c32f88ab03a2 0x41424b409394fe 0x2c0c477864b00b2 0x1054049816509d6))) (q (q (w 0x226c23d847d032e 0x197c0c888630efe 0x176c2f6877d0f0e 0x129c53f82ab088a) (w 0x6bc1f4405988ba 0x10bc216818d06c6 0x13243a184f30e12 0x7440c586c10eea)) (q (w 0x1abc36a874d02a2 0x1e14380877f1136 0x3242ed85ed0efa 0x2e432586511566) (w 0x129c155844500b2 0x1e1c32f819108ba 0x190c017800314fe 0x1944325815080b3))))) (q (q (q (q (w 0x1640eb88ab0172 0xbc1558191088a 0x1abc253845d0bb6 0x18fc53f87870cbe) (w 0x13c40868496805f 0x1c2018679085e 0x2e4065845d1566 0xf1402483e6800f)) (q (w 0x1660ff85568093 0x92c24b83c91669 0x4b40148049020e 0x1a6437980b7018e) (w 0x117435e86b30d6e 0x1d2c4c0402988ea 0xadc4bd825f0127 0x1efc42388190342))) (q (q (w 0x17242a2410d9012 0x2de05b812c82a3 0x7fc159807f0de9 0x13c4496874d092e) (w 0x7f40b2c45d0212 0x1e1c36a85ed125a 0x10540cb877d10c6 0x129c2ed847b08fa)) (q (w 0x29fc3bf889b08ba 0x5e62d588e482d7 0x18b4424818191da 0x10d402c818b8c1e) (w 0x646273842f031b 0x4144da41a19442 0x235c2f681a0835f 0x4c11541a18efa)))) (q (q (q (w 0x6de55086550036 0x10540cb81a1100d 0x129c2ed847b08fa 0x29fc3bf889b08ba) (w 0x255a0b5c98f02d6 0xfaa0d0c01900e6 0x104406680950022 0x68423b8029016e)) (q (w 0x6bc0fb81fd03fe 0x1b542ed8369125a 0x1dfc44d87870d5e 0x125c1df87850e02) (w 0x1df443184a70212 0x5ac22e85ed14fe 0x2762014c4ef09e2 0x6860fe8095805a))) (q (q (w 0x42c0fe8095092d 0x201a04ac6950c92 0x29640c541cf805e 0x1b940ff83cc83a3) (w 0x1a6c37381a1036e 0x6861ff89e9074e 0x29fc3be886303a1 0x123c0d0845d094e)) (q (w 0x139c25385ed0bb6 0x226c3c386af0daa 0x68600c8a7f0efe 0x168c2e189d10c71) (w 0x62c0ff80590aaa 0x1b5400184e711ae 0x17b453f877d0f0e 0x68601780030342)))))) (q (q (q (q (q (w 0x7fc51083970799 0x140828aa1092e 0x1cec39f80950dee 0x11742f681a109e6) (w 0x1b540178003094e 0x1df443187870d5e 0x17b40c8801914fe 0x5ac53f877d11ae)) (q (w 0xc01780770052 0x17aa002c1cf001e 0xbbc17485c306ce 0x1cfc394818b03fe) (w 0x17b4217848f09e6 0x235c3c386d509ce 0x62e2608a7f0efa 0x1cec04a80c702cd))) (q (q (w 0x13043c386af09e6 0x11dc0c584970136 0xa42ed877f1136 0x29fc3be8863094e) (w 0x6340b5845d0bda 0x176c00284770316 0x139c253845d0bda 0x1df446b877f1136)) (q (w 0xbc03b802914fe 0x213c0e7800f0006 0xa61588074800b 0x1ae203ac11f05fd) (w 0x190c002407786ce 0x2c12002c2210c7e 0x37416d40958d1e 0x203c3e582b7060a)))) (q (q (q (w 0x11f204dc7b51006 0x2cbc5a84167816e 0x14a44d68b3113ae 0x1b542f685db08ba) (w 0x1dfc42e889b0f0e 0x129c53e877d11ae 0x114c2cf416b800a 0x183c447851f0c52)) (q (w 0x70c50b840a8317 0x232c31b418d8fb2 0x1efc3d8860f111e 0x223c48041918f5e) (w 0x6de18281a1856e 0x18fc0c8898f102a 0xec017800309ce 0x88401788070442))) (q (q (w 0x1bd40fe892c839f 0x1e1c36a816b1442 0xe8448281cf0c86 0x29fc3bf889b08ee) (w 0x1425385db08ba 0x5ae1108003085e 0xd9c1b1823f0e7d 0x205c3a682ed09e6)) (q (w 0x7640e9847d0b86 0x1adc4ea83a113ae 0x129c2f685db08ba 0x1b5431f8005005e) (w 0x1dfc42e889b0f0e 0x13040e7864314fe 0x1eea0e8c2210006 0x20f20e9c2210076))))) (q (q (q (q (w 0x16a447241d98c86 0x23540c587da83c7 0x1f5a0f6c53109ce 0xbc0f681f991aa) (w 0x24144c7800309ce 0x129c0ec81d3000a 0x29fc3bf889b08ba 0x5ac24b41d38442)) (q (w 0x11740e9810909de 0x218c00184a70bda 0x73c1108a7f0efa 0x4b40b2847c82d7) (w 0x7440d781fd09be 0x11742788369125a 0x1b5425385ed0bb6 0x218c3bf889b0f0e))) (q (q (w 0x13040e78a7f0efa 0x4b6110800302d6 0x223c4d4837f132d 0x1dea0b2c7af0f56) (w 0x70c291816b883e 0xd343c8860f0c52 0x59417081d1911a 0x4b42988643107a)) (q (w 0x139c00281cf131e 0x88401d802f0006 0xe110802f100e 0x16001800f0f59) (w 0x2acc007c2ab0889 0xee4458a58805f 0x2264036886b0349 0x1b656a811506fa)))) (q (q (q (w 0x2ab2096c5290a71 0xae43c841658e42 0x129c22e802e839f 0x19540168496805f) (w 0xc14181800483a7 0x3ec0e98ac083db 0x129c2f6845d016a 0x6bc58c849683a7)) (q (w 0x100c1b48109125a 0x1604541420d9442 0x8962a782088437 0x8a651081d30805) (w 0x83c006834b10b1 0xbe408f811b0457 0x46e15b837d1132 0x26a408fc5ab1585))) (q (q (w 0x8e6307822d91ca 0x255c01982f112b5 0x226c5a7847a8477 0x11743dd8a7f0efe) (w 0x125a11fc4a70bb6 0x13bc106424b878a 0x70c4a2425189e2 0x14c40e8883c84a7)) (q (w 0x94c3e441d189ce 0x7444c742538f82 0x26a20e8c23f0c86 0xb6c47681cf06fe) (w 0x6920e7c1eb0ac2 0x28ea0d2c639051a 0xc3c0e7425786fe 0x98652c8842839f))))))) (q (q (q (q (q (w 0x2bc3fa81cf1089 0x29fc3bf889b08f6 0x129c2ed845d03a2 0x8fc4c784e70006) (w 0x256307809483a3 0x139c11f81b703a1 0xfc3dd41d1931e 0x1ea406487ae807f)) (q (w 0x30c3db423f920e 0xfc23d426f900a 0x9ce53f877f1136 0x117425385db03a2) (w 0x9e61bf8ab084eb 0x822142ca331005 0xa42178435110a 0x13243858a21047a))) (q (q (w 0xa635188d70eea 0xa42998a470595 0x263c30d80030bda 0x1d0c041877d0cbe) (w 0x640078651005e 0x226c23d80b908ee 0x117425385db0efe 0x1b5440a82ab0e9a)) (q (w 0xa63218a7f0f0e 0x95c13c80f104c1 0x1f7c1d3888d11ee 0x1d3404188cf0052) (w 0xbc15586ef0e86 0x1e1c36a84e7050a 0x11dc00c877d10c6 0x29fc3bf889b08f6)))) (q (q (q (w 0x117425385db03a2 0x190c4c7860f04ea 0x9440fc4029902a 0x117440188050742) (w 0x3243e8408389ce 0x17b4014808303f3 0x1df443187870daa 0x226c23d84770032)) (q (w 0x176c0e88a7f0efe 0x190c13a845d094e 0x168c31c4019902a 0x20e12b89968053) (w 0x201a11ec10b0495 0x2c43e5426183a2 0xc3fa40b1919e 0x2a2c489840a84f3))) (q (q (w 0x166c123837f156a 0x18a43f1834f06ae 0x1f44307888d0a46 0x3243a680b1107a) (w 0x205400c82610556 0x1b544c784e70c86 0x1dfc44d847b0f0e 0x117425385db14fe)) (q (w 0x1174139401984ea 0x1f42130c4a70bb6 0x32441e8273838e 0x208c184894484eb) (w 0x9d43f180810fea 0x218c23d8477015e 0x29fc3bf877d1136 0x176c22e89c9100e))))) (q (q (q (w 0x98400184a70bda 0x263c0e880190c86 0x8743e0401989ce 0x2064d4837b010e) (w 0x1f4a0e8c5150031 0x23b208dc7e50236 0x2ab412f8095812a 0x25040cd425f856e)) (q (w 0x8a2130c4a708ba 0x1df4060868510c6 0x176c53f83310f0e 0x13c400c84c1094e) (w 0x30401586548453 0x17b4436813501e6 0x112015c109094e 0xcc32580c101ea))) (q (w 0xac0c481af05d2 0x1b54342889b10c6 0x1e1c3bf877d0f0a 0x17b42ed826114fe) (w 0xae0848003094e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,544992735355641897),(2,6198790622437203173461),(3,31240913371237018213345782707001623060757407244294),(7,113944505517494023846535175),(12,4464580492431935070293),(16,71335072983970160288530573),(18,108312298430598),(20,14899724399),(21,67964833700729398799010683805055049753),(23,1012748897858443669405427998741),(27,6789226075723727536263),(29,103064726547790922779271190),(30,122060220809351),(31,98966247743509),(34,3813890259493122497550519969549656285102915604),(36,812120101089538250969568321543),(44,886400735498763035595321565225),(48,905307647540011140),(54,549700994782680642283570929812),(55,139103590662198),(57,27204041057644087159070738),(58,7010591510957521100935),(59,1819488887966720044),(61,1387164214124453908),(62,12839492374438441771036),(63,1825632291587963895034968969199622),(64,9335065933271263330332),(65,999893686014959766),(66,684615316571127832),(67,139103321907359),(69,1008905832870412384),(70,4219251282054889266484086431613062),(72,138553498501241),(73,6789226077374270087300),(74,626464762235089053829261836460),(77,67705896862850665047883800),(78,11363433064927097757716),(79,1062178850868946647605405974547),(81,933442456179874167462123986969),(85,981902380739747991),(86,100067639189659),(88,725163659088871452),(91,3431477246561202905094),(102,15717068780756244143063044),(106,4464544459234318950423),(115,8227964015537009361036),(122,39190326541199315507580779025856292271308497166356),(123,9335065894779699314712),(134,76167787430468789033402392),(141,623977397139857506918499336220),(143,1139548160719118527),(144,1013428127148531847),(149,6752323580377926148246),(150,107598678076773038438522916),(168,1130533264413204676),(169,10920940888539839766533),(170,10404369016175280226331),(171,1842001388075270148),(173,11363649242107258052628),(174,6641372854870532849694),(176,539798683504857145659517714572),(178,9334881264245931319444),(179,56494542810656395003609061501729742854),(181,1139548160584876241),(182,1387137825308483604),(183,1837536825943236669),(184,139103120580638),(186,837758051981418645),(188,139103724880047),(191,462803294846874055095127097741814030974980),(192,1139537714217459893),(193,9335065921169186537502),(195,217707530518559),(197,9335079445722031530165),(198,557138911662767026659052142622),(199,19608161693956502602547372067463077910),(200,8191038984043746459672),(203,102762974739760578751537172),(205,103366404595866019574505497),(207,57429843203460139597349006),(208,1139532763864948917),(209,20605062413339159585956242541011763204),(210,8486502177488013353110),(215,11437512798288868728851),(217,1139510773430009884),(219,1139532763797823641),(224,2039913),(231,626466879072749479995576098964),(232,4464580493531648024661),(233,67963718561871268089464714230713458692),(236,1835129),(241,139103724880079),(246,55919571480725637013626965),(249,9335174022960856342696),(252,85767611654165),(258,7261949424761318277199185171636231),(259,487303957653347351237809649368680003321860),(262,31243054274083051972874843234388663486890463649796),(269,1040457421158686884),(270,16979968157),(271,1783494178157273166),(273,139104999555229),(274,88859700516782703827542022),(276,2454429082587748424379803357143065),(277,455617249491749865287262027910),(278,139105000022238),(284,16980435166),(285,3456955825526930062542583972235902759070744580),(286,846786653429897554816993255431),(287,810733705034899477),(289,138551150149788),(293,846786653429897554816992985095),(295,59488956659663841706005026728650768388),(296,3813849398691778805281969137184518138079993860),(297,4563997773838954817330486108733468),(298,9335079376994097872926),(299,999895335282401430),(301,57128534157826009028919432),(303,76472749273756971239284884),(304,36573843357969765645082649),(306,549693740342265192475998208148),(311,8412526029114077519893),(312,34438015136444261848777492277882973522422371876868),(313,123705863905308),(316,756671264831758421),(317,886396201694690895436865437737),(318,130870278536229392593764366),(320,105015240130704),(324,122060220211335),(326,16040902799),(338,11879645328),(339,13208364209366676987945),(356,1387141674136010772),(363,8449455565305607004329),(366,87967373262864),(372,1396149973036613654),(376,1396220891536605206),(377,17282053251296826546188019068156821526),(393,16711590041),(398,93091568209844249846513669),(408,299616552193149982701286268948),(421,103915996954781),(429,7896161325634938413108),(430,1130504673687732372),(431,35062058772539289297477652),(460,107599010100150317097787465),(469,117111747322004),(472,117111478493317),(485,8412530502476195242009),(488,1044962122311262409),(490,1040455223679312073),(498,812120101421584155593287475268),(513,224306412503116),(541,15101190304),(549,31060567273402546216895800199864760625357687955477),(559,89464348038143194538647559),(560,12581143384562709635110),(562,124825059259460919339827222),(568,75566202636138020875944082),(572,12544200349672429617172),(575,16980590653),(578,1031441426750709908),(588,232759326963731751916120752136),(613,1040449725517078678),(616,1837521980522930254),(619,107598235332395619655786537),(621,139104999022653),(626,1139536064345972893),(673,1139536614101786781),(675,9335097462319832473764),(685,886400735277397602011667947561),(686,1121527164670107874),(692,4464598511229095051300),(695,126451958227017),(698,125357748330601),(701,109959283810345),(705,999917328266616967),(728,1396180210076278806),(759,13872496542763149099063),(780,67963718160773255231715762716331360260),(789,102763306749625409193877529),(802,213856219611140),(803,2810165),(804,216055242866692),(805,218254266122244),(806,462800802483534729566910418882472429658118),(807,213858904293420),(808,222652312633348),(809,3514653),(810,224851335888900),(811,126034796825896133218549828),(812,1126024165750956215),(813,255044061096568090691153240086),(814,12581242454956271116313),(815,3547445),(816,15237542059880044871702),(819,3252489),(829,84122639433780),(833,3514649),(834,3547417),(836,3350811),(837,3320765255823988736044),(846,3186983),(851,12618036865012607426579),(853,3481897),(854,2109588500407897883224606415044616),(855,3547433),(857,216060075294796),(859,37480242601799905253621788),(860,222105241501740),(861,224854020571180),(866,2531609),(869,257522057164172478927826354196),(870,11474343214599618478088),(874,3547447),(875,222108194734179),(878,31133566489239492302766102),(881,3547457),(884,2393557092557860909331686183059476),(890,30830929165428868883472390),(893,103669226351078687398985736),(895,3481929),(896,3514697),(897,126035018231867610875183154),(899,217709342736460),(900,1837536825943212090),(903,3542180230654153293840),(906,886400735498763035597200875593),(908,103366625961301253502320695),(910,1139511873076871343),(912,1139514621923090613),(914,123708817088672),(919,881506399244266231986032812052),(922,3209981195945246973981),(924,107598382910851808959569961),(928,126034354072493372836585513),(931,138548934582325),(932,6247269378149671555080555692457990),(933,100615582834820),(934,1396163716932059167),(936,3514711),(937,3481957),(938,107900909459610304393134148),(940,31133566412661804285370376),(942,3481959),(945,886400735498763035597402202185),(948,215511728767022),(949,84628054391824420939399176),(950,1040457421293019305),(951,12654997893409333985302),(954,124826092412252981700476978),(955,15101321420),(956,139105000071341),(957,139104999997644),(960,7261394825205866787613915752996873),(961,126033763704625420093005844),(964,139103523479700),(965,828762948696899734),(966,2454463747326441790830877889437725),(967,9297717489193711812632),(968,1139532763999158430),(969,1824010081726464031),(971,11437801045709128376351),(973,11437801079796069490719),(974,900803498021822473),(977,4650168178185767948605416452004964240816775205),(990,8596867351469420511256),(1023,14294753301),(1030,136353804632183),(1048,1035953272983052388),(1065,103366958043230825345597513),(1066,103366958043227526810714191),(1069,103367511432038939215175702),(1070,3416421),(1071,11363577188362450542617),(1072,118211594543302),(1073,3383639),(1074,3383607),(1075,2547993),(1076,2393542236369772647757286555721750),(1078,84628017489329074735357972),(1079,15973728467),(1080,2810137),(1081,12617996333166656643094),(1082,139104932765844),(1083,11437373172956055117855),(1084,2072812),(1085,103366367693365725098336287),(1086,1013428127551529110),(1087,968391031363379333),(1088,1387154318519672857),(1089,8301863582922177691784),(1091,117112082702489),(1092,136902688047273),(1094,2072764),(1095,16980025517),(1096,16711999689),(1097,108504892776592999338098761),(1098,118211795779732),(1099,828762947891486870),(1100,828762948696793238),(1101,3416405),(1102,8707894651363880632489),(1103,117112082899145),(1104,16980476092),(1105,1135030816121782302),(1106,824258248953766021),(1107,564564738657337360201624461447),(1108,812119194395110487953636663321),(1109,11363739315200122454036),(1110,6936804533563641110676),(1111,4464580491881843695638),(1112,14430150804),(1113,7010591510957722353799),(1114,126451958227045),(1115,139104999612573),(1116,833250047327371304),(1117,105015844151461),(1118,3416373),(1119,10367606130769331109908),(1120,2793781),(1121,2352977417163207235219136799080468),(1122,19275996696640531701773557191911440404),(1123,19275915559573569796066474858350149652),(1124,16980025501),(1125,12819292332),(1126,3514709),(1128,16979435581),(1129,117112149426308),(1131,3383655),(1132,1139534415481462938),(1133,99135643833552435346219033),(1134,123709018071193),(1135,2531625),(1136,8560320698775009566884),(1137,11363716812595618291732),(1138,16980492510),(1140,125351372595241),(1141,9298203974172413624516),(1142,139100905971886),(1143,30226466255621554296102916),(1144,1031424932129874068),(1145,9335097462319832735940),(1146,11437512784544503603238),(1147,139100905914525),(1148,2810167),(1149,89464348029142593159110694),(1150,7010591510957923836054),(1151,102762273731957281459183645),(1153,12654997889560707645462),(1154,102762421323925919114084425),(1157,8412616117598292582454),(1158,846777347407683748),(1159,1040433780048076967),(1160,9224371956382669463709),(1162,11400484171913575432200),(1163,7379400237759766667285),(1164,67103316034419602213765266),(1165,15975263202941212065817),(1166,12138353934861957513224),(1167,1067478469435760772),(1168,2793753),(1169,2109588490735310590562870363340808),(1170,26297272838392927807021076),(1171,217903744076384856869003640854),(1172,2352987321590326626475598363672596),(1173,84628054247701536751951879),(1174,1396163716931960863),(1175,16980492478),(1176,6715326459403781218327),(1177,1139514621250707477),(1178,8560320698775009263749),(1179,2064481),(1180,89464237222577360865640473),(1181,981902929958609095),(1182,1126024165952250003),(1183,136901614051380),(1185,122060220833942),(1186,7416419872882147139732),(1187,900819991636017215),(1188,107598678076773038303895588),(1189,125356406153333),(1190,1022571721747150195846537592854),(1191,6715317451105014849557),(1196,2393611563733162676467502080507924),(1197,137454054523039),(1198,102762421305909871135719444),(1199,2231322579062941979623303044972566),(1200,107601666485341776270606372),(1201,117661166788679),(1202,13171371602989692387336),(1204,1022420481855627428),(1205,1022418282630906004),(1206,130307229065376),(1207,1013430327111630998),(1208,123709488152726),(1209,125352446599209),(1210,17282053251296826546201529867038933014),(1211,100066162040855),(1214,123709488251030),(1215,9664077865),(1216,828762948898226326),(1217,16980590701),(1218,13208332683068834390054),(1220,15100805215),(1221,102763306749625409194074141),(1222,1139548160316448965),(1223,2064505),(1224,9335178531511306199250),(1225,9297978755151536250903),(1227,122057469034655),(1228,8486322015906839584791),(1229,9298185943824139460677),(1230,139103523479762),(1231,93393799696301145501483044),(1232,1387163114612752404),(1233,3136320334185749331972),(1234,227807566732794247322431291400),(1236,16980361406),(1237,51509674068472335329081600336944316420),(1239,9335079425376905306260),(1240,841834288957424684241984397337),(1241,117110136283270),(1244,139102650876063),(1245,881489779465779627476426440772),(1246,14430150789),(1247,16980082875),(1248,117112082702469),(1249,255042852133805447216663412740),(1251,25390246441303524251942918),(1252,139103120580767),(1253,31240913382126718609381001687943051324623807365124),(1255,2454463750953809558968432324689940),(1257,107598678076773038438522948),(1259,59157542118927522824365464420080042061),(1262,15827702749603867836436),(1263,10367538570177045381128),(1264,2109588490735310581555671108583432),(1267,968389382095954055),(1269,2031713),(1270,15975276702193544249352),(1271,17281748995341499385620519706326933512),(1273,16711606453),(1274,2941239),(1276,126034796735813694035361812),(1277,26598397344524330000916488),(1278,109953914445833),(1279,16711589942),(1280,7010591510958326538409),(1281,1044949476249747589),(1282,959382182505652371),(1283,14698602694),(1284,137454390329550),(1285,139103657771214),(1286,1396146123605008409),(1287,1076486768202145926),(1288,1076488417469587590),(1290,1013431975842226336),(1291,1013423729102028959),(1293,828750302635262087),(1295,118211795796118),(1296,3542202753600092471326),(1297,136905171460325),(1298,1842020078028251140),(1299,103669742931986839857840166),(1300,14430150852),(1301,125908377288905),(1302,13909376486572957155350),(1303,14295908485),(1304,16711983305),(1306,10330613578821393367060),(1307,123709957603409),(1308,2352977417163207235222985291218964),(1310,117111478526085),(1312,1387155418031472669),(1313,70126147096801536703266948),(1314,136902687924377),(1315,2072637),(1316,139103321841823),(1317,2924853),(1318,12654862768925824958484),(1319,139103120777415),(1320,2474746160557239841457292339200020),(1321,16711999717),(1322,129661131472793214655168520),(1323,123709018071185),(1324,103366958002694580072947734),(1325,16711491737),(1326,122060220833927),(1327,123709957595293),(1328,136904567095465),(1329,15101198431),(1330,15100272721),(1331,68008866516337774661124231),(1332,15100797081),(1333,75566350241620205252116639),(1334,118211795853513),(1335,117112082505881),(1336,138003609215111),(1337,1139534414541717664),(1338,11363716799950899027988),(1339,125908377215124),(1340,1031441426146566297),(1341,15101255888),(1343,1693419987324821589),(1344,1031441426146336915),(1346,10330573013989154013204),(1347,123708817088545),(1348,123709756686490),(1349,14027448510),(1350,139104060350660),(1351,139102516814029),(1352,123709957988553),(1353,122060489285767),(1354,136904701313193),(1355,69521425950599287018160262),(1356,118211795656857),(1357,122060489285782),(1358,70126220762173494038659208),(1359,881489781753175892616410841156),(1360,11437512798288398827539),(1361,16711606425),(1362,8523224525002509721750),(1363,124825944730198607066185798),(1364,7416419872882147139734),(1365,824256599485046934),(1366,846777347407683732),(1367,84628017489329076144701465),(1369,1842018980395655174),(1370,123709219651743),(1371,123709689569481),(1372,139104194322604),(1373,13872496543862660726837),(1374,6937351642940008283642415571984406),(1375,124825059259460919809728537),(1376,10330573045875393896456),(1377,139104999694510),(1378,419247151739009632069502721980612667957254),(1379,20106967047813607907064896203457216532),(1380,103371385356380809277882390),(1381,16979451999),(1382,139103322169534),(1383,93998336402091954316001318),(1384,16711590057),(1385,1031442526463664276),(1386,6752269527285920596103),(1387,8560320698774741164228),(1388,136904768413865),(1389,123708951306400),(1390,7416352313939464470676),(1392,11400619292548458135574),(1393,9297992271997732044824),(1394,1071983720276615337),(1396,30224768984008543076139012),(1397,232759326963799318555384815636),(1398,232759326963799318555384848409),(1399,8783305932520993448434993025302550),(1400,122060220588179),(1401,93091568209844249846685716),(1402,16980476083),(1403,1067448230181314708),(1404,103367511432038389324652566),(1406,292182262275129505533585989652),(1407,103915929854108),(1411,222854899623056136557652131844),(1412,11437373172956055117849),(1413,17282053251296826546188019068156821535),(1414,93696104915640006664953897),(1415,84628054382816122173046792),(1416,15975276698345052209160),(1417,8486502191235465855176),(1418,886400735498763035596462563379),(1422,31131795439656287464644612),(1423,137454054465695),(1424,8412674679794598215812),(1425,126033652970117782307250201),(1426,11363649245956354228265),(1427,1032472521387962221729939890201),(1429,487303957653347351237809667385279079661572),(1431,881448370657337264749968433157),(1432,108203325431501441642864647),(1433,855784546662424726),(1436,1035927428419862556),(1438,12147695644),(1444,66526896373790)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753178,get4 s2753178 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753178 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x192c30c823d0475 0x218c23e80c1016a 0x1d0c39e86d51136 0x1e1c3bf877d082a) (w 0x10bc53f86b709e6 0x1f2c3e082610202 0x17b42ed845d010a 0x186c00c84c1094e)) (q (w 0x9843dd40f38c1e 0x3cc26f8a21085e 0x642608b491192 0x8a2079c1d1131e) (w 0x263c3d881b309be 0xe8c23e41898032 0x100c01587ba8453 0x62459e84df0e0e))) (q (q (w 0x6426080f309e2 0x7445a4402b83a2 0x2094187894481e7 0x70c3f141898ff2) (w 0x20e44780828477 0x148211ec7f90faa 0x139c41e82618476 0x22a13ac02b03a2)) (q (w 0x8ca045c7cb0c7e 0x20e403881eb0b16 0x11f403983a3103a 0x6bc24b81f7018e) (w 0x226c431892d04a2 0x1e1c3bf877d0daa 0x22c26f836914fe 0x1fbc407830f0212)))) (q (q (q (w 0x129c2f685db08ba 0x74400c84c10006 0x86a045c2750056 0xa643d3421b83d6) (w 0x80c34583430726 0x31c23e80730dea 0x94424b80330562 0x218c496874d035e)) (q (w 0x1df437186d51136 0xda453f87870efe 0x71c0e587d109be 0x17b42ed845d034e) (w 0x13c400c84c1094e 0x73c40f42858212 0x275c4a283eb104a 0x170c06680af0022))) (q (q (w 0x6bc23e84970066 0x218c380892d0e9a 0x1e1436a889b10ba 0x29fc3c3877f0efa) (w 0x1adc208841506d2 0x129c2f685db08ba 0x4618781090252 0xd0c1c9829905b9)) (q (w 0x1cc37a82030d16 0xcc15880c708fa 0x1d3412881af092e 0x1b5444d8863125a) (w 0x1e1c3bf877d0dc6 0x137c1b481a914fe 0x42413c82850022 0x13c4045863f102a))))) (q (q (q (q (w 0x176c22e802b04ea 0x130427384a70bda 0x20ea008c1d10032 0x3c40fb821712be) (w 0x2264217843505f2 0xae3ee8a2106fa 0x1df4342886303a5 0xcc453f80c10f0e)) (q (w 0x137401584f10806 0x130425385db08ba 0x440f682b70032 0x7443da80030fde) (w 0xcc426f802a8067 0x97c46480af0f96 0x11743da80331082 0x130427384a70bb6))) (q (q (w 0x440f682b70032 0xae0e880030fde 0xce0f281e90125 0x210448683530129) (w 0x4a4019809b09c2 0x139c00187ef0056 0xadc17081d10032 0x2802015c01103da)) (q (w 0x2ab41a8834b1196 0xd2c4564033856e 0xb7a045c37b1196 0x232c0f2809384b6) (w 0xadc09582f90276 0x26e10a812a812b 0x24e0f280670125 0x12066c1170135)))) (q (q (q (w 0x4ee00187f9036e 0x46c19880af0065 0x2232019c1631192 0x58e3e9811b8e42) (w 0x1f944e780f11131 0x6840da85ed0662 0x6440198163017a 0xadc17084a70bb6)) (q (w 0x18da019c13b03da 0x1c40a5419185ee 0x14ec06381de8297 0x1d6c44d885d08fa) (w 0x52c412899b130a 0x14a40c889810492 0x2540fb82171096 0xc25385db08ba))) (q (q (w 0x71c0f6835d11e2 0x25609482e1021a 0x38409c809b0019 0x1e4c34c809501a2) (w 0xadc0e3816309be 0x6dc3c7813b03da 0xac31f80330252 0x4417084e70032)) (q (w 0xbe4088822a8057 0x3740458ad51666 0x24c006408b856e 0x4ac17c81111196) (w 0x10c52a4093856e 0x26141e181450ebe 0x7dc10b884b0322 0xd740c4839b0126)))))) (q (q (q (q (q (w 0xc253810d15aa 0x7b4045812905c2 0x384066800c8117 0x6dc015808b01a2) (w 0xadc31f813b0066 0x4640384e70022 0x18dc015c37b1585 0xb402d40338c1e)) (q (w 0x4cc0d5839b0746 0x3ec0988045092e 0x130410f8a210cce 0x117423e84dd09b2) (w 0x16e08b88b2805b 0x192c0d78155013d 0xbc167847d0036 0x176c22e800f0556))) (q (q (w 0x1b543c284a70bda 0x1dfc44d87870cbe 0x404022408b8d12 0x129c2f685db01ea) (w 0x1fe403687e48127 0x1b609487f915c6 0x16c15e80db0019 0x6f41be889900da)) (q (w 0x1fe43f28ae3022a 0x74441e405b8252 0x1d0c559847c80db 0x130451084f3082a) (w 0x1cdc0458730812b 0x13042ed809500fa 0x226c22e84a7001e 0x3dc3df407d8efe)))) (q (q (q (w 0x193c105827c8117 0xe2c1c1833d0d3a 0x10d439682ad0aa2 0x2684164842f086e) (w 0x1adc2718137059e 0x1054009801b0002 0x226c46b847d04e2 0x1dfc3be86850cbe)) (q (w 0x22c0618abb0f0e 0x17b42ed845d0c7e 0x642608003094e 0x603685130022) (w 0x114016822904e1 0x1df4342889b10c6 0x2aec07d87870efe 0x17b42ed845d0186))) (q (q (w 0x4400c8003094e 0x1eec278806d0a26 0x3ec56340018002 0x32407987bb0bda) (w 0x4425385db0002 0x18fc01987d28003 0x139c0e3802d8f8e 0x256083824a8117)) (q (w 0x11f4166839d02ad 0x176c22e8095000e 0x13c420184a70bda 0x206040805a800f) (w 0x1fe44d4837b0439 0x31e01988248137 0x2394291843d08b1 0x199402b808f131e))))) (q (q (q (q (w 0x31c04a83eb0c92 0x2e404d8309128a 0x105423e80af0196 0x13c435b840d0822) (w 0x117440a863f0102 0xc25385ed0bb6 0x4a428984c109ce 0x1df4431877f1136)) (q (w 0x22c53f87850e02 0x64008806d0002 0x1e9a016c4e7005a 0xdac02bc3930526) (w 0x1c477807b0d16 0xab400d823b09e2 0x226c4318a410592 0x1dfc3be86e30cbe))) (q (q (w 0xcfc3c68a7f0f0e 0x17b422e81a70396 0x4a403684c1094e 0x137c00880c90002) (w 0x1f52000c019005a 0x1e3fc87e9010e 0x1b427380010a41 0x1a7c11287748003)) (q (w 0x2e401786490e12 0xdb420a847d0196 0x1adc177849706de 0x1f4278810910ee) (w 0x130400185ed0c7e 0x3c03685130032 0x1e1c36a82ab08ba 0x1df4431877f1136)))) (q (q (q (w 0x176c25380010bde 0x14cc0f0402d8022 0x191438486930eea 0x5a41a3809f0caa) (w 0xb3423e801b0672 0xb406484e11156 0x1df43c2865f1136 0x3c15587870efe)) (q (w 0x117400880010bde 0xc25385ed0bb6 0x22ba000c0190982 0x1104288400f8202) (w 0x23f2008c9a9125e 0x5bc3ba40199196 0xb3418e86550a66 0x102016c47d059e))) (q (q (w 0x1ec2017c2110112 0x5641324041929e 0xadc44c87dc80db 0x3c43da880f01f6) (w 0x3ec3df407d915e 0x22640b280818fca 0x2260788815056e 0x11ec44d877f14fd)) (q (w 0x18fc4578089015e 0x1425385db08ba 0x272c40940898002 0x4dc476801302f2) (w 0x6d4316850508fa 0x1f6426f84d5017a 0x206407d860f0366 0x124401885db0f62))))))) (q (q (q (q (q (q (w 0x4e22e85ed094e 0x6444c888f0101 0x226c4318013056e 0x1dfc3be80f10d0a) (w 0x18fc53f88af0f0e 0x190c000807d0112 0x3ec0ae4005800a 0x143d788af00fb)) (q (w 0x6ca002c6430002 0x117440c80131362 0x1ec440784a70bb6 0x1a1445781ed0c7e) (w 0x218c3bf889b0f0e 0x1eba009ca7f0efa 0x14457801300fa 0x1eea002c6430002))) (q (q (w 0x4002800f801e 0x34282806c800b 0x17c03380f112ee 0x28da009c0f1028a) (w 0x94c3e083eb0a0a 0x3c40a280430026 0x1fe444789808027 0x1522021c0030fd2)) (q (w 0x1f64b5806d8b02 0x22e440a8165131d 0x85400640818006 0x38440a82b705fa) (w 0x22e4021808101a2 0x10e45780f10006 0x1f5428281c30479 0x1f6c48287de8103)))) (q (q (q (w 0x25ac036884a8113 0x266c41281eb0786 0x70c041406d872a 0x1f44cc40838a0a) (w 0x1f6c04483c303d6 0x52c036808308ba 0x2bc1ca8081061e 0x218c23d84770922)) (q (w 0x29fc3bf877d1136 0x3c402182e10212 0x176c22e883d115e 0x18fc00184a70bda) (w 0x201c0008643000a 0x1431f804280fb 0x2dc00940438002 0x1b40c4847d0782))) (q (q (w 0x129c2ed845d0296 0xc0788081061e 0x32009c9930386 0x4c06880e114ce) (w 0x3c4040830f1326 0x1fc0b340138006 0x1f6c26f84d50782 0x11740a580830f82)) (q (w 0x22dc18784a70bb6 0x17c017406d8c1e 0x3c4006897711da 0x223403680d101c2) (w 0x12441df80810026 0x42c44d88630e02 0x1e140788109020a 0x29fc457877f0efa))))) (q (q (q (q (w 0x117441e804305c2 0x18fc00184a70bda 0x1f40008643000a 0x6c0bf4005900e) (w 0x11f423d82cf005a 0xcf40ed82ca8027 0x10e06a88ae805f 0x1b64cd876d1095)) (q (w 0x432180430f75 0x1f612b821c8087 0x3e000800f0085 0x22342b2821311ed) (w 0x21e2021c5810a5a 0x2a943e7407f95ee 0x1f2400683c3057a 0x514033898f00fe))) (q (q (w 0x20541848ad50032 0xc3fa827315ba 0x20606480af01e2 0x1f0c03ec50500f9) (w 0x1f6a041c7f90faa 0x23dc4d7408980fa 0x1ae41b188f48117 0x9b4045408f8412)) (q (w 0x10c3ef802f011e 0xf0c155807d0fc2 0x1b542ed898f0112 0x19441df87870cbe) (w 0xc406586490d3e 0x18fc0418add0172 0x2c405780f10006 0x218c24880810212)))) (q (q (q (w 0x17b42538a7f0efa 0x445781d908ba 0x3c32180050192 0x1f600280c90fa2) (w 0x1ec35c818700ad 0x6c328864b02fe 0xab41648ac500e6 0x290419f84d5055e)) (q (w 0x4a40d381cb04e6 0xc43c3865f0dc6 0x226c22e847d08f6 0x176c2538a7f0efe) (w 0x2064451805a80af 0x13dc184818c80b7 0x1c42908a73029a 0x2b14199805b0306))) (q (q (w 0x209202dc0f10252 0x1ee0948ae31552 0x1c94040c4f70815 0x582041cadb0a42) (w 0xd5c13484f7019e 0xdd443c803300fe 0x40c00982a905f6 0x6423e805b030a)) (q (w 0x1ec041880b0612 0x1f24078845d08f6 0x1b440c40138106 0x16e5238ac48067) (w 0x10e48580431025 0xbec036c71d1585 0x1f1a03dc60f0612 0x1dd4154807b0086)))))) (q (q (q (q (q (w 0x16c08186510dae 0xe7435b84c30066 0xf7c1e183c10736 0xefc07881290026) (w 0x11f423d84150062 0x2a94410401388ba 0x1c1c40583c70612 0x1cc00d864b0106)) (q (w 0x135415482af0592 0x9e40098a41067e 0x197c078800300ae 0x124431f80310f0e) (w 0x22bc2f6877d10c6 0x190c0ec800f0002 0x1f423e847b082a 0x29fc3bf889b08ba))) (q (q (w 0x3e2ed84a7000a 0xb400d833d15d1 0xaac08288ab059a 0x1f423d847d001e) (w 0x218c24880310c7e 0x1dfc3be865f1136 0x1453f88af0f0e 0x129c2f685db08ba)) (q (w 0x2a92000c0010006 0x85403a4003856e 0x3e1ce8b06800b 0x4e05a80c10ca9) (w 0x1ee2016c0711105 0x1bf41f3403181f6 0x1f0405e87aa8067 0x15e20a86b68087)))) (q (q (q (w 0x3202dc1e70a8d 0x21b2039c10f0226 0x1d622e847d1242 0x24a203dca270335) (w 0xec482407d836a 0x1d44022403b88ba 0x1b3c369889b0d06 0x2262ce824680ff)) (q (w 0x24ba045c547048d 0x25a4045408f8506 0x8dc13f88ed05ae 0x7ac038858b0466) (w 0x100c10286548117 0x1d3a04ac5f510aa 0x282429b84e7154e 0x1dec31484050b26))) (q (q (w 0x17943aa853a8137 0x2c62f288c4813f 0x1d205bcb110e4d 0x83203ac0bd036a) (w 0xf1c26a886510c6 0x2bac49289290cfa 0x17d422e81b510da 0x79412340c78202)) (q (w 0x33616c82df0572 0x2c61d0841b0161 0x66a068c5e5153d 0x114c3bd40d58df6) (w 0x376000884c81b7 0x188432b40e195a2 0x298442140f38e3e 0x386070880681eb))))) (q (q (q (q (w 0x14a401d80f314b1 0x1d7458a82ec81e7 0x296439387230daa 0x16342fd40f78bea) (w 0xd842d180f68207 0x17ea07bc9a911ca 0x226c3d141058b12 0x117452c86dd0e3e)) (q (w 0x14a41cd84a50bd2 0x11f4162853a820f 0x17a444d885d0e06 0x1a0c4668044821b) (w 0x11636186c910c6 0xabc528410f90be 0x43e080810e8223 0x23fc089c8c11481))) (q (q (w 0x187c29b41178556 0x14a41cd81070076 0x296438f885d0bd2 0x44c4c5403b88ba) (w 0x44e2f48a38820f 0x217c089839b0089 0x17d406185e908ba 0x4c2022c1010556)) (q (w 0x19fc3f0812b835a 0xd040618b270076 0x6b45268a588267 0x117409987df01ea) (w 0x1d6c4c240f58186 0x1f7c3f081f7164e 0x4ce07880fb05fa 0x16ec418839b0225)))) (q (q (q (w 0x1174245813301ea 0x3d61a0830b0186 0xb341d182af0c31 0x22f43c188630806) (w 0x19f426e84d309e2 0x4c449486e90cfe 0x208407d81ad0be2 0xd0407a87db103e)) (q (w 0x38406185e908ba 0x3ec0d689dc81eb 0x4ee2c48ad88267 0x204a0a2c5851091) (w 0x3720a5c5f10bea 0x1d320aac7bb14b6 0xea0abc87b11f2 0x3d4424889901e2))) (q (q (w 0xe6c08982a90616 0x3841a080c3108a 0x222409d8a9508ba 0x208c0aa80dd0616) (w 0xee06e830b1112 0xec2f8814515b1 0x40c411403b81ba 0x44e2828a5e81eb)) (q (w 0x3841a080451029 0x30c2f4810e808b 0x37402280f4821f 0x4ee2828a6a808b) (w 0xee0aa803b0089 0x21a2022c30b1529 0x213a0a2c1ad06d2 0x190440e403b8076)))))))) (q (q (q (q (q (q (q (w 0x57608287b682ab 0x270a0b0c4ed15f9 0x222441141638792 0x59601d84a501ba) (w 0x1eca0b3c43d1411 0x5a618a81038206 0x3740b284a50952 0x23e442d403b8076)) (q (w 0x59608484ed0e9a 0x68a0b7c59b0815 0x11f423d84970036 0x226c3a88a41059e) (w 0xbb436786d3117a 0x6e15585e908ba 0x5fe14f829d048d 0x11ea0c1c76f10b5))) (q (q (w 0xbb20c3c47d00ae 0xd8c03b4189870a 0x16ac1bf892e80ef 0x13bc1b4801a831b) (w 0x1674450401b8bea 0xeb40a886288323 0x10bc02b41518b36 0x1c9c32f885e8343)) (q (w 0x2bac57c81830706 0x40415585f50186 0x29043628aae8347 0x217a0d4c2ab036a) (w 0xd9c45e86bb067a 0x24a433f84d106c6 0x6ec51a84eb10d2 0x19fc02b89f88367)))) (q (q (q (w 0x17fa02bc1311252 0x2a8c40941b78616 0x73e2c285fa837b 0x2174086860501a1) (w 0x4ae07d812a821b 0x74606e81b71029 0x74e52d81cf0f71 0x1d6c38c8acb0ec5)) (q (w 0x14a41cd810d0e3e 0x77e1e185f508ba 0x3720b4c1690bfd 0x298442241d383a6) (w 0x74c0ef815d062a 0x374070803b03a2 0x2b40ac847082bb 0x3740ae8168815b))) (q (q (w 0x17a422e81b281bb 0x4040d180c30bea 0x65c0d0819a82b3 0x226c3a8847d08f6) (w 0xd8458486cf0da6 0x6a427381591352 0x74406e80c30346 0x186c07085e908ba)) (q (w 0xe6c086403b8076 0x235c12740dd8a52 0x436481849481c3 0x17a40eb839b1185) (w 0x204c448880a82b3 0x202c2c3881082bb 0x1d3c35780e082d3 0x14a40eb85390eae))))) (q (q (q (q (w 0x11044d440e18556 0x1620cbc60f0c6a 0x26a42d184e71126 0xf0c2f8860f0c6a) (w 0x5642e188c680b3 0x2de05b885a82b3 0x17a40eb839b02b1 0x25642db810c82b3)) (q (w 0x43622e810103fe 0x1c5c32f87530e5d 0x2743a441a18e36 0xb24468872e813b) (w 0x23b40c889968347 0x1c520c8c9a906fe 0xa1c2d741a98be2 0x7464b987f48367))) (q (q (w 0xbba0e9c5ab0ac5 0x77e2db85b3159e 0x11ec38d8aef0e25 0x1b1416441df83be) (w 0x1a0c466809283c3 0x1b0c364886510c6 0x15e40ac409390be 0x24e061809283cb)) (q (w 0x74a0f4c5350591 0x23ca0e9c247121e 0x15b409641eb875a 0x164c0f6c753025b) (w 0x7de16486290d8e 0x2caa101c5e903ae 0xb342e182af055a 0x27c2e182ca840b)))) (q (q (q (w 0x195438d84d10cbe 0x1bf41f280490c9a 0x15e40eb839b0e82 0x2e406585e908ba) (w 0x27e22e857902b2 0x208a0acc1bd0f71 0x2a8c40a41bd9122 0x23da105c7bb0413)) (q (w 0x2044106cab90b56 0xb3416482ab03ae 0x2122108c33306ae 0x2234199860f0406) (w 0x8960de8845042b 0x14440ce819902f9 0x3820bec92f11ca 0x82c307856d1306))) (q (q (w 0x32c06185e91092 0x67611281bd0333 0xa3407380ad033d 0x28240be87df0c62) (w 0x101c21282ab02ca 0x18a43bd8811080a 0x20e4137860f1546 0x2bc2458473033a)) (q (w 0x2b611281bd0a5e 0x22341ab820d1029 0x5f61ab820c82cb 0x20c20cec60f0c5a) (w 0x17d42458165042a 0x594061820a82cb 0x1f42056c0ad0bea 0x197c0eb82c9067e)))))) (q (q (q (q (q (w 0x1f420b2c8450e36 0x11740b2883d11fe 0x2b605681f9015a 0x1f6c405886510ed) (w 0x16ac55c86c3128e 0x8741ab82111492 0x80a0b2c891111a 0x67e307888d0666)) (q (w 0x216c3f081c70061 0x139c28288630e4a 0x80c50486c31042 0x1dec19984050592) (w 0x17a40b2860f111a 0x4cc3f0403183ae 0xb3c0ac80870d92 0x16ec2fa85f10296))) (q (q (w 0x17a40b281d70062 0x139c57e87b68063 0x10143928a09038e 0x183c089877b0fbe) (w 0x594018881f1062 0xc605685e90916 0x2b0c099c5af125d 0x22343bd8aff080a)) (q (w 0xc601881bd0c1e 0x566314896d0ef5 0x22443d9860f038e 0x71c0cc87bc82cb) (w 0x17ec3bd85910e4a 0xc406181650c1e 0xc406487d1015a 0x2b60e1813a8063)))) (q (q (q (w 0x4ee22785030a3d 0x5c2018c0310fe9 0x208a0b2c4e709da 0x184c04441719462) (w 0x143c0d9892e8113 0x27241be88970afa 0x45618681150bf6 0x18a2018c1710061)) (q (w 0x20429041718b36 0x71c0b881998876 0x61e44d81868367 0x201a0fcc1bb15d5) (w 0x23e424a40318062 0x26a41458ac28407 0x846273820d91ca 0xe7431683330409))) (q (q (w 0x226c3ae816d08fa 0x1c9c38f87230cbe 0x17c42b983c310a6 0x21143078a531092) (w 0x5b622e81e50bd2 0x21144468333013d 0xd84586409f94a6 0x8162b985f100b2)) (q (w 0x12fc2ab8201001d 0x2ae422480110b46 0x23dc1ab851b06f6 0x4543f1888d0362) (w 0x112c23a8205102a 0x1bfc3ae8745108a 0x218c36a889b01ba 0x214c393871f0e46))))) (q (q (q (q (w 0x21242f885730786 0x122c01f87d1013e 0x32428985e908ba 0x63447b400f8172) (w 0x3e007816c813f 0x265c3e883571119 0x26a440a837f022e 0x139c22e81650fc6)) (q (w 0x18b2007c00f09da 0x3c3fa409f813e 0x2e65298844801f 0x56206ec45d03ca) (w 0xfc3e881c714a6 0x20f430780dd0192 0x71c29340dd801e 0x18b4044862e822b))) (q (q (w 0x2bf43dd408991ee 0x20540378aa309ce 0x292419987e306be 0x211410e862d0be2) (w 0x183c2f4883d1092 0x5962c885fa822f 0x44c21d80810f21 0x18b41a78aa3038e)) (q (w 0x45a040c60f02e2 0x4ca08bc45d03ca 0x183c5614133832e 0x2bfc446416d8266) (w 0xca41ac416d82da 0x45e08b816c8363 0x20f401f808102c9 0x23920b2c11707be)))) (q (q (q (w 0x1f0428288dd02ce 0xf0c3e382ab02ae 0x8fc3e587cf1546 0x183c08b80c902ca) (w 0x8b2007c00f01ba 0x3c3fa40dd89ce 0x45e0b58628801f 0x3e018800f100d)) (q (w 0x16a44374031909a 0xc0c00141578a02 0x5962b684d68007 0x6ba0b3c5f51541) (w 0x190c5a4416d8bea 0x7962ee8a74835f 0x2c32100c5f10ec5 0x179459742058be6))) (q (q (w 0xbe2f3802e842b 0x2bb2045c30f0115 0x12a457542258952 0x28e2fa80a28453) (w 0xcc2115c4b9164d 0x3e40a24237896a 0x51625486e881f3 0x2bf211dc5e5118d)) (q (w 0x17944eb423d8952 0x3862b680e08493 0x93a0c1c5f50305 0x150c272424b83ae) (w 0x8062b58200849f 0x3a070c5e701c1 0x374112425193e6 0x223206ec60f036a))))))) (q (q (q (q (q (q (w 0x22443f5422591da 0x95e02a876a84a7 0x20543dd80dd0fa1 0x96e189860f116e) (w 0x1f0a12fc39b12b9 0xc4c3d64265916e 0x3c128825a84df 0x20ec10881f884b7)) (q (w 0x219417842718c1e 0x9d6273867d1352 0x9e608081f9146a 0x11740868acb03bd) (w 0x31a086c1ff0202 0x22dc3e580750746 0x14a42b6810d0162 0x9e4307845d0bca))) (q (q (w 0x6443c840b183fe 0x6d411484e7018f 0x18b445b834d0f96 0x7fc13c80b11072) (w 0x2c6307814b04e2 0x8a4086c4e70315 0x208459c8a31036a 0x2a1c11441df8c36)) (q (w 0x183c0c584e70ef6 0x8a427387908317 0x1f2447681b51492 0x22dc446834d0316) (w 0x9d411442718c1e 0x28c43e481b510da 0x22dc0ef81ff04e2 0x205430781010162)))) (q (q (q (w 0xe8c04a40b18f76 0x1fc4068824902da 0x219443188d706c2 0x26a40c8889b10ba) (w 0x153c2a6867f0cfa 0x139c27489250faa 0x6ec0b08279146a 0x404307845d03f2)) (q (w 0x1fbc518818a812b 0x1fcc3f487ad012a 0x9440a580b10fd6 0x3c189800f04b6) (w 0x40410880b6812b 0x2054307814b00aa 0x2de18987b88163 0x34622e846104bd))) (q (q (w 0x2234476837f0fc5 0x1641b082f30212 0x7fc2b983c308ba 0xc4c3db4059816e) (w 0x5b6282819082c3 0x1eaa0c5c3691615 0x62c18987b502da 0x15cc068805902c2)) (q (w 0x2c405b81ff0786 0x99202cc45d102a 0x9bc3078925036a 0x1643f987e90786) (w 0x3c12d8251012a 0x2560e18a1680b3 0x2b0a058c5731091 0x159c01d40b786fe))))) (q (q (q (q (w 0x16602c803b8bf6 0x1b1a055c4070155 0xccc0fb40d183da 0x62e30781d7111a) (w 0x1eb43d988910f72 0x1294245847306b6 0x5720c8c5e50952 0x2a8c3f487fb0316)) (q (w 0x62e523835e82bb 0x201c2f2819f0faa 0x224430780ad1092 0x1f6a0cfc5e502ba) (w 0x1b0c432874d14d2 0x1ff40eb82ab059e 0x6440ae819f0fd6 0x17ea0aec4a50bca))) (q (q (w 0x17a40c541918f7a 0x161c05688050fbe 0x8120c5c60f1122 0x1f6c432895b06c2) (w 0xcfc520835f0d86 0x20452987c91042 0x1ff440f85e90556 0x5a4307818b0fd6)) (q (w 0x5740c88aa30bf6 0x128c25484a5107a 0x1aac125415d80b2 0x12342aa416991ae) (w 0x17c4367875b05d2 0x16425487ba8317 0x58e0b1855480b3 0x5760ae831300b1)))) (q (q (q (w 0x40e25484a50205 0x21340ae8a5b00b1 0xda4084818280b3 0x27d42aa415d8556) (w 0x67e330867c8307 0x17d403d85c3124d 0x2f43e8407b8202 0x16446487bb03bf)) (q (w 0xc418984a30062 0x63a018c84d0946 0xc441e418f8212 0x7b648b87b28063) (w 0x7de3d680bd0f85 0x7e60ff857312e9 0x1d441538acb0929 0x17d436886d30eba))) (q (q (w 0xd844ad80428423 0x7fc10882e9125a 0x2f408087cd0f9e 0x1eec108c60f08ba) (w 0x92630788b71122 0x77e30788b703bd 0x14140218369031d 0x584042823909ce)) (q (w 0x22dc160861b03be 0x26a042c5f50c1e 0x15e41cd85290786 0x8440b087b90bca) (w 0x17d412481ed010a 0xc4c0fb81f30082 0x21630788b708ba 0x15f42ae85ab0449)))))) (q (q (q (q (q (w 0x2f43dc409b8a5a 0x4240fc809b1672 0x7b40b6804306d2 0x117430d81f70082) (w 0x214518860f116e 0x16400789f30626 0x3243fe400f8062 0x5ac08a40418f92)) (q (w 0x10e30786290f76 0x2bfc09983290701 0x2244056888d010b 0x10c11f80411546) (w 0x129425480310c1e 0x1eea021c059001e 0x3c25480430626 0x28c404080408087))) (q (q (w 0x12a401880590322 0x10c298800f094a 0xc4c29881908063 0x12a425280430062) (w 0xec007c84d001e 0x3c52d800f0206 0xc647680cc801f 0x23a007c00f1099)) (q (w 0x1fd201dc2351176 0x15ec3fa40418ae2 0x102c27b806e8087 0x206321800e80b3) (w 0x8b2047c4f90a41 0x20441e840b09ee 0x14b40f5860f07a2 0x159c02180411092)))) (q (q (q (w 0x26e007800103a2 0x24c1c2838f10d1 0xcfc0f4847c8127 0x19fc02b88bd1136) (w 0x117407d812b035a 0x2b603f818880af 0x33647689bf048d 0x15a081c8b51089)) (q (w 0x1f8c11e84f109de 0x176c00085ed094e 0x20f430d8087108a 0x15e00787bb0102) (w 0xadc17c860f00d9 0x85c02b88070606 0x3c00081030136 0x129c049880680af))) (q (q (w 0x2cf2036c1010bda 0x2054036800f01ba 0x1eec04d822100ae 0x15e00780010206) (w 0x30c05e8b3d100d 0x15e00787bb00ae 0x72c28e82811351 0x190c41e894507f6)) (q (w 0x9640fa8023004e 0x1c42b38a9d046a 0xc2408182170aea 0x26c007800100ae) (w 0xc452874a8047 0x4081809b0046 0x61a001c057001e 0x13c427786cf067e))))) (q (q (q (q (w 0x1f8c3cd815d06be 0x201c321883d14d2 0x176c2f6845d0c36 0x129c001881500ae) (w 0xb43f14023801e 0x9e2ba80f10212 0x11f41ca80db07f5 0x218c0868494805b)) (q (w 0x9c307802d0e26 0x8c1878081107a 0x17b422e8003102a 0x1c42b384a70bb6) (w 0x3c000857500ae 0xaec0e940038136 0x85c46582f90ba2 0xc24119823504b2))) (q (q (w 0x1c40818567042e 0x3a011c0010aea 0x26240ae402783b2 0x29a43e887e3038e) (w 0x3240118815004e 0x3c04d84a7100e 0x8ca011c00300ae 0xc412282130076)) (q (w 0xc0578023061e 0x15d4081805700e2 0x26c00780010ace 0x16405583008007) (w 0x10fc46582bb0cb2 0x2b9410b805b03a6 0x183c170852d0eda 0x16401581968047)))) (q (q (q (w 0x208c30782e102a2 0x26c00180230ade 0x424584730ace 0x256a015c027001e) (w 0xcfc1af87e306ee 0x91404487d10192 0x176c296805b03a6 0xc04d80010ace)) (q (w 0x2054403860f004e 0x2b2016c02b001e 0xc6155810f0202 0x25401dc08f0815) (w 0x6c0ae40578386 0x1eec02b89770fc6 0x17b430d81510062 0xc29885670bb6))) (q (q (w 0x205440380270a26 0xb42b788230056 0x6e00784a70002 0x32401f81b30fa1) (w 0x9c30788070036 0xc3c3dd401b8006 0x74c03a834d05ae 0x8c02d8395102a)) (q (w 0x11cc245852d0436 0x26c00085670bb6 0x76400d8b3d0006 0x2882011c00f094e) (w 0xf1c20a84c1125a 0x249403f89290a9a 0x205408080750452 0x1eec05e81b50056))))))))) (q (q (q (q (q (q (q (q (w 0x15bc42488230116 0x6c3218b3d0046 0x176c04d80030a62 0x3c25385ed0002) (w 0x21740d1400188ba 0xea001c1d7117a 0x149c21d87d5151e 0x27a007c1a7035a)) (q (w 0x94c3fb401b8c1e 0x183c3bc88788047 0x174c4c88af4804f 0x10741dd402b8b9a) (w 0x183c282822c805b 0xee2f38af28063 0x102a02bc585062d 0x11a4488405b876a))) (q (q (w 0x23a4411406d8c22 0x1fe53b878880eb 0x1442040c1011261 0xd62043c405080e) (w 0x38c0064089865a 0x2524592408b81a6 0x1ffc164408f83ae 0x237c16440938e82)) (q (w 0xaac5924095845e 0x27e256884c8137 0x1fd2055c4ab037a 0x36e3dd80ad948a) (w 0x1aac0c5838911f5 0x14a40ff86c7117a 0x40e057878881bb 0x161c42280dd0076)))) (q (q (q (w 0x21242fd82ab0ace 0x2ac25780db0416 0x2ae2558823013e 0x1eec06dc93f0bfd) (w 0x12bc055809f01bb 0x2ae2348480813f 0x1d7401d80c50495 0x1b3c36888bd0d56)) (q (w 0x76c4d540c58556 0x7fc5168aba8213 0xb32086c2ab0ae2 0x218c24a88730b6a) (w 0x4c433f867d117a 0x436080810c821f 0x1df436a88631579 0x15dc2f685f90f0e))) (q (q (w 0x150405541158bb2 0x35c15f41518bf6 0x175424380850656 0x17f429f85410afa) (w 0x183c3168879062e 0x27ac0a8887882bb 0x183c4d480870ef6 0x4624585130022)) (q (w 0x37c3bd85410911 0xca43c88359010e 0x183c01388790c5a 0x144c24585fb1546) (w 0x28220a8c01113d6 0x1014043879102fa 0x586194860f0a26 0x116c2fa82031611))))) (q (q (q (q (w 0xd84276815d102a 0x1f8c0a887bb01f6 0x18b40d881610ef6 0x27ac04f8011004e) (w 0x9c465860f0916 0x16ec45f41518022 0x24cc087c10f0262 0x4143bd415d8666)) (q (w 0x9c31681b102c2 0x27ac008860f0916 0xafa008c80702a2 0x2962ea8487014a) (w 0x1ce41f1897f045d 0x1aac3a9849103ae 0xb3436186c710c6 0x208c15585f50bce))) (q (q (w 0x4cc15088910132 0x37c0a1814115fe 0x159c40a845b015e 0x2a8c24084890fea) (w 0x164c01385fb0bfe 0x108c08b862d0666 0x21e4307877b084a 0x26a4273809f108a)) (q (w 0x6ec0ae409993d6 0x2de30780b6820b 0x1b2434189fd026d 0x24cc09982c91122) (w 0x18b41998aff0376 0x166c42281d70c1e 0x65c4d485090816 0x27ac0088879016e)))) (q (q (q (w 0x39c5554143813e 0xa9c05782a9102a 0x197c46b82c90596 0xa1c09687570e9e) (w 0x50c00d82231092 0x2642f387bb03ae 0x183c31683330b26 0x2114212892f0b46)) (q (w 0x26a4284840b0b36 0x1fd443c80b7032e 0x40408240998022 0x2bfc0998045102a) (w 0x1164d484e7100e 0xc8c05980bf0211 0x1c0c58482cd0596 0x1c9c38f86d50cbe))) (q (q (w 0xaac080845b092a 0x201c2f38815014a 0x32052c5290be2 0x1449e80e701d2) (w 0x9b4052830b0032 0xd3c11188490a5e 0x296c3dd80450036 0x166c21288450132)) (q (w 0x139c284840b0846 0xccc05b89a9032e 0x183c01388790c5a 0x27c4f58011100e) (w 0x197c0a9803a800b 0x38409687570d5e 0xaac2f3856d03ae 0x136c592401183fe)))))) (q (q (q (q (q (w 0x2c9200cc2ab0022 0x1b5432f8205070a 0x78409b401b8556 0x26619f80bb008b) (w 0x60a052c91d07d1 0x2ce49382ef0b82 0x2cc27385c501ed 0x17d40ff865b0ae6)) (q (w 0x171405940e18786 0x27d4153407b80f6 0x23941b085a305d2 0x4c2073c1ff1352) (w 0x139c232867d0206 0x7fc080884501ce 0x17ec2c3809f0376 0x27ac04f80e11046))) (q (q (w 0xc4c3dd87f50202 0x1dea04fc00513d6 0x16ac3c88a23010e 0x18b4066834d031a) (w 0xb8404f8849004e 0x27ac30785130916 0x144f589ff000a 0x1600289eb15a2)) (q (w 0xb22043c5cb0901 0x154560409f9496 0x39e0ff898481c3 0x3a625a84b10f65) (w 0x2c8207bc0fb021d 0x40403d4105945e 0x140ec883e80f7 0x1fd404788448213)))) (q (q (q (w 0x1e1c3bf865f10ba 0x23e0e885dd0bf2 0x271a0a1c67b0f11 0x7fc07389cf02ce) (w 0x2cc43c386d50202 0x17642fc877d11ae 0x168c3c041518bda 0x20540d78ab91582)) (q (w 0x14a42b4853702a2 0x21743c386850002 0x17e43be88d70efe 0x4520a8c5ed0bb2) (w 0x139c07d881506c2 0x5e43f18ab90c6a 0x54442480310b56 0x2cf40a187bb036a))) (q (q (w 0x201c3fa8845019a 0x10340e880270002 0xccc047860f0ef6 0x42443c8593111a) (w 0x3943c440318bda 0xfcc1ec800c811f 0x1eec41180e3027e 0x2bfc0d8813308d6)) (q (w 0x23c3dd40cd82f6 0x149c3c48481019a 0x108c01884b50962 0x21e4307877b022e) (w 0xc60848027111a 0x2a244438a6f0111 0x1ea044c88d08d2 0x2124066c1ff0786))))) (q (q (q (q (w 0x1eec411824702f2 0x13dc2f687f500b2 0xcb407480430816 0x11a454480891456) (w 0x9c018859b0816 0x10e0848879111a 0x212440384b50219 0x17b43fa87bb00de)) (q (w 0x21bc44381b081cb 0x147c0e3843d1516 0x28aa086c5010876 0x1ec2d6896310de) (w 0x12d402081ff11da 0x1eec037884901ca 0x78c2f6848b0fea 0x2234013810d0a02))) (q (q (w 0xc601880430212 0x8c2020c56f1045 0x7d404282190546 0x340e5814115fe) (w 0x37c07180d3027e 0x223446e87890a4e 0xbec3078117004e 0x37c09c81410362)) (q (w 0x23c01587890a4e 0x183c08b8027111a 0x116c56489a88057 0xd84021c0af090e) (w 0x12d42f68b0903ca 0x1e1c32f86d50202 0x17e4403877d10c6 0x223419985ed1296)))) (q (q (q (w 0x21e4307877b0846 0xc401587bb096a 0x40c4e7407b8212 0x21143e885d9036a) (w 0x93c08084b50bda 0xc401587bb00f6 0x10c11b407b8212 0x20540d788cb01f6)) (q (w 0x183c3bd8423004e 0x1df4431807b10f2 0x12d42f6894b0bf2 0x424018802b0f76) (w 0x205418187208057 0x2234018807b0056 0x13dc03687908057 0x22342348a89065a))) (q (q (w 0xa61b080288087 0x4043be80a3129a 0x16c401481a880db 0x1c9c39186d50eba) (w 0x17e42d985b50336 0x208c424896300da 0xa608085ed0916 0xb8402183590302)) (q (w 0x2234544832d09ee 0x11a451580e90f76 0xac2cd840b0112 0x164084802710f2) (w 0x42443c802b0b36 0x12d40f180288087 0x9c446810d0f76 0x42402185011522))))))) (q (q (q (q (q (q (w 0xac021850100de 0x1ac46940298212 0x108c1fd899d00c6 0x183c3bd8575022e) (w 0x102015c56710f2 0x74a021c1e31522 0x28ac020852d065a 0x10c20584691512)) (q (w 0x159c015859b0eee 0x21e444680270052 0xa642681090062 0xae55f867d1581) (w 0x6e00d876101cd 0x262018c0051079 0x562020c1b503ae 0x1e242ff81410c1e))) (q (q (w 0x1662e581048087 0x18bc316891f010d 0x1eea031c2d301da 0x1ae01480310086) (w 0x3ec4d484e7021d 0x9c00388cb08fe 0x8c00784b30c1e 0xa401885f70c36)) (q (w 0x1e74117400785c2 0x74046400f92fe 0x2bfc07782a10012 0x101429381c50392) (w 0x1dec08b8267084a 0x172c235862d0c52 0x3a00ec789133a 0x1c0eb80030d52)))) (q (q (q (w 0x2bc00e88070252 0x4a418b85910f12 0xc42ff85fb00d6 0x18c3c440038052) (w 0xe01485ff0006 0x67408b81cd0a4d 0xb8412a81850c1e 0x10c0318317003a)) (q (w 0x1400185910f12 0xa401885ff0bf6 0x45c54780588007 0x14140bd8084800b) (w 0x1428f8527111a 0x6dc18885850f12 0xc42ff85fb0006 0x263405540038052))) (q (q (w 0x5bc54640058c22 0x10f4472400780b6 0x1400385010a3e 0xa401880030bf6) (w 0x1605888228007 0xe01481c10005 0x149c3bd83ed010d 0x2bfc09940078e4a)) (q (w 0x2234013817b0362 0x1e242fd80071122 0x3e01480310006 0x4ec22180970399) (w 0x974134851f0816 0x12042cf83ed07de 0x18b42e58611113e 0x3c12782d30c5e))))) (q (q (q (q (w 0x17fc2fd80070282 0xa401880030f12 0x20ac01480031462 0x14040f140038002) (w 0x12cc2fa80cc800f 0x11ac030400f8ae6 0x1cc1d88483028e 0x162c1fd401d8762)) (q (w 0x1da2011c3af00e2 0x8044c286b304ee 0xa62c588e0804f 0x2ad2018c0e31485) (w 0x1a9c1034043816e 0x16643188d70786 0x8ea031c4fd0935 0x15e41cd86cb0b8a))) (q (q (w 0x119c24d406b83ae 0x1be471847a80db 0x1c625b80c30261 0xc624480310901) (w 0x2a4196817702bd 0x236454d862d0326 0x20d2039c5210c22 0x14840c980031536)) (q (w 0x1ec02184ce80f7 0x1cc41a40438c22 0x734290407b8002 0x209a043c51f08ae) (w 0xcb40ba40898006 0x18442348483099e 0x1844039862d0112 0x10e03d80430a42)))) (q (q (q (w 0x1ce0dc81ad0f3d 0x274a03dc3cf0935 0x267c01d408d8736 0x1ee27d807a811f) (w 0x160c5788a030019 0x26627d844f079e 0x102a051c4fb1429 0x13d402140a98872)) (q (w 0x2de00481268163 0xe6452c84c7004d 0x10b442e886311ae 0x4d4052867f0cfa) (w 0x15ac29484b30932 0x220452c40278786 0x19fc33e88bd10c6 0x33625980bb150a))) (q (q (w 0x38e03585c104bd 0x282a072c4fd11c9 0x30c07140e789fa 0x1b0c0b486c681c7) (w 0x191c0cd40e98556 0x38e25c80e281df 0x2c3a081c4fd1285 0x248412f410980aa)) (q (w 0x436252845d04ae 0xf2087c4fb0079 0x2b5c475411589ea 0x1174077885e8263) (w 0x30c07b40ef8952 0x17c402c40f78952 0x2ca023c04d008e 0x1362fa81ff0786)))))) (q (q (q (q (q (w 0x16621f84410941 0x2812059c5290d95 0x103c1d4413988d6 0x2ce0eb80b28277) (w 0x11f419985c11375 0x17a444d885d1646 0x50627a8a9a827f 0x21da0a1c0df0911)) (q (w 0x7c469414786d2 0x50c50d814f0906 0x15644b8401f838e 0x13f431b863305ea) (w 0x284417a8638829f 0x172c538897d00c6 0x17fc27e8891029e 0xbd402c85ae829f))) (q (q (w 0x654292415186f6 0x48e091894282a7 0x24ac07e81fd033d 0xf7207ec5b90b8a) (w 0x21820acca071526 0x57621e843910de 0x1820afc45714ad 0xf6c24f406180d2)) (q (w 0x250c050800c80d3 0x94267416194ba 0x185450440258902 0x5ae307820c82d3) (w 0x49a0b6c1611161 0x13f424d897108de 0x86010842682df 0x340f789350019)))) (q (q (q (w 0x1fd4070882282eb 0x13f40b540e1906a 0x2b34307811e82ef 0x263c426411f81ca) (w 0x20b4000883682f3 0x5f60a785fa82f7 0x10a091c4ff0245 0x11b408a404389ee)) (q (w 0x576285815c822b 0x422046c5e50119 0x15b405941098972 0x35625980d48167) (w 0x11a026c5730099 0x214121404780aa 0x4fe061813e810b 0x6062fb800102f1))) (q (q (w 0xf203ec10100f9 0xc4454a403d89fa 0x126c22983dc8307 0x172c202851f14e2) (w 0xfa409d83e6830b 0x61e0ae85248277 0x97a0c4cab70a3d 0xaa0c6c45d094a)) (q (w 0xae1b480550966 0x63e02781b91245 0x117452c88710211 0x2c7c2e688988213) (w 0x1c6c2e1891a8323 0x30c0eb80e300d6 0x27cc403406b8972 0x64e1d180e881c7))))) (q (q (q (q (w 0x268a0cbc3d307f1 0x170407e842b042a 0x1bfc12f88db1152 0x1a0426f889b10ba) (w 0x6d409b89a50cfe 0x3f602a839b0af2 0x66e26984dd0e1d 0x5a20cec3b70911)) (q (w 0x43c20541698812 0x1a4006410f822a 0x1a608c8068822b 0xaac01d81930165) (w 0x4ba0c9c0c30167 0x474006419f8356 0x1904407411d824a 0x68e22a8526824b))) (q (q (w 0x20d20d4c2c1062d 0x1eea0bec00302fa 0x201c411806b1546 0x20ac44887f5108a) (w 0x75c45e80928357 0x1f4408987e28127 0x20d4259804101c2 0x1fd402a85fb029e)) (q (w 0x2a8c3dd867f1046 0x24c42288071122 0x6ac1a0889100ea 0x2114403817d109e) (w 0x73c52989f30fea 0x7cc49b4075902a 0xc49b40e1907a 0x45608e8114829f)))) (q (q (q (w 0x2114415806b0379 0x1ae18687bb100e 0x15406b80410fa1 0x132c4118483097a) (w 0x119c4de811d022a 0x53c41a4041908a 0xc343dd806b0082 0x1fd407088070bfe)) (q (w 0x20540e78a53107a 0x245401d404180ea 0x1ae1e588068077 0x1d62f085df1051) (w 0x16542de838f0c4d 0x66c388844d0732 0x236c02483c10026 0x1bfc3a987991152))) (q (q (w 0x12e42f28717119a 0x1942009c1b90af2 0xbc03b810b002e 0xbbc0b382cb059a) (w 0xaac36a865f11ea 0x14143f140178bea 0xda4024c261005f 0x1de3dd883d0082)) (q (w 0xccc19f827314e5 0x72c4bf839281af 0x149c37080e1834e 0x35c1658117117a) (w 0x211420585e703ae 0x1c30780430fea 0x10452980db0556 0xbc0a38834800f)))))))) (q (q (q (q (q (q (w 0x1b84070852109fa 0x26c36188bd10ca 0x213c1a08041108a 0x20f403b81cf000e) (w 0x73c3fa8a530f76 0x1ce2003c7bb01b6 0x1a4006402f9496 0x119c4588a2f01a6)) (q (w 0x1a623484828087 0xba003c937000d 0xccc43c809b0b26 0x20ac2b3839b111a) (w 0x17ec06d87f51046 0x1c05c8041039e 0xc41a402f8086 0x1eec01780070087))) (q (q (w 0xf2c3f640079122 0x223449b883c805f 0x1de2ff848305a6 0x20f449b8003005d) (w 0x60c003807708ce 0x41203bc5fb0afa 0x294c03b840502ae 0x2e627e816c8137)) (q (w 0x265a06bc077106a 0x107c15281cd04d6 0xb4c2d584550842 0x21bc20580eb05aa) (w 0xb424080ab0912 0x1c094851f0a42 0x1dc04d8a530306 0x1fd40158822805b)))) (q (q (q (w 0xb427385050fc6 0x60c003804101ae 0x674205402b80ee 0xac4e080ed08d2) (w 0x17fc40388910136 0xb6017882e8057 0x3f2017c86f0905 0xf2c41e4077817a)) (q (w 0x1fd4003857d0916 0x4d204dc8070306 0x21140dd89051242 0x4427845d09b2) (w 0x20ac02a84af0202 0xb43fa883d1046 0x60c00380410136 0x15f40158891100e))) (q (q (w 0x1c6c00989ec805b 0xf14325821f120a 0x30405a80d50782 0x1174422810d0736) (w 0x15f42b38001109e 0x104080802d0a26 0x20ac00384b300aa 0x4e44888230056)) (q (w 0x111c0d389ef0fc5 0x1f4428f85210226 0x211425c839b00ee 0x159c02084fd1056) (w 0x1de00380550afa 0x20d204dc1c90345 0x2244009882300ee 0x60c3fa802d0056))))) (q (q (q (q (w 0xea009c5fb100e 0x15c2ff402b80aa 0x4a402082e10bf6 0x1e00982c1000e) (w 0x162009c09b0331 0x39c072815d02a6 0x10f428f402d89fa 0x201a01dca090c66)) (q (w 0x2adc0cb40418622 0x9424140578816 0x13dc0b440258c22 0x7743654059800e) (w 0x16c51440778746 0x142c52788608137 0xc61d780308157 0x29d205ac0eb100d))) (q (q (w 0x229c0b740c18bc6 0x141c0ac40d5839a 0xc3401b40d78812 0x29c050897c806f) (w 0x3861838806814f 0x201a06cc0d9100d 0x3b440340eb85a6 0x3f616081f081db)) (q (w 0x201a082c8ed100d 0x2a64403410b94f2 0x45643f8806821b 0xfa08bc9b3100d) (w 0x31c403403f8582 0x2161608084818f 0x201a08dc11b100d 0x5d440341358272)))) (q (q (q (w 0x8616080208273 0x352018c2c10061 0x113c051843f043a 0xb4072828b080a) (w 0x21f206acacd01ce 0x51e56680e705ea 0x51c04480011069 0x213a044c5ff000e)) (q (w 0x22406a81478086 0x1c518884f10ea 0x228404281048113 0x15c1f983bd0a82) (w 0x13f40b780090512 0x113c202802d0162 0xa2c10e80e7087e 0x163a004cacd01ca))) (q (q (w 0xfcc04b83b302fe 0x232c0e6806500f2 0x2408e809906ea 0x28c21f887d043a) (w 0x39c016828d089e 0x2b34072828b023e 0x224428807f02f6 0xb630d81788013)) (q (w 0x140454840578012 0xeac02b80590816 0x19602c818880af 0x20aa03cc1ad0fc5) (w 0x1d1c41a87e301ee 0x141427e80790c36 0x1e6071806509ce 0x1f4441580bd0289)))))) (q (q (q (q (w 0x1fe53180810296 0x20d403f85050a3d 0x1e402c8ab7000e 0x1e63dd800900ae) (w 0x1e402c8ab714f5 0x1e40d3808280f3 0x15b4027809480f3 0x211442487a703ae)) (q (w 0x1fd4061834112fe 0x1b34506407f9056 0x1f8c3d381ff009e 0x1c4bf8849102a) (w 0x38c2fd87f50ace 0x20c0e481bf00fe 0xf7c00380f500f2 0x2600480570f76))) (q (q (w 0x1e6254845d0c55 0x149455b83d502d1 0x173c242407f89fa 0xfec01c81170272) (w 0x2bc201cc13507e2 0x13d4043408189fa 0x48c51e83b10816 0x34536846700f6)) (q (w 0x1ee040846713ce 0x49c0a0893b093d 0x25bc2054081821e 0x202042c3d710fa) (w 0x1ee536807b08ce 0x28443e81410815 0x28bc006408194da 0x20403d812108ce)))) (q (q (w 0x3408c808480f7 0x1ec53683b101a6 0x213a03dc4670906 0x13f40c340018002) (w 0x22f444d806e8103 0xd8c13d406f8bd2 0xf4c0458a76810b 0xebc540806107e6)) (q (w 0x842cd8178810f 0x161c043840b0216 0x173c1d7802307f6 0x86540806108d2) (w 0x8e01885871099 0x22740f3841f0b41 0x842e783af0052 0x238046)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8322211925),(1,2072663),(2,126457259827241),(3,2040039),(4,75264044999728704959709304),(7,3800421132487614603289),(8,3984960646211910934569),(9,123705796829329),(11,1072091136596542291354658971686),(12,762647537981720837778584281129),(13,31133566489232894025179177),(14,7859218286896972243092),(15,8301994201055535243412),(16,8449568168492041576601),(17,623990998662267941502241931317),(18,9335052420825128517766),(19,2535556246633138598848614415646728),(21,2048741269480584727788373781192724),(22,2031741),(23,130856783618196),(25,125732122559045669837373448),(27,9187302805305969246343),(28,70126147105815334437290036),(29,137454390354142),(30,123709488251015),(31,83568588398613),(32,136901614182452),(33,2072790),(34,217895582757038166813528195080),(35,8376892688969767052955845499494409),(36,15100747806),(38,255042247670882120309248696342),(43,8301994210401048494200),(44,16711950555),(45,1031444175731146949),(49,123709488251078),(50,136904298971337),(52,14698586260),(53,8412152194057900466201),(54,122060220833990),(55,126033911292098154500366356),(56,84628386424209449414762518),(57,86871082541081),(58,125358553669749),(59,257522057164249040121491521541),(60,12544348967910376710169),(61,123709488275657),(62,19275672138468560297903570026563313684),(63,123709488177312),(64,123709488226464),(65,15101141152),(66,886396201694713413435002290217),(70,107598382910852910686052425),(71,19275996696640531701615911960748261396),(72,138553498501241),(73,126038375476230382342807593),(77,1031444175865422030),(78,6247269378149671555078905619709958),(79,1607818055877165076),(82,2109588500407897883215809248149512),(83,123709487751315),(84,119860794851527),(85,139102651039951),(86,136902687793192),(89,31133566480215799031472148),(90,117108525670452),(91,6715326495144419672197),(92,123709488275588),(96,11363757332347545362452),(98,93997782959210404992327709),(99,9335083947669975384116),(102,31133049917337438513209366),(104,93393799696300595745202212),(107,126458535796936),(108,117107988783156),(109,16711360564),(110,16710533144),(112,136901614297140),(113,16711606324),(116,93393320049403090404974596),(117,103916265185332),(118,117107988668468),(119,26297272838395678129823769),(121,1393954483208468545276599381456186535232176150),(122,16711491656),(124,35666558688424741988196377),(126,774711505958502453),(129,123709488275606),(131,37782178872765186451062813),(132,2089306092920309132497576909807638),(133,1031441426146336820),(134,118211795427380),(136,2474746160557239841457292338954259),(137,15100797085),(138,968391031362986036),(141,139100570443828),(146,123157517148214),(149,10330573045875393896468),(150,107598678076772488547999780),(152,9298203974172413665476),(153,139103657509038),(157,54504919585414888494128210767748595716),(159,69291140987440520543042371315313319961),(161,117111142981785),(162,292182262238226981049451331604),(163,1753212),(167,794711),(168,8818579613357780181175),(170,123158725107784),(173,11363649242107258052628),(174,14430118095),(175,123708548309137),(176,999917329071644804),(177,487303957653347351238547667770208640188420),(178,13134545706772720951337),(181,2072798),(184,139105000005837),(187,16980386007),(188,2064632),(192,8120885333),(194,9261301476626448179405),(197,8437739917780722073242583626604582),(198,12544240881519320178708),(199,257518126310462718574099349521),(200,1013411083510341782),(201,31133566480215799031472153),(207,84625951183758698876117000),(208,103064911087296948547690516),(210,8486502177488013353110),(212,833265997897203765),(236,1835129),(258,11437445230550093045801),(260,16711360566),(261,16710549528),(277,126034243319974085320417305),(285,2109620692289638961272484285153300),(356,1387141674136010772),(541,15101190304),(559,89464348038143194538647559),(572,12544200349672429617172),(588,232759326963731751916120752136),(685,886400735277397602011667947561),(802,213856219611140),(809,3514653),(814,12581242454956271116313),(815,3547445),(833,3514649),(853,3481897),(854,2109588500407897883224606415044616),(895,3481929),(922,3209981195945246973981),(937,3481957),(940,31133566412661804285370376),(942,3481959),(965,828762948696899734),(971,11437801045709128376351),(1030,136353804632183),(1070,3416421),(1074,3383607),(1075,2547993),(1079,15973728467),(1084,2072812),(1094,2072764),(1098,118211795779732),(1101,3416405),(1125,12819292332),(1126,3514709),(1131,3383655),(1134,123709018071193),(1164,67103316034419602213765266),(1179,2064481),(1180,89464237222577360865640473),(1181,981902929958609095),(1200,107601666485341776270606372),(1201,117661166788679),(1202,13171371602989692387336),(1211,100066162040855),(1214,123709488251030),(1215,9664077865),(1217,16980590701),(1223,2064505),(1224,9335178531511306199250),(1244,139102650876063),(1263,10367538570177045381128),(1264,2109588490735310581555671108583432),(1269,2031713),(1277,26598397344524330000916488),(1284,137454390329550),(1286,1396146123605008409),(1287,1076486768202145926),(1295,118211795796118),(1298,1842020078028251140),(1300,14430150852),(1301,125908377288905),(1304,16711983305),(1310,117111478526085),(1315,2072637),(1320,2474746160557239841457292339200020),(1330,15100272721),(1334,118211795853513),(1336,138003609215111),(1352,123709957988553),(1355,69521425950599287018160262),(1361,16711606425),(1371,123709689569481),(1377,139104999694510),(1385,1031442526463664276),(1392,11400619292548458135574),(1417,8486502191235465855176),(1422,31131795439656287464644612)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753178 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x2adc048863d1079 0x86011802108d2 0x42c01084670085 0x277c09740219456) (w 0x32011c10103fe 0xa6569811501b2 0x46a018c1fb0139 0x2ac04d406181c2)) (q (w 0x147c0c280a8810f 0x11e2044c5cb0936 0x2f403e408b8c4a 0x4270845d0952) (w 0x2e00580b680fb 0x3d43f581931041 0x1272048c0071036 0x17fc27e82f510de))) (q (q (w 0x25600385ff02a2 0x112046c56b0119 0x1fd2025c0bf0096 0x7fc356405f80be) (w 0x2664c88628812f 0x24ea00fc0df003d 0xf5c2338a6d004a 0x20340038832804b)) (q (w 0x102a04ec2e10be6 0x19fa050c5070a16 0xe6c25c8071027e 0x17d404e40718376) (w 0x1e603c8000813b 0x4ca051c0071625 0x1c50440a9800e 0x2c625981088157)))) (q (q (q (w 0x1da009c1c90025 0x18406340778196 0x5e2f3801680c3 0x1fd2004c5f70011) (w 0x2f630180b7862a 0x15ac22e84a501e5 0x2fe1cd80010bc2 0x1fd2063c5890fe9)) (q (w 0xc2c3fa40cb8b1a 0x19e03387f481a7 0x1fd206ac20f0fe9 0x88407e40418082) (w 0x39e110859081cb 0x392079c2210351 0x3962a2854904c6 0x8aa03bc07701d1))) (q (q (w 0x30c1cd808d0116 0xca045c85d1136 0x23a019c713008e 0x68423d85c50b82) (w 0x17fa023c1d70bd2 0x39c05b408d816e 0x23e00385ff0bf6 0x17ea05ec0c70179)) (q (w 0xdc00640e98196 0x21a01bc5d308d6 0xd450f408788ce 0x34c2ff403587ae) (w 0x3de1dc889481eb 0x17f2072c5cf01c9 0x35412340fd818e 0x1e2c46582bb05fe))))) (q (q (q (q (w 0xabc58e816281ab 0x165c269861f14a2 0x1d4c466812d08f6 0x1b0c36386c911ae) (w 0x8ec16483a10746 0x17c4294856d03ae 0x41600085e108ba 0x161c1d780e50901)) (q (w 0xc0bb883481cb 0xf454b400383b2 0xc4c7403d89fa 0x17c033800c8007) (w 0x29c4507849a80bf 0x19e31b86390b96 0x29b4050802500d9 0x3e404687ba804b))) (q (q (w 0x17cc0b5850d0fc6 0x2052046c0071092 0x146404680f581ea 0x108c514408d93d6) (w 0x21e40b5882b0142 0x5aa046c08d0213 0x23449b410b8a1a 0x75c04f8164811b)) (q (w 0x5ac0b880a0813f 0x1c42440a18c1e 0x24da08ac9eb021f 0x4440a41098212) (w 0x2845518593108a 0x24dc06187bb10f2 0x75c06882c8822f 0x2842c98333108a)))) (q (q (q (w 0x17a44278879111a 0x19040468109022e 0x17ea046c11513d6 0x22405540c7818e) (w 0x16427e851f02ba 0x346046883c8113 0x208c2f984b901f1 0x3e63dd87e3102a)) (q (w 0x42622884550815 0x344044c0070111 0x13f40b5817881a3 0x236068808d107e) (w 0x3460b2805512c9 0x26e27a84fb0135 0x17a08ac04f033d 0x17e0a68149019e))) (q (q (w 0x2124170810b01f1 0x2b0c05440cf800e 0x1c407880d50482 0x17f407e8567108a) (w 0x20ac067881501a6 0x291c03740718c1e 0x30c02a81370cfe 0x262054c82b0376)) (q (w 0x31c038860f08ce 0x1c63dd8937109a 0x1c06b80870151 0x39c2fd4099897a) (w 0x26600380990153 0x24da043c0d7010d 0x23403887bb0132 0x20f2038c823109a)))))) (q (q (q (q (q (w 0x2e204cc07102ee 0x19c005c1950016 0xf427e80d30102 0x119c41e85ff0206) (w 0xf6038884d000e 0x25423c865d1029 0x12e442280670736 0x20ac06384fd0186)) (q (w 0x213c01e87bb107a 0x2134003808d0132 0x2c290403d80e2 0x207c40580910206) (w 0x13f403380c7012a 0x1c01e87b3103a 0x20f2005c071109a 0x254079403d80e2))) (q (q (w 0x1c27e80670bfe 0x2e426800b007a 0x20f449b80a1011d 0x2e426800b0112) (w 0x2c01ec0e91099 0x1c6012893680cf 0xfc25b8983008d 0x17ec2b388451056)) (q (w 0x24dc51880710c1e 0xfc044883c807f 0x2c04680670f76 0x28c4005403f909a) (w 0x1dc4154047909a 0x15b4012860f0032 0x2b449b82ab0a52 0x172c4be40198412)))) (q (q (q (w 0x2a4403f80ab027a 0x6441e84fd0bfe 0xfc023810f108a 0x24e2005c84d0016) (w 0x9343408b1d0d56 0x278409b802b073e 0x1540eb80d1008a 0x197c01885548033)) (q (w 0x1bc38d85c30eb6 0xd242708079020e 0x422e80c30bd2 0x15cc1e18096804b) (w 0x149c27b81088057 0x40406640318a42 0x10e0058042807f 0x24da01fc03f1029))) (q (q (w 0x12a021c83d0086 0x2c0a3404583aa 0x20d401f8822808f 0x2134003800b1092) (w 0x3c40698190807f 0x212406680fb0fc6 0x1bfc09d404b800e 0x4dc51286810dde)) (q (w 0x6402a8045004a 0x12cc07f804b000a 0x208c4b185f1019a 0x6d401f8849106a) (w 0x2134003800b0176 0xc200cc33f0086 0x1cd402440258396 0x17fc05b802512fe))))) (q (q (q (q (w 0x6441a87bb109a 0x1eec10480430016 0x2b8200cc84d0032 0xaac0ff80c10202) (w 0xc601e8018804b 0x161c01080f30c01 0x8143b080848043 0x4406280170b2e)) (q (w 0x20d440a884503fe 0x1c00580211092 0x11c1a48019109a 0x28c442240118062) (w 0x205441580c90166 0x6400380111092 0x442008c031109a 0xe94373864508c6))) (q (q (w 0x18743108173002a 0x194c22f85390b2a 0x1b1c36486ab0ea6 0x14a40eb815b013e) (w 0x17ec5188567108a 0x2a8c3dd80bb036a 0xd242f183df08e6 0x5600388490be2)) (q (w 0x211408284a90415 0x5441580c91462 0x441708849106a 0x6402383490062) (w 0x1f4442680070016 0x5651e80e48023 0x37c2418a3d006d 0x6605b801e802f)))) (q (q (q (w 0x86034843b00b5 0x1e9c4228051004d 0x44c00980c700e6 0x208c00388490202) (w 0x20d407a80190f76 0x213400880430016 0x299424c4019808e 0x1f8c03980fb014a)) (q (w 0x15425981130026 0x205400d8844804f 0x50c00f830d0042 0x9c3dd80df038e) (w 0x258c4118019000a 0x1c42480110086 0x160058835109a 0x2bc3d380fb0229))) (q (q (w 0x44c02b80130fc6 0x1e5c3f140198252 0x37c0e38017003a 0x1b3c33f80190f76) (w 0x54422856d0126 0x17c4002834101d2 0x2c0218849106a 0x11c008884d000e)) (q (w 0x14141be81a4800b 0x15ac019818c802b 0x2114294839b0116 0x3bc40a80d301fa) (w 0x1c42489631046 0x20ac1a084a90186 0x11c0058835000a 0x25dc0a24017909a))))))) (q (q (q (q (q (w 0x69c0df80d309ce 0x32c041860300ca 0x1c42485f1002e 0x20d4002882b0186) (w 0x10c42680110016 0x1f8c0df8014802f 0x208c05880f101f6 0x41440a88451462)) (q (w 0x12a41a08017004a 0x10c02380110186 0x21242f880051056 0x2c41a884d000e) (w 0x208c05f8844802b 0x17c0788083017a 0x71c0038849016e 0x111c46e40178f76))) (q (q (w 0xaac026802b12ee 0x12940298aa3102a 0x4c41187a712fe 0x1eec0e380170106) (w 0x212441a882b002a 0x2c00880050086 0x16001884d000e 0x2e411807b1055)) (q (w 0x432008c00501b5 0xd41fb4015800a 0xebc01483d70b0e 0x3b407b4017800a) (w 0x5c00380868033 0x76001884c8037 0x120200dc84f0036 0x161c01c81310b9e)))) (q (q (q (w 0x10407e401f875e 0x961bb80608043 0xb400dc01b028d 0x2e0058834804f) (w 0x1eea00cc0050031 0x120a00ac835002a 0x27ec3f1850d02c2 0x7fc23381bb097a)) (q (w 0x4940aa883d00aa 0xba014c0071092 0x584051806d087e 0x31c00c80290136) (w 0x5e013801b002e 0x660028021004d 0x5600a80171069 0x1eec00280db004d))) (q (q (w 0x6c30d801e802f 0x3c4118005004e 0x212400c8015002e 0x5640a8027000e) (w 0x9c00bc00501c5 0x1406e4015802a 0x1434012401993d6 0x7fc4fd87e31372)) (q (w 0x21240dd80c700aa 0x28c441184b7000e 0x20ac0008835109e 0x20543208005002a) (w 0x20d200cc9eb0032 0x1405a40018002 0x7e00280d88037 0x3b2010c00501d5))))) (q (q (q (q (w 0x140354025800a 0xa600280e0804f 0x2132002c0050081 0xae00187bb0022) (w 0x213200cc0191079 0x6600c80030112 0x31c518800f1045 0x60442680071092)) (q (w 0xac4158019106a 0x17fa007c815002a 0x5c00e4005800a 0x32007c00f002b) (w 0x72006c01f004a 0xa6c0c74005800a 0x3c0134019800a 0x20f4015814f000a))) (q (q (w 0x89c4b083f2803f 0x156c0978393077e 0x21743ae86830dbe 0x62c36886d310ca) (w 0x7341b48a0d00ba 0x14a408081290fc6 0x140d381ff108a 0x13c0114025801e)) (q (w 0x8e002897f0f4e 0x9409588671419 0xd14011815f0fc6 0x7fc0d3884f0bbe) (w 0x159c55b87d1111a 0x3401088490106 0x17ec02c80af0036 0x213402b80070bfe)))) (q (q (q (w 0x2054005809d0006 0x1ec0158129108a 0x540078005003e 0x2a2001c82b1046) (w 0x74002800f000e 0x11cc001c00307be 0x36008801c8017 0x1400780270f75)) (q (w 0x36245800d107a 0x1e9a00ac00f1089 0x143ac87bb009e 0x25fc00a8849102a) (w 0x18c48c83bf02be 0x2401d80a70b96 0x13f4008800701ce 0x342fd85ff0052))) (q (q (w 0x260078005003a 0x643d2400d906a 0x1f342fd85670026 0x1edc254810100fa) (w 0x1c421801103fe 0x74004800100ea 0xc007800d003e 0x1e9a008c00b000a)) (q (w 0x1f400c87d10026 0x15b401584a90202 0x24000807503fe 0x14008800d003e) (w 0x2124007800b0006 0x2052000c01d000e 0x801d002e 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h32 h56 h64 h108 h110 h120 h122 h123 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have good : Claims4 f s2753178 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4040,(R u1 Z3 1),(R u1 Z3 1)⟩,Z946,(R u37 Z1879 37),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨(R Z326 u5 5),(R u85 Z1157 85),(R (R (R Z2164 u108 108) u110 110) u122 122),Z3436⟩,⟨Z522,(R Z1393 u123 123),(R u127 Z2416 127),Z3658⟩,⟨(R Z721 u110 110),(R Z1600 u96 96),Z2677,Z3861⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4107,(R u65 Z67 65),(R u65 Z67 65)⟩,Z989,(R u101 Z1935 101),(R u64 Z3172 64)⟩,⟨(R u65 Z434 65),(R (R Z1230 u96 96) u120 120),(R (R Z2221 u108 108) u123 123),Z3501⟩,⟨Z556,(R u21 Z1461 21),(R (R (R Z2484 u108 108) u110 110) u128 128),Z3719⟩,⟨Z772,Z1729,(R (R Z2803 u117 117) u120 120),Z3900⟩⟩,⟨⟨⟨Z139,Z4139,Z139,Z139⟩,(R u85 Z1060 85),(R u101 Z1998 101),(R u64 (R u32 Z3280 32) 64)⟩,⟨Z474,Z1288,(R u37 Z2278 37),Z3560⟩,⟨Z603,(R u32 Z1513 32),Z2579,Z3756⟩,⟨Z808,Z1770,(R u57 Z2926 57),Z3940⟩⟩,⟨⟨Z176,(R u85 Z1108 85),(R u57 Z2074 57),Z3341⟩,⟨Z499,Z1341,Z2348,Z3615⟩,⟨(R Z670 u69 69),Z1553,(R Z2641 u123 123),Z3792⟩,⟨(R Z906 u17 17),Z1819,(R u57 Z2952 57),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4048,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z959 u17 17),(R u101 Z1895 101),(R u57 Z3112 57)⟩,⟨Z343,(R u85 Z1169 85),(R (R (R Z2169 u108 108) u110 110) u122 122),Z3449⟩,⟨Z531,Z1428,(R u127 Z2424 127),Z3666⟩,⟨Z734,(R u64 (R u32 Z1615 32) 64),Z2688,Z3865⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4116,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1011 u28 28),Z1958,(R (R (R Z3205 u110 110) u122 122) u128 128)⟩,⟨(R u65 Z443 65),Z1235,Z2227,Z3509⟩,⟨Z565,(R u85 Z1475 85),(R u57 Z2490 57),Z3733⟩,⟨(R u32 Z780 32),(R Z1737 u33 33),(R u127 Z2849 127),Z3918⟩⟩,⟨⟨⟨Z151,(R (R Z4150 u56 56) u120 120),Z151,Z151⟩,Z1076,Z2016,Z3319⟩,⟨Z478,(R Z1309 u28 28),(R u37 Z2290 37),Z3569⟩,⟨(R Z614 u108 108),Z1519,(R Z2591 u122 122),Z3765⟩,⟨Z818,Z1785,(R u121 Z2939 121),Z3949⟩⟩,⟨⟨Z182,(R u85 Z1112 85),(R u121 Z2096 121),Z3359⟩,⟨Z503,(R Z1362 u28 28),Z2383,Z3635⟩,⟨Z681,(R u32 Z1559 32),Z2649,Z3820⟩,⟨Z923,Z1843,(R u57 Z2956 57),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4057,(R u1 Z37 1),(R u1 Z37 1)⟩,Z968,(R u37 Z1907 37),(R u121 Z3137 121)⟩,⟨Z376,Z1188,Z2191,Z3467⟩,⟨Z541,Z1435,Z2430,Z3696⟩,⟨Z748,(R u64 (R u32 Z1626 32) 64),(R Z2696 u120 120),Z3871⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4125,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1036,(R u37 Z1970 37),(R u127 Z3257 127)⟩,⟨Z460,(R u57 Z1248 57),Z2231,Z3517⟩,⟨(R Z588 u28 28),Z1496,Z2541,Z3745⟩,⟨(R u32 Z787 32),Z1753,(R u57 Z2914 57),Z3924⟩⟩,⟨⟨⟨Z159,Z4165,Z159,Z159⟩,(R u21 Z1081 21),Z2046,Z3325⟩,⟨Z488,(R Z1314 u28 28),Z2330,Z3577⟩,⟨Z621,Z1543,Z2615,Z3776⟩,⟨Z894,Z1797,(R u121 Z2943 121),(R (R Z3957 u56 56) u120 120)⟩⟩,⟨⟨Z187,(R u21 Z1131 21),(R Z2112 u97 97),Z3399⟩,⟨Z512,(R Z1366 u28 28),Z2400,Z3642⟩,⟨Z695,(R Z1579 u63 63),Z2656,Z3825⟩,⟨(R Z930 u81 81),(R Z1865 u108 108),(R u57 Z3013 57),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4063,(R u1 Z44 1),(R u1 Z44 1)⟩,Z972,(R u37 Z1912 37),(R u121 Z3150 121)⟩,⟨Z405,(R u32 Z1196 32),Z2195,Z3495⟩,⟨Z547,(R Z1446 u96 96),(R u64 Z2447 64),Z3713⟩,⟨Z760,Z1724,(R (R Z2777 u53 53) u56 56),Z3878⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4133,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1044 21),(R u101 Z1985 101),(R (R u127 (R Z3262 u123 123) 127) u128 128)⟩,⟨Z469,(R u121 Z1268 121),Z2238,Z3524⟩,⟨Z592,Z1506,Z2563,Z3750⟩,⟨(R u32 Z794 32),Z1758,(R u57 Z2921 57),Z3933⟩⟩,⟨⟨Z163,(R u85 Z1103 85),(R Z2060 u120 120),Z3331⟩,⟨Z495,(R Z1337 u122 122),Z2341,Z3606⟩,⟨Z645,(R Z1547 u96 96),Z2626,Z3784⟩,⟨Z899,Z1801,(R u57 Z2948 57),Z3965⟩⟩,⟨⟨Z285,(R u21 Z1143 21),Z2139,Z3427⟩,⟨Z518,(R Z1389 u123 123),Z2412,Z3651⟩,⟨Z702,Z1596,Z2663,Z3841⟩,⟨Z941,(R Z1869 u108 108),(R Z3076 u28 28),Z4032⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4041,(R u1 Z5 1),(R u1 Z5 1)⟩,Z954,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R (R Z3104 u108 108) u122 122) u128 128)⟩,⟨Z331,(R u85 Z1159 85),(R (R (R Z2166 u108 108) u110 110) u122 122),Z3437⟩,⟨Z525,Z1422,Z2417,Z3661⟩,⟨(R Z723 u110 110),(R u32 Z1609 32),Z2681,Z3862⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4110 u56 56) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,Z990,(R u101 Z1937 101),(R u64 Z3174 64)⟩,⟨(R u65 Z437 65),(R (R Z1232 u96 96) u120 120),Z2224,Z3505⟩,⟨Z557,(R u21 Z1462 21),(R (R Z2485 u110 110) u128 128),Z3721⟩,⟨Z773,Z1732,Z2806,Z3906⟩⟩,⟨⟨⟨Z141,Z4141,Z141,Z141⟩,(R u85 Z1062 85),(R u101 Z1999 101),(R u64 (R u32 Z3283 32) 64)⟩,⟨Z475,Z1294,(R u37 Z2284 37),Z3563⟩,⟨Z605,(R u32 Z1514 32),Z2586,Z3757⟩,⟨Z810,Z1773,(R u57 Z2927 57),Z3943⟩⟩,⟨⟨Z177,(R u85 Z1109 85),(R u57 Z2080 57),Z3351⟩,⟨Z500,Z1353,Z2353,Z3619⟩,⟨Z671,(R u32 Z1554 32),(R Z2642 u123 123),Z3810⟩,⟨(R Z908 u17 17),Z1822,(R u57 Z2953 57),(R (R Z3977 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4053,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z960 u17 17),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u57 Z3124 57)⟩,⟨(R Z349 u69 69),(R u85 Z1170 85),Z2170,Z3456⟩,⟨Z532,Z1429,(R u127 Z2425 127),Z3668⟩,⟨Z736,(R u32 Z1620 32),Z2689,Z3866⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4120 u56 56) u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1013 u28 28),(R u37 Z1959 37),(R (R Z3206 u122 122) u128 128)⟩,⟨(R u65 Z447 65),(R u57 Z1239 57),Z2228,Z3512⟩,⟨Z566,(R u85 Z1478 85),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3735⟩,⟨Z782,Z1749,(R u127 Z2850 127),Z3919⟩⟩,⟨⟨⟨Z155,Z4152,Z155,Z155⟩,(R u21 Z1077 21),Z2022,Z3321⟩,⟨Z479,(R Z1310 u28 28),(R u37 Z2296 37),Z3570⟩,⟨(R Z615 u108 108),Z1532,(R Z2592 u122 122),Z3773⟩,⟨Z821,(R Z1787 u33 33),(R u121 Z2940 121),Z3952⟩⟩,⟨⟨Z183,Z1128,(R u121 Z2100 121),Z3375⟩,⟨Z504,(R Z1363 u28 28),Z2387,Z3637⟩,⟨Z684,(R u32 Z1561 32),Z2650,Z3821⟩,⟨Z924,Z1844,(R u57 Z3001 57),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4058,(R u1 Z39 1),(R u1 Z39 1)⟩,Z969,(R u37 Z1908 37),(R u121 Z3138 121)⟩,⟨Z377,(R u32 Z1190 32),Z2192,Z3488⟩,⟨Z543,Z1436,Z2435,Z3707⟩,⟨Z751,(R u32 (R Z1627 u28 28) 32),Z2753,Z3872⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4126,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1039,(R u37 Z1971 37),(R (R u127 (R Z3258 u123 123) 127) u128 128)⟩,⟨Z462,(R u57 Z1251 57),Z2232,Z3519⟩,⟨(R Z589 u28 28),Z1500,Z2551,Z3746⟩,⟨Z788,Z1754,(R u57 Z2916 57),Z3928⟩⟩,⟨⟨Z160,(R u21 Z1082 21),Z2048,Z3326⟩,⟨Z489,Z1326,Z2335,Z3578⟩,⟨Z622,Z1544,Z2616,Z3780⟩,⟨Z896,Z1798,(R u121 Z2944 121),Z3959⟩⟩,⟨⟨Z261,(R u21 Z1133 21),Z2117,Z3408⟩,⟨Z513,Z1367,(R Z2406 u63 63),Z3644⟩,⟨Z697,Z1591,Z2657,Z3830⟩,⟨(R Z932 u81 81),(R Z1866 u108 108),(R u57 Z3014 57),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4103,(R u1 Z45 1),(R u1 Z45 1)⟩,Z980,(R u37 Z1913 37),Z3158⟩,⟨(R u1 Z408 1),(R u32 Z1199 32),(R (R Z2217 u108 108) u123 123),Z3496⟩,⟨Z550,Z1447,Z2457,Z3715⟩,⟨Z763,Z1726,Z2796,Z3881⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4134,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1046 21),(R u101 Z1986 101),(R u127 (R Z3263 u123 123) 127)⟩,⟨Z471,(R u121 Z1274 121),Z2239,Z3525⟩,⟨Z596,Z1510,Z2565,Z3752⟩,⟨(R u32 Z796 32),(R Z1761 u97 97),(R u57 Z2922 57),(R (R Z3936 u56 56) u120 120)⟩⟩,⟨⟨Z164,(R u85 Z1104 85),Z2064,Z3335⟩,⟨Z496,(R Z1338 u122 122),Z2342,Z3608⟩,⟨Z647,(R Z1549 u96 96),Z2627,Z3786⟩,⟨Z901,Z1811,(R u57 Z2949 57),Z3969⟩⟩,⟨⟨Z288,(R u21 Z1144 21),Z2140,Z3428⟩,⟨Z519,(R Z1390 u123 123),Z2413,Z3652⟩,⟨Z709,(R u127 Z1597 127),Z2667,Z3854⟩,⟨Z943,(R Z1870 u108 108),(R (R (R (R Z3099 u108 108) u122 122) u123 123) u128 128),Z4034⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4042,(R u1 Z9 1),(R u1 Z9 1)⟩,Z956,(R u101 Z1889 101),Z3105⟩,⟨Z334,(R u85 Z1167 85),(R (R Z2167 u108 108) u122 122),Z3439⟩,⟨Z528,Z1423,(R u127 Z2418 127),Z3663⟩,⟨Z724,(R u64 (R u32 Z1610 32) 64),Z2682,Z3863⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4112,(R u65 Z70 65),(R u65 Z70 65)⟩,Z992,(R u101 Z1941 101),Z3178⟩,⟨(R u65 Z440 65),(R (R Z1233 u96 96) u120 120),Z2225,Z3506⟩,⟨Z558,(R u21 Z1467 21),(R (R Z2486 u108 108) u128 128),Z3722⟩,⟨Z775,(R Z1734 u33 33),(R (R (R Z2827 u53 53) u56 56) u63 63),Z3910⟩⟩,⟨⟨⟨Z149,(R (R Z4144 u56 56) u120 120),Z149,Z149⟩,(R u85 Z1066 85),(R u101 Z2000 101),Z3317⟩,⟨Z476,Z1296,(R u37 Z2285 37),Z3564⟩,⟨Z612,(R u32 Z1516 32),(R Z2588 u122 122),Z3758⟩,⟨Z812,Z1774,(R u57 Z2928 57),Z3944⟩⟩,⟨⟨Z180,(R u85 Z1110 85),(R u57 Z2083 57),Z3352⟩,⟨Z501,Z1355,Z2354,Z3620⟩,⟨Z677,(R u32 Z1556 32),(R Z2644 u123 123),Z3816⟩,⟨Z920,Z1839,(R u57 Z2954 57),Z3979⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4055,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R Z962 u17 17),Z1905,(R (R Z3129 u53 53) u63 63)⟩,⟨(R Z352 u69 69),(R u85 Z1171 85),Z2179,Z3458⟩,⟨Z533,Z1430,(R u127 Z2427 127),Z3670⟩,⟨Z741,(R u64 (R u32 Z1621 32) 64),Z2693,Z3868⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4121,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1014 u28 28),(R u37 Z1960 37),(R (R (R Z3207 u110 110) u122 122) u128 128)⟩,⟨(R u65 Z449 65),(R u57 Z1242 57),Z2229,Z3514⟩,⟨Z567,(R u85 Z1481 85),(R u121 Z2516 121),Z3742⟩,⟨(R u32 Z783 32),Z1750,(R u127 Z2852 127),Z3922⟩⟩,⟨⟨⟨Z156,(R (R Z4162 u56 56) u120 120),Z156,Z156⟩,(R u21 Z1078 21),(R Z2035 u56 56),Z3322⟩,⟨Z480,(R Z1311 u28 28),Z2299,Z3572⟩,⟨(R Z616 u108 108),Z1533,Z2604,Z3774⟩,⟨(R Z824 u96 96),(R Z1788 u33 33),(R u121 Z2941 121),Z3953⟩⟩,⟨⟨Z184,Z1129,(R u121 Z2102 121),Z3385⟩,⟨Z505,(R Z1364 u28 28),Z2389,Z3639⟩,⟨Z689,Z1565,Z2651,Z3822⟩,⟨Z927,Z1856,(R u57 Z3002 57),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z4061 u56 56) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,Z970,(R u37 Z1910 37),(R u127 (R u121 Z3143 121) 127)⟩,⟨Z401,(R u32 Z1193 32),Z2193,Z3489⟩,⟨Z544,Z1440,(R u64 Z2438 64),Z3708⟩,⟨Z756,Z1712,Z2770,Z3874⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4129 u56 56) u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1040,(R u37 Z1972 37),(R (R u127 (R Z3259 u123 123) 127) u128 128)⟩,⟨Z463,(R Z1256 u17 17),Z2233,Z3521⟩,⟨(R Z590 u28 28),(R u32 Z1501 32),Z2557,Z3747⟩,⟨(R u32 Z789 32),Z1755,(R u57 Z2917 57),Z3931⟩⟩,⟨⟨Z161,(R u21 Z1085 21),Z2052,Z3327⟩,⟨Z491,Z1328,Z2336,Z3579⟩,⟨(R Z642 u5 5),Z1545,Z2618,Z3782⟩,⟨Z897,Z1799,(R (R (R u121 Z2945 121) u122 122) u123 123),Z3963⟩⟩,⟨⟨(R Z270 u5 5),(R u21 Z1141 21),Z2135,Z3412⟩,⟨Z515,Z1373,Z2409,Z3645⟩,⟨Z698,(R u127 Z1592 127),Z2661,Z3833⟩,⟨(R Z934 u81 81),Z1867,(R u57 Z3015 57),(R (R Z4030 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4105,(R u65 Z63 65),(R u65 Z63 65)⟩,Z982,(R u101 Z1932 101),(R u64 Z3160 64)⟩,⟨(R u1 Z420 1),Z1214,(R (R Z2219 u108 108) u123 123),Z3498⟩,⟨Z554,(R u21 Z1449 21),Z2470,Z3716⟩,⟨Z766,Z1727,Z2797,Z3895⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4137 u56 56) u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1050 21),(R u101 Z1987 101),(R u64 Z3276 64)⟩,⟨Z472,(R u121 Z1277 121),Z2241,Z3528⟩,⟨Z597,(R u32 Z1511 32),Z2567,Z3753⟩,⟨Z804,(R Z1763 u97 97),(R u57 Z2923 57),Z3937⟩⟩,⟨⟨Z174,(R u85 Z1106 85),(R u57 Z2067 57),Z3337⟩,⟨Z497,(R Z1339 u122 122),Z2346,Z3613⟩,⟨Z648,(R Z1550 u96 96),Z2630,Z3789⟩,⟨Z903,(R Z1814 u97 97),(R u57 Z2950 57),Z3972⟩⟩,⟨⟨Z308,Z1154,Z2141,Z3432⟩,⟨Z520,(R Z1391 u123 123),(R u127 Z2414 127),Z3653⟩,⟨(R Z719 u110 110),(R u127 Z1598 127),Z2675,Z3858⟩,⟨Z944,(R u37 Z1873 37),(R (R (R Z3100 u122 122) u123 123) u128 128),Z4038⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R Z4046 u56 56) u120 120),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R Z957 u17 17),(R u101 Z1891 101),(R u57 Z3111 57)⟩,⟨Z335,(R u85 Z1168 85),(R (R Z2168 u110 110) u122 122),Z3445⟩,⟨Z530,Z1424,(R u127 Z2420 127),Z3665⟩,⟨Z725,(R u32 Z1614 32),Z2687,Z3864⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4114,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1001,(R Z1957 u110 110),Z3183⟩,⟨(R u65 Z441 65),(R (R Z1234 u96 96) u120 120),Z2226,Z3508⟩,⟨Z559,Z1470,(R (R (R Z2487 u108 108) u110 110) u128 128),Z3724⟩,⟨Z777,(R Z1735 u33 33),(R (R (R Z2830 u53 53) u56 56) u63 63),(R (R Z3914 u56 56) u120 120)⟩⟩,⟨⟨⟨Z150,Z4146,Z150,Z150⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2011,Z3318⟩,⟨Z477,Z1305,(R u37 Z2287 37),Z3568⟩,⟨(R Z613 u108 108),Z1517,(R Z2589 u122 122),Z3763⟩,⟨Z816,Z1782,(R u57 Z2929 57),Z3945⟩⟩,⟨⟨Z181,(R u85 Z1111 85),(R u121 Z2093 121),Z3353⟩,⟨Z502,Z1358,Z2382,Z3632⟩,⟨Z678,(R u32 Z1558 32),Z2647,Z3817⟩,⟨Z922,Z1842,(R u57 Z2955 57),Z4017⟩⟩⟩,⟨⟨⟨⟨Z35,Z4056,Z35,Z35⟩,Z967,(R u37 Z1906 37),(R u127 (R u121 Z3132 121) 127)⟩,⟨Z353,(R u32 Z1187 32),Z2188,Z3463⟩,⟨Z539,Z1434,(R u127 Z2428 127),Z3689⟩,⟨Z747,(R u64 (R u32 Z1622 32) 64),(R Z2695 u120 120),Z3870⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4124,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1015 u28 28),(R u37 Z1969 37),(R (R (R Z3210 u110 110) u122 122) u128 128)⟩,⟨Z459,(R u57 Z1245 57),Z2230,Z3515⟩,⟨(R Z586 u28 28),(R u85 Z1490 85),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3743⟩,⟨(R u32 Z785 32),Z1752,(R (R Z2855 u117 117) u120 120),Z3923⟩⟩,⟨⟨⟨Z158,(R (R Z4163 u56 56) u120 120),Z158,Z158⟩,(R u21 Z1080 21),Z2042,Z3323⟩,⟨Z486,(R Z1312 u28 28),(R Z2325 u110 110),Z3574⟩,⟨(R Z617 u108 108),Z1536,Z2610,Z3775⟩,⟨Z883,Z1796,(R u121 Z2942 121),Z3954⟩⟩,⟨⟨Z185,(R u21 Z1130 21),(R u121 Z2106 121),Z3390⟩,⟨Z506,(R Z1365 u28 28),Z2395,Z3641⟩,⟨Z690,Z1570,Z2655,Z3823⟩,⟨Z929,Z1860,(R u57 Z3003 57),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4062,(R u1 Z43 1),(R u1 Z43 1)⟩,Z971,(R u37 Z1911 37),(R u127 (R u121 Z3144 121) 127)⟩,⟨Z402,Z1194,Z2194,Z3491⟩,⟨Z546,(R Z1441 u96 96),Z2439,Z3712⟩,⟨Z757,Z1723,Z2771,Z3875⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4130,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1041,(R u37 Z1973 37),(R (R u127 (R Z3260 u123 123) 127) u128 128)⟩,⟨Z466,(R u121 Z1265 121),Z2236,Z3522⟩,⟨(R Z591 u28 28),(R u32 Z1503 32),Z2562,Z3749⟩,⟨(R u32 Z791 32),Z1756,(R u57 Z2918 57),Z3932⟩⟩,⟨⟨Z162,Z1102,Z2055,Z3328⟩,⟨Z492,(R Z1336 u122 122),Z2340,Z3589⟩,⟨(R Z644 u5 5),Z1546,Z2619,Z3783⟩,⟨Z898,Z1800,(R u57 Z2947 57),Z3964⟩⟩,⟨⟨(R Z272 u5 5),(R u21 Z1142 21),Z2138,Z3425⟩,⟨Z516,Z1384,(R u127 Z2411 127),Z3647⟩,⟨Z700,(R u127 Z1595 127),Z2662,Z3835⟩,⟨Z936,(R Z1868 u108 108),Z3052,Z4031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4106,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z985 u81 81),(R u101 Z1934 101),Z3166⟩,⟨Z429,Z1220,(R (R Z2220 u108 108) u123 123),Z3500⟩,⟨Z555,(R u21 Z1456 21),(R (R (R Z2482 u108 108) u110 110) u128 128),Z3718⟩,⟨Z771,Z1728,(R (R Z2802 u117 117) u120 120),Z3897⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4138,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1996 101),(R u64 (R u32 Z3277 32) 64)⟩,⟨Z473,(R Z1282 u81 81),Z2276,Z3543⟩,⟨Z602,(R u32 Z1512 32),Z2568,Z3754⟩,⟨Z807,Z1765,(R u57 Z2925 57),Z3938⟩⟩,⟨⟨Z175,(R u85 Z1107 85),(R u57 Z2070 57),Z3339⟩,⟨Z498,(R Z1340 u122 122),Z2347,Z3614⟩,⟨(R Z665 u69 69),(R Z1552 u96 96),Z2639,Z3791⟩,⟨(R Z904 u17 17),Z1818,(R u57 Z2951 57),Z3973⟩⟩,⟨⟨(R Z323 u5 5),(R u85 Z1156 85),Z2143,Z3433⟩,⟨Z521,(R Z1392 u123 123),Z2415,Z3656⟩,⟨(R Z720 u110 110),(R u127 Z1599 127),Z2676,Z3859⟩,⟨Z945,(R u37 Z1875 37),(R (R (R (R Z3101 u108 108) u122 122) u123 123) u128 128),Z4039⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
