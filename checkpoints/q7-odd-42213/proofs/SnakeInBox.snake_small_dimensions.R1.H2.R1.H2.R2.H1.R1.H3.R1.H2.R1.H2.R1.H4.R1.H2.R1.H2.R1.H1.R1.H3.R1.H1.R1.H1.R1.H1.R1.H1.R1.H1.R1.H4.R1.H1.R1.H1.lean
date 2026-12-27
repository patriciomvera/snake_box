import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2728312 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195173) (lf 57349) (lf 57349)) (lf 123705863954577) (lf 69823350956091) (lf 4280131071041755430948)) (node (node (lf 42333143965709) (lf 3293523) (lf 42333143965709) (lf 42333143965709)) (lf 26940786647049) (lf 1468220762757849094) (lf 69826438094895)) (node (node (lf 99516339658901) (lf 123155772080156) (lf 99516339658901) (lf 99516339658901)) (lf 35737416572945) (lf 14027448465) (lf 2040053)) (node (node (lf 51131384569883) (lf 139652339056726) (lf 51131384569883) (lf 51131384569883)) (lf 7010591510958326464662) (lf 16980353243) (lf 9445881521099734106302))) (node (node (node (lf 2508919334607006007301) (lf 3211569) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 55528894308389) (lf 96114251527134608856891422) (lf 56631493189671)) (node (node (lf 9961593105864873598982) (lf 3260781) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 483373) (lf 1794253) (lf 16040960177)) (node (node (lf 30238247673863) (lf 138549069316126) (lf 30238247673863) (lf 30238247673863)) (lf 106114751733905) (lf 1728709) (lf 16577781943)) (node (lf 990878240020267148) (lf 106115288703145) (lf 53332690034719) (lf 141304224751809))) (node (node (node (lf 2617434119) (lf 3162431) (lf 2617434119) (lf 2617434119)) (lf 810742502202318980) (lf 105015642808479) (lf 66527500755045)) (node (node (lf 7674638247921714299016) (lf 92368640737296) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 15906250925) (lf 15906480325) (lf 958547)) (node (node (lf 100615985488019) (lf 136351522422836) (lf 100615985488019) (lf 100615985488019)) (lf 837769598330101906) (lf 9076798001593970114710) (lf 17114816731)) (node (lf 8191210140627843104918) (lf 4094124059) (lf 123710025097375) (lf 3318163))) (node (node (node (lf 22541666164741) (lf 3293511) (lf 22541666164741) (lf 22541666164741)) (lf 96218610196615) (lf 141300197744801) (lf 68726792429645)) (node (node (lf 7748434236364146507923) (lf 105563317338136) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11879702695) (lf 14027448519) (lf 2023603)) (node (node (lf 17593863929864) (lf 126456722931776) (lf 17593863929864) (lf 17593863929864)) (lf 1098979476296319124) (lf 14967087323) (lf 1153060609606975708)) (node (lf 53328528777241) (lf 35738221977629) (lf 53332622934096) (lf 3293455)))) (node (node (node (node (lf 1106053) (lf 3211559) (lf 1106053) (lf 1106053)) (lf 106113677893777) (lf 35738356146207) (lf 130307497435301)) (node (node (lf 86321394720901) (lf 3244381) (lf 86321394720901) (lf 86321394720901)) (lf 468400752277372936) (lf 118211393151111) (lf 17114718439)) (node (node (lf 12147957909) (lf 138548935098396) (lf 12147957909) (lf 12147957909)) (lf 106114751783081) (lf 15101206673) (lf 16980549813)) (node (node (lf 33537050976269) (lf 138553498501216) (lf 33537050976269) (lf 33537050976269)) (lf 9076653869361651826838) (lf 16980386013) (lf 9408965512754617893054))) (node (node (node (lf 13221568645) (lf 3326257) (lf 13221568645) (lf 13221568645)) (lf 10773132750418941878276) (lf 106115691405495) (lf 468430992672604198)) (node (node (lf 96217938927759) (lf 3211631) (lf 96217938927759) (lf 96217938927759)) (lf 1532077) (lf 5436448837) (lf 15906709681)) (node (node (lf 47832446984211) (lf 105564391079976) (lf 47832446984211) (lf 47832446984211)) (lf 1466419) (lf 1098999269451923604) (lf 17249018041)) (node (lf 52231030431767) (lf 136901614280873) (lf 69825498701903) (lf 17249018081))) (node (node (node (lf 11208302727) (lf 3309887) (lf 11208302727) (lf 11208302727)) (lf 30239724216359) (lf 9371806279240076607646) (lf 15638257893)) (node (node (lf 1204243) (lf 117657408552976) (lf 1204243) (lf 1204243)) (lf 1062946280693858444) (lf 8707854109071898083468) (lf 1007667)) (node (node (lf 118208171532423) (lf 1490998) (lf 118208171532423) (lf 118208171532423)) (lf 29140480991253) (lf 16711868569) (lf 68727732019293)) (node (lf 1318945) (lf 4501284810151336230938) (lf 140202699612319) (lf 3211529))) (node (node (node (lf 84122371432583) (lf 3244363) (lf 84122371432583) (lf 84122371432583)) (lf 127004935774343) (lf 1153027620231053472) (lf 16980484325)) (node (node (lf 29139004465171) (lf 125354526933016) (lf 29139004465171) (lf 29139004465171)) (lf 11745419407) (lf 16040714439) (lf 1859795)) (node (node (lf 12416458905) (lf 1753174) (lf 12416458905) (lf 12416458905)) (lf 1499191) (lf 9224371956933029675162) (lf 2089087)) (node (lf 35736342700049) (lf 68723839311901) (lf 15101206689) (lf 3227925)))) (node (node (node (node (lf 1089541) (lf 3326247) (lf 1089541) (lf 1089541)) (lf 123708011454617) (lf 69823216705591) (lf 9003056068993060733092)) (node (node (lf 112710479093893) (lf 3162463) (lf 112710479093893) (lf 112710479093893)) (lf 101716168319113) (lf 117661570228358) (lf 17114718383)) (node (node (lf 12147925125) (lf 100066161770526) (lf 12147925125) (lf 12147925125)) (lf 12953460911) (lf 1522266157846519826) (lf 17114800375)) (node (node (lf 3394345040695296950284) (lf 138553766936676) (lf 3394345040695296950284) (lf 3394345040695296950284)) (lf 101717107974297) (lf 16980353229) (lf 141304359002305))) (node (node (node (lf 13221798021) (lf 3277107) (lf 13221798021) (lf 13221798021)) (lf 95119098552453) (lf 106115691372703) (lf 131407143297191)) (node (node (lf 113811198828687) (lf 3342703) (lf 113811198828687) (lf 113811198828687)) (lf 3288703013) (lf 6241755205) (lf 17248886961)) (node (node (lf 84022336846697872777953286) (lf 126455112319016) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3959873587) (lf 47834326425623) (lf 8389615707)) (node (lf 3468267126628559306766) (lf 7084382990303170461848) (lf 52232909938719) (lf 3162371))) (node (node (node (lf 11208417415) (lf 3195205) (lf 11208417415) (lf 11208417415)) (lf 56627600613383) (lf 35738356162593) (lf 15638257833)) (node (node (lf 5570207763) (lf 136349106503696) (lf 5570207763) (lf 5570207763)) (lf 3288719375) (lf 7449747535) (lf 549502932790951986)) (node (node (lf 1253401) (lf 126456051843126) (lf 1253401) (lf 1253401)) (lf 522450545680990228) (lf 136354475983000) (lf 563017031416119356)) (node (lf 18144022437905) (lf 1126004372998078618) (lf 140202699514015) (lf 3178765))) (node (node (node (lf 92918464454789) (lf 3178833) (lf 92918464454789) (lf 92918464454789)) (lf 127005875298439) (lf 178125984538628) (lf 16980484269)) (node (node (lf 29139004465157) (lf 139648178307096) (lf 29139004465157) (lf 29139004465157)) (lf 8781505959783715618958) (lf 16040714383) (lf 8389599349)) (node (node (lf 10404369013426501148690) (lf 2031736) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 34088551858214) (lf 68725987057741) (lf 69827176546398)) (node (lf 87046201075363972919820304) (lf 68723570745373) (lf 194620404039779) (lf 3211543)))) (node (node (node (node (lf 1409392645) (lf 3260715) (lf 1409392645) (lf 1409392645)) (lf 1351717) (lf 69823216672799) (lf 61029942616135)) (node (node (lf 1171471) (lf 3195235) (lf 1171471) (lf 1171471)) (lf 8560118005452542083208) (lf 745549) (lf 131407143362735)) (node (node (lf 47830433718291) (lf 123155906297886) (lf 47830433718291) (lf 47830433718291)) (lf 11879686313) (lf 14698602707) (lf 17114783975)) (node (node (lf 720662262378037388) (lf 139653412798566) (lf 720662262378037388) (lf 720662262378037388)) (lf 136902151184567) (lf 9298167940976811278492) (lf 17249067201))) (node (node (node (lf 2617319431) (lf 3244349) (lf 2617319431) (lf 2617319431)) (lf 125905424130181) (lf 140200686117023) (lf 9076843046387410583718)) (node (node (lf 2951623176328392572936) (lf 3309947) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 7315234853) (lf 14027432133) (lf 1153052362329948336)) (node (node (lf 87421443301511) (lf 1474612) (lf 87421443301511) (lf 87421443301511)) (lf 12550840499) (lf 47834259308566) (lf 13946306041455445753914)) (node (lf 87421577519247) (lf 9150449853405299277976) (lf 140202833862875) (lf 3252619))) (node (node (node (lf 1122313) (lf 3342661) (lf 1122313) (lf 1122313)) (lf 10846928735012546469894) (lf 35738289045536) (lf 136904835899561)) (node (node (lf 3025491222364862709779) (lf 86871619387416) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 7449468967) (lf 5302181903) (lf 2007219)) (node (node (lf 18143619751945) (lf 1572928) (lf 18143619751945) (lf 18143619751945)) (lf 101716973625493) (lf 6241869851) (lf 141304224768221)) (node (lf 53328528793617) (lf 33539064504349) (lf 1843297) (lf 3162383))) (node (node (node (lf 756688309476966532) (lf 3293521) (lf 756688309476966532) (lf 756688309476966532)) (lf 1384489) (lf 125358017388676) (lf 1135037413527748780)) (node (node (lf 10268876947) (lf 100066027552796) (lf 10268876947) (lf 10268876947)) (lf 35737416622097) (lf 53331750395921) (lf 8389566517)) (node (node (lf 120409073901723) (lf 125358687682646) (lf 120409073901723) (lf 120409073901723)) (lf 101717107957927) (lf 12839366271999406604316) (lf 141304358985967)) (node (lf 123705863954589) (lf 95509714830349899516968988) (lf 59930430972003) (lf 3244315))))) (node (node (node (node (node (lf 155653) (lf 3227941) (lf 155653) (lf 155653)) (lf 123708011454623) (lf 35738356211759) (lf 4280113054993776934948)) (node (node (lf 9887797121270329483268) (lf 3342675) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 216195324652584968) (lf 1468229558850871302) (lf 1648386740300070990)) (node (node (lf 10537345173) (lf 125354795368476) (lf 10537345173) (lf 10537345173)) (lf 11215908654132681343016) (lf 15101206733) (lf 16712114357)) (node (node (lf 33537319477269) (lf 125359358771296) (lf 33537319477269) (lf 33537319477269)) (lf 9076653869361651925158) (lf 14832853149) (lf 9445881521099733975230))) (node (node (node (lf 9463472261) (lf 3244337) (lf 9463472261) (lf 9463472261)) (lf 55528088969221) (lf 96114251527134608856825886) (lf 61029808136231)) (node (node (lf 87420906365063) (lf 3309933) (lf 87420906365063) (lf 87420906365063)) (lf 483375) (lf 1794255) (lf 16040927409)) (node (node (lf 47830433718279) (lf 139648580960286) (lf 47830433718279) (lf 47830433718279)) (lf 12953460905) (lf 1810629) (lf 16577650871)) (node (lf 990879889489035404) (lf 106115288703129) (lf 53332690001999) (lf 17249050849))) (node (node (node (lf 4764917767) (lf 3211583) (lf 4764917767) (lf 4764917767)) (lf 1026915284316102788) (lf 140200551833775) (lf 57731273498665)) (node (node (lf 7674638256168252850316) (lf 100065222246416) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11611185293) (lf 13758931085) (lf 958515)) (node (node (lf 118208171532435) (lf 138550545711156) (lf 118208171532435) (lf 118208171532435)) (lf 1482805) (lf 1843415) (lf 17114816699)) (node (lf 8191210140627843104910) (lf 8254890043) (lf 140202833862815) (lf 3326211))) (node (node (node (lf 22541666230281) (lf 3342663) (lf 22541666230281) (lf 22541666230281)) (lf 127005338443943) (lf 869299194036617376) (lf 68726792429613)) (node (node (lf 1220629) (lf 1245208) (lf 1220629) (lf 1220629)) (lf 12819243183) (lf 14966989007) (lf 2056419)) (node (node (lf 10805780631) (lf 136352327729216) (lf 10805780631) (lf 10805780631)) (lf 9002839869819446395028) (lf 14832853147) (lf 1153060609606910172)) (node (lf 35736342732817) (lf 68723839311925) (lf 53332622934048) (lf 3326223)))) (node (node (node (node (lf 1204357) (lf 3227943) (lf 1204357) (lf 1204357)) (lf 123705863938193) (lf 69823350956079) (lf 9003074085041039229124)) (node (node (lf 95118293082253) (lf 3277149) (lf 95118293082253) (lf 95118293082253)) (lf 468400752277356552) (lf 127007486173319) (lf 16040911055)) (node (node (lf 99516339626117) (lf 139648446742556) (lf 99516339626117) (lf 99516339626117)) (lf 97318524493969) (lf 1008921229322190992) (lf 2007269)) (node (node (lf 51129237020685) (lf 139653010145376) (lf 51129237020685) (lf 51129237020685)) (lf 9076653868811560468630) (lf 15101304989) (lf 141304359002361))) (node (node (node (lf 11074117765) (lf 3162419) (lf 11074117765) (lf 11074117765)) (lf 10773348923201055662084) (lf 106115691405471) (lf 495453140528185382)) (node (node (lf 113810124972175) (lf 3244399) (lf 113810124972175) (lf 113810124972175)) (lf 1532079) (lf 6241787981) (lf 17248919729)) (node (node (lf 47830836371463) (lf 1376296) (lf 47830836371463) (lf 47830836371463)) (lf 3691421747) (lf 1761367) (lf 9445854497302812360888)) (node (lf 2287540397372235497486) (lf 106115288604825) (lf 53332689936415) (lf 17249018049))) (node (node (node (lf 13355786375) (lf 3326271) (lf 13355786375) (lf 13355786375)) (lf 56628003282983) (lf 1581121) (lf 136904835916005)) (node (node (lf 1543675923) (lf 123154966773776) (lf 1543675923) (lf 1543675923)) (lf 1433647) (lf 1695823) (lf 811091)) (node (node (lf 118209782210711) (lf 117659958689846) (lf 118209782210711) (lf 118209782210711)) (lf 33538661720085) (lf 2040033) (lf 68727731888189)) (node (lf 18144022470681) (lf 16845889723) (lf 140202699579599) (lf 3227913))) (node (node (node (lf 92918464454791) (lf 3260747) (lf 92918464454791) (lf 92918464454791)) (lf 100617059360903) (lf 9445602264933327044768) (lf 15906676941)) (node (node (lf 15944596496389) (lf 126454038577176) (lf 15944596496389) (lf 15944596496389)) (lf 16040452263) (lf 13893165199) (lf 1859763)) (node (node (lf 6789122479188201341064) (lf 1835104) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 34638307680279) (lf 1810525) (lf 69827243663423)) (node (lf 53328528744465) (lf 33538661785629) (lf 9445746397716005126304) (lf 3277077)))) (node (node (node (node (lf 1409359877) (lf 3162411) (lf 1409359877) (lf 1409359877)) (lf 123708011454609) (lf 69823216705567) (lf 9003074083391570215076)) (node (node (lf 112711552966797) (lf 3211615) (lf 112711552966797) (lf 112711552966797)) (lf 6789194545579406164104) (lf 126457663250566) (lf 16040714415)) (node (node (lf 1237015) (lf 105563719991326) (lf 1237015) (lf 1237015)) (lf 11879702673) (lf 1761491) (lf 16712130791)) (node (node (lf 88521223397525) (lf 139653278580836) (lf 88521223397525) (lf 88521223397525)) (lf 136901614297269) (lf 14832738461) (lf 17249067257))) (node (node (node (lf 7231862348606289805445) (lf 3309875) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 125905692598437) (lf 140200686117047) (lf 9076870068535266394310)) (node (node (lf 927837190414786694) (lf 3252619) (lf 927837190414786694) (lf 927837190414786694)) (lf 4094042157) (lf 7315497029) (lf 1153052362330144976)) (node (node (lf 84023517546408279781031942) (lf 139649252048936) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 3691405331) (lf 52232641372183) (lf 8389615675)) (node (lf 3468267126628559273998) (lf 9150449853405433594024) (lf 69825364418639) (lf 3187075))) (node (node (node (lf 13355901063) (lf 3227973) (lf 13355901063) (lf 13355901063)) (lf 30239724199943) (lf 292768064666468384) (lf 136904835915945)) (node (node (lf 1812127763) (lf 138548129792016) (lf 1812127763) (lf 1812127763)) (lf 7449485359) (lf 5436465167) (lf 2023669)) (node (node (lf 18143619768341) (lf 136351656640566) (lf 18143619768341) (lf 18143619768341)) (lf 522446697188851732) (lf 6376104027) (lf 563017031415988284)) (node (lf 35736342749209) (lf 35738222026805) (lf 9371954918371161194702) (lf 3195149))) (node (node (node (lf 92919001325701) (lf 3211601) (lf 92919001325701) (lf 92919001325701)) (lf 819750800968704134) (lf 15369609413) (lf 15906480301)) (node (node (lf 10182728842672787832836) (lf 86871887822876) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 1450033) (lf 8781650092566125265038) (lf 8121131109)) (node (node (lf 87421711769747) (lf 2064508) (lf 87421711769747) (lf 87421711769747)) (lf 34088551858198) (lf 53332555702301) (lf 69827176546366)) (node (lf 88521357631641) (lf 95507501207548606221221916) (lf 15504023779) (lf 3277079)))) (node (node (node (node (lf 2483200005) (lf 3309867) (lf 2483200005) (lf 2483200005)) (lf 29140078370853) (lf 69823216607263) (lf 57731273252903)) (node (node (lf 43432789811215) (lf 3178861) (lf 43432789811215) (lf 43432789811215)) (lf 8560118009301034123400) (lf 745551) (lf 16040960233)) (node (node (lf 17044108140551) (lf 125354929586206) (lf 17044108140551) (lf 17044108140551)) (lf 106114751766673) (lf 14430134419) (lf 17114783959)) (node (node (lf 8117288054694580748428) (lf 138555109113976) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 101717107875993) (lf 1826911) (lf 141304358772929))) (node (node (node (lf 4764803079) (lf 3277117) (lf 4764803079) (lf 4764803079)) (lf 99517413499013) (lf 105015911309471) (lf 9076870068535266164902)) (node (node (lf 2951695233922430500872) (lf 83572547584016) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 7315365933) (lf 14832771277) (lf 1153052362061512880)) (node (node (lf 100615985504407) (lf 123157382692916) (lf 100615985504407) (lf 100615985504407)) (lf 12148170899) (lf 51682885550102) (lf 17114833147)) (node (lf 105014032031887) (lf 1531963) (lf 123710025195679) (lf 3260675))) (node (node (node (lf 13745036271623) (lf 3162439) (lf 13745036271623) (lf 13745036271623)) (lf 10847144907794660253702) (lf 35738154827808) (lf 16712016041)) (node (node (lf 10134659219) (lf 92369177608216) (lf 10134659219) (lf 10134659219)) (lf 4228243471) (lf 7449862223) (lf 2056439)) (node (node (lf 17593863946260) (lf 117660629778496) (lf 17593863946260) (lf 17593863946260)) (lf 134702591025317) (lf 6376087635) (lf 141304224653533)) (node (lf 53330676293663) (lf 68723570860085) (lf 53332690051153) (lf 3211535))) (node (node (node (lf 756688309946753158) (lf 3342673) (lf 756688309946753158) (lf 756688309946753158)) (lf 26940786663461) (lf 1630279) (lf 1957999)) (node (node (lf 99516339626131) (lf 105563585773596) (lf 99516339626131) (lf 99516339626131)) (lf 35737416605737) (lf 1513254010252525584) (lf 7852564533)) (node (node (lf 981886983818403986) (lf 126458199326806) (lf 981886983818403986) (lf 981886983818403986)) (lf 105015777091751) (lf 12839492372788972978204) (lf 141304358953199)) (node (lf 88521357598865) (lf 1564735) (lf 59930162520133) (lf 3277083))))) (node (node (node (node (node (lf 155655) (lf 3309861) (lf 155655) (lf 155655)) (lf 88521223381137) (lf 35738356211743) (lf 4280131071041755185188)) (node (node (lf 9887797121271134814221) (lf 3178845) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 468400752277372964) (lf 1468229559387742214) (lf 1648378493358686254)) (node (node (lf 99516071190661) (lf 126454307012636) (lf 99516071190661) (lf 99516071190661)) (lf 11215841098488869093392) (lf 123709085556881) (lf 16980549861)) (node (node (lf 51129505521685) (lf 126458870415456) (lf 51129505521685) (lf 51129505521685)) (lf 9076653869361651925142) (lf 139103053766813) (lf 9445881521099197104318))) (node (node (node (lf 10000343173) (lf 3260721) (lf 10000343173) (lf 10000343173)) (lf 55528894341157) (lf 96114251527134608588390430) (lf 495453140528414790)) (node (node (lf 96216999387271) (lf 3342701) (lf 96216999387271) (lf 96216999387271)) (lf 163831125229612) (lf 14631420108) (lf 17248919785)) (node (node (lf 47832447000599) (lf 98967321215016) (lf 47832447000599) (lf 47832447000599)) (lf 11879653521) (lf 1810581) (lf 9372063017957162926262)) (node (lf 1302559) (lf 136902151184565) (lf 69825498701911) (lf 17249050817))) (node (node (node (lf 4765048839) (lf 3244351) (lf 4765048839) (lf 4765048839)) (lf 1026919682631049348) (lf 140200551833759) (lf 66527500754985)) (node (node (lf 7674638256168252850312) (lf 105562780467216) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 15906218149) (lf 15906611405) (lf 1007715)) (node (node (lf 118209782145171) (lf 139650057355316) (lf 118209782145171) (lf 118209782145171)) (lf 33538661834789) (lf 2040023) (lf 16846119099)) (node (lf 8191210140627843072142) (lf 4228341811) (lf 140202699612375) (lf 3350935))) (node (node (node (lf 9739988966106397196292) (lf 3162443) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 100616656707719) (lf 1153027620231119024) (lf 1639370194458083372)) (node (node (lf 15944596496403) (lf 117657945423896) (lf 15944596496403) (lf 15944596496403)) (lf 16040468655) (lf 16040730831) (lf 2056403)) (node (node (lf 10268893321) (lf 138551351017536) (lf 10268893321) (lf 10268893321)) (lf 1098977826827436180) (lf 14967070875) (lf 1139548161054703836)) (node (lf 53328528777233) (lf 35738221912093) (lf 53332622835744) (lf 3178773)))) (node (node (node (node (lf 1204359) (lf 3260711) (lf 1204359) (lf 1204359)) (lf 123708011454621) (lf 69823350956063) (lf 9003074085041039229092)) (node (node (lf 112710479126669) (lf 3293533) (lf 112710479126669) (lf 112710479126669)) (lf 101716705222823) (lf 127008023044231) (lf 16040911023)) (node (node (lf 10537312389) (lf 92369580261406) (lf 10537312389) (lf 10537312389)) (lf 11879702697) (lf 6107619411) (lf 16443547829)) (node (node (lf 51131384569877) (lf 126459138850916) (lf 51131384569877) (lf 51131384569877)) (lf 106115288719541) (lf 123709890863261) (lf 17249067261))) (node (node (node (lf 13221601413) (lf 3195187) (lf 13221601413) (lf 13221601413)) (lf 10773348927599370608644) (lf 140200686117051) (lf 128108608413863)) (node (node (lf 96217938911367) (lf 3285391) (lf 96217938911367) (lf 96217938911367)) (lf 12483674284) (lf 7315529805) (lf 15906513073)) (node (node (lf 47832447049751) (lf 123156577386536) (lf 47832447049751) (lf 47832447049751)) (lf 3959857203) (lf 52232641470535) (lf 2056315)) (node (lf 3468132018089646800910) (lf 136902151184553) (lf 69825498701855) (lf 17248821441))) (node (node (node (lf 11208351879) (lf 3350935) (lf 11208351879) (lf 11208351879)) (lf 30239321546759) (lf 35738356260913) (lf 128108608659625)) (node (node (lf 1812111379) (lf 125353990062096) (lf 1812111379) (lf 1812111379)) (lf 3288719399) (lf 5436465223) (lf 811059)) (node (node (lf 118209782145159) (lf 123157516910646) (lf 118209782145159) (lf 118209782145159)) (lf 270245118056103956) (lf 1843353) (lf 68726792364093)) (node (lf 35736342749213) (lf 12550824091) (lf 122609976598687) (lf 3293449))) (node (node (node (lf 92919001325703) (lf 3293515) (lf 92919001325703) (lf 92919001325703)) (lf 127005875364007) (lf 1153027619828400288) (lf 15906676909)) (node (node (lf 29139004497941) (lf 136349643374616) (lf 29139004497941) (lf 29139004497941)) (lf 12819226767) (lf 16040845519) (lf 1728691)) (node (node (lf 10404368998033204142098) (lf 1867876) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 30239992635415) (lf 68725987057755) (lf 69827243532351)) (node (lf 53330676293657) (lf 68723570810925) (lf 1859683) (lf 3293461)))) (node (node (node (node (lf 2483101701) (lf 3195179) (lf 2483101701) (lf 2483101701)) (lf 8264866511433774596240) (lf 34638307647519) (lf 9003074085041038983332)) (node (node (lf 918828891648401540) (lf 3293535) (lf 918828891648401540) (lf 918828891648401540)) (lf 8560118009301034123428) (lf 126458200121478) (lf 140203773452495)) (node (node (lf 17044108140563) (lf 1294366) (lf 17044108140563) (lf 17044108140563)) (lf 106114751766697) (lf 1794259) (lf 16712130775)) (node (node (lf 86322065875085) (lf 136354877866086) (lf 86322065875085) (lf 86322065875085)) (lf 106115288719529) (lf 16980353181) (lf 141304358969537))) (node (node (node (lf 1105927) (lf 3178813) (lf 1105927) (lf 1105927)) (lf 99517145063557) (lf 106115691307167) (lf 9076870068535266394278)) (node (node (lf 44533509398537) (lf 3187075) (lf 44533509398537) (lf 44533509398537)) (lf 7315267629) (lf 7315628109) (lf 1153052362330144944)) (node (node (lf 87421443301523) (lf 100067638165556) (lf 87421443301523) (lf 87421443301523)) (lf 11289668611578937106450) (lf 51682885648454) (lf 8523833435)) (node (lf 105014166282395) (lf 9150418326558640242840) (lf 69825364418591) (lf 3195139))) (node (node (node (lf 13356032135) (lf 3260741) (lf 13356032135) (lf 13356032135)) (lf 56628540203047) (lf 35738289143856) (lf 16712016101)) (node (node (lf 3422740499) (lf 139647641436176) (lf 3422740499) (lf 3422740499)) (lf 4228243495) (lf 6375989319) (lf 2056437)) (node (node (lf 13745439023113) (lf 138550679928886) (lf 13745439023113) (lf 13745439023113)) (lf 522450545680875540) (lf 6241869907) (lf 563017030879117372)) (node (lf 53328528793625) (lf 35738222026781) (lf 8265145767599913156766) (lf 3260685))) (node (node (node (lf 92919001391241) (lf 3244369) (lf 92919001391241) (lf 92919001391241)) (lf 1035923583082487942) (lf 13758931077) (lf 139104127590573)) (node (node (lf 10182836931262867980292) (lf 92369446043676) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 35737416622121) (lf 1712209) (lf 8121131061)) (node (node (lf 102815008792731) (lf 2080894) (lf 102815008792731) (lf 102815008792731)) (lf 30239925518358) (lf 68725987057693) (lf 69827176415294)) (node (lf 88521357631633) (lf 95509714830349899919622172) (lf 15436906723) (lf 3293463)))) (node (node (node (node (lf 4630683653) (lf 3326251) (lf 4630683653) (lf 4630683653)) (lf 55528357437477) (lf 96111964126363120197550110) (lf 61029808365639)) (node (node (lf 9961593097067841052678) (lf 3195245) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 8560118009301034107016) (lf 181425459019852) (lf 17248936173)) (node (node (lf 30238650343447) (lf 126454441230366) (lf 30238650343447) (lf 30238650343447)) (lf 12953460909) (lf 14698569875) (lf 17114783927)) (node (node (lf 990879889489084564) (lf 139654620758136) (lf 990879889489084564) (lf 990879889489084564)) (lf 136901614297257) (lf 53332690034775) (lf 17249050873))) (node (node (node (lf 1543626759) (lf 3309885) (lf 1543626759) (lf 1543626759)) (lf 125906229502117) (lf 140200551866551) (lf 9076870067985174806694)) (node (node (lf 6493974569610265067656) (lf 85771570872336) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3984766962290204639244) (lf 15906513101) (lf 1153051262549885104)) (node (node (lf 100615582834823) (lf 125356405981236) (lf 100615582834823) (lf 100615582834823)) (lf 12550856883) (lf 14430036119) (lf 16980599003)) (node (lf 7010483411371519295630) (lf 4228358203) (lf 140202833862871) (lf 3285391))) (node (node (node (lf 22541666164743) (lf 3211591) (lf 22541666164743) (lf 22541666164743)) (lf 10847144912193109417990) (lf 106115691389105) (lf 1117020816129425576)) (node (node (lf 12013707411) (lf 98966247473176) (lf 12013707411) (lf 12013707411)) (lf 7449600047) (lf 7449731087) (lf 2023651)) (node (node (lf 13745371906056) (lf 123158187999296) (lf 13745371906056) (lf 13745371906056)) (lf 828761849185206420) (lf 8255168603) (lf 9445872513900345131228)) (node (lf 18143888220177) (lf 68723570860061) (lf 53332690051105) (lf 3244303))) (node (node (node (lf 756688309946753156) (lf 3162451) (lf 756688309946753156) (lf 756688309946753156)) (lf 22542605918217) (lf 56630687948871) (lf 69826438291535)) (node (node (lf 10537312403) (lf 1277980) (lf 10537312403) (lf 10537312403)) (lf 26941055115281) (lf 15101206735) (lf 16980582645)) (node (node (lf 981886983952621714) (lf 136353804124246) (lf 981886983952621714) (lf 981886983952621714)) (lf 101717107859607) (lf 15101305051) (lf 140203773386943)) (node (lf 106113677910169) (lf 35738356244535) (lf 59930162520101) (lf 3326241))))) (node (node (node (node (node (lf 141838207991812) (lf 3162407) (lf 141838207991812) (lf 141838207991812)) (lf 106113677893785) (lf 69823350956087) (lf 128108474179749)) (node (node (lf 9887797121271134789636) (lf 3195229) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 468396903785332744) (lf 127008023109831) (lf 1648386740299874350)) (node (node (lf 10268876933) (lf 136349911810076) (lf 10268876933) (lf 10268876933)) (lf 11215908654132681342992) (lf 14027432081) (lf 2072821)) (node (node (lf 51131384602653) (lf 136354475212896) (lf 51131384602653) (lf 51131384602653)) (lf 9076626847213796245654) (lf 15101305037) (lf 9445881518900173848766))) (node (node (node (lf 11074084997) (lf 3309873) (lf 11074084997) (lf 11074084997)) (lf 55528894275589) (lf 96114251522628260181950494) (lf 495453140528414758)) (node (node (lf 113809185431687) (lf 3162479) (lf 113809185431687) (lf 113809185431687)) (lf 1433773) (lf 1679437) (lf 15906709713)) (node (node (lf 47830836371475) (lf 100066832859176) (lf 47830836371475) (lf 47830836371475)) (lf 12953460881) (lf 1613973) (lf 2039929)) (node (lf 34636831121431) (lf 101716973658265) (lf 53332690001951) (lf 141304224555201))) (node (node (node (lf 10134560903) (lf 3277119) (lf 10134560903) (lf 10134560903)) (lf 1368103) (lf 140200551768223) (lf 66527500738601)) (node (node (lf 7674638256168252833928) (lf 1179664) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 15906218125) (lf 14832738445) (lf 1007699)) (node (node (lf 100615985488007) (lf 105565330604086) (lf 100615985488007) (lf 100615985488007)) (lf 33538661834773) (lf 1761433) (lf 2072701)) (node (lf 8191210140077751713934) (lf 4228341787) (lf 122610245099679) (lf 3178761))) (node (node (node (lf 9740061023700435124228) (lf 3195211) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 127005875314855) (lf 1153027620231119008) (lf 1639378441399271468)) (node (node (lf 29138736029715) (lf 123155503644696) (lf 29138736029715) (lf 29138736029715)) (lf 12819226791) (lf 14966972615) (lf 2056371)) (node (node (lf 10805780617) (lf 139650862661696) (lf 10805780617) (lf 10805780617)) (lf 1098979476296204436) (lf 16846119067) (lf 1153060609204256988)) (node (lf 53330676293661) (lf 68723839311917) (lf 53332488618016) (lf 3195157)))) (node (node (node (node (lf 9798992004) (lf 3309863) (lf 9798992004) (lf 9798992004)) (lf 106113677861009) (lf 34638576148511) (lf 8707908163813707907236)) (node (node (lf 95118293049477) (lf 3342685) (lf 95118293049477) (lf 95118293049477)) (lf 101716168335497) (lf 126458200178887) (lf 17114718415)) (node (node (lf 12147990677) (lf 98966650126366) (lf 12147990677) (lf 12147990677)) (lf 106114751783057) (lf 5839151123) (lf 2007221)) (node (node (lf 51131384569869) (lf 136354743648356) (lf 51131384569869) (lf 51131384569869)) (lf 101717107974313) (lf 139103322218653) (lf 141304359002337))) (node (node (node (lf 11074183301) (lf 3227955) (lf 11074183301) (lf 11074183301)) (lf 99517413531813) (lf 106115691372719) (lf 127008828350631)) (node (node (lf 113810124955783) (lf 3309935) (lf 113810124955783) (lf 113810124955783)) (lf 1417261) (lf 5436448781) (lf 17248886993)) (node (node (lf 47832446984199) (lf 125355600674856) (lf 47832446984199) (lf 47832446984199)) (lf 3557187603) (lf 52232641470487) (lf 8523849851)) (node (lf 3468267126628559306774) (lf 136902151184537) (lf 69825364451415) (lf 9482770506747171569856))) (node (node (node (lf 13355835527) (lf 3178821) (lf 13355835527) (lf 13355835527)) (lf 56628540153895) (lf 35738356260897) (lf 16712016103)) (node (node (lf 3422724115) (lf 126453501706256) (lf 3422724115) (lf 3422724115)) (lf 4228259887) (lf 6376005711) (lf 679987)) (node (node (lf 7895918115861830975622) (lf 125356540198966) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 522450545680990244) (lf 2039961) (lf 563017031416119388)) (node (lf 53328528793629) (lf 16845856923) (lf 140202699579551) (lf 3326217))) (node (node (node (lf 84122371432581) (lf 3342667) (lf 84122371432581) (lf 84122371432581)) (lf 127005338427527) (lf 1613893) (lf 16980484301)) (node (node (lf 29138736029701) (lf 138548666662936) (lf 29138736029701) (lf 29138736029701)) (lf 16040583343) (lf 14966972559) (lf 9224480056518695862450)) (node (node (lf 10404369013426366930962) (lf 1884262) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 34638307581975) (lf 53332555816989) (lf 69826438225983)) (node (lf 53330676293649) (lf 68723570810909) (lf 6913040483) (lf 3162391)))) (node (node (node (node (lf 4630585349) (lf 3244331) (lf 4630585349) (lf 4630585349)) (lf 8265006124671490523280) (lf 69823216672815) (lf 1892455)) (node (node (lf 918828892453707908) (lf 3318163) (lf 918828892453707908) (lf 918828892453707908)) (lf 8560081976655523119240) (lf 647245) (lf 140203773452463)) (node (node (lf 30238247673875) (lf 117658348077086) (lf 30238247673875) (lf 30238247673875)) (lf 97318390276241) (lf 1728659) (lf 16712130743)) (node (node (lf 121506572230797) (lf 138553901154406) (lf 121506572230797) (lf 121506572230797)) (lf 106115288719513) (lf 139103053652125) (lf 17249067233))) (node (node (node (lf 1543577607) (lf 3195197) (lf 1543577607) (lf 1543577607)) (lf 125906229469349) (lf 140200686117039) (lf 8781695141208057757862)) (node (node (lf 1771031555610981269512) (lf 3219847) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 4094009381) (lf 6241755149) (lf 1071986469257216176)) (node (node (lf 100615582834835) (lf 105565196386356) (lf 100615582834835) (lf 100615582834835)) (lf 12282405043) (lf 51682885648406) (lf 8523833403)) (node (lf 122606352326811) (lf 9150449853405433495704) (lf 105785658223678075989245982) (lf 3227907))) (node (node (node (lf 7305658333200028598407) (lf 3293509) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 56628540137479) (lf 35738289143840) (lf 15638241449)) (node (node (lf 5570224147) (lf 85772107743256) (lf 5570224147) (lf 5570224147)) (lf 3154436111) (lf 7449731143) (lf 2007267)) (node (node (lf 18143619768329) (lf 139650191573046) (lf 18143619768329) (lf 18143619768329)) (lf 101716973740181) (lf 8255152219) (lf 563013732344234044)) (node (lf 35736342749201) (lf 68723839311931) (lf 9371950412022486253726) (lf 3326221))) (node (node (node (lf 684626317392527492) (lf 3260753) (lf 684626317392527492) (lf 684626317392527492)) (lf 1035927981531652230) (lf 15369543813) (lf 130307497500845)) (node (node (lf 99516071190675) (lf 98966515908636) (lf 99516071190675) (lf 99516071190675)) (lf 26941189333009) (lf 53331750412305) (lf 8389566565)) (node (node (lf 120407194837147) (lf 123159664394326) (lf 120407194837147) (lf 120407194837147)) (lf 34088551759894) (lf 68725718491165) (lf 69826371108926)) (node (lf 106113677910173) (lf 95509714816837451367415836) (lf 1876069) (lf 3326231)))) (node (node (node (node (lf 4630814725) (lf 3178801) (lf 4630814725) (lf 4630814725)) (lf 29139809902597) (lf 96114251527134608856891438) (lf 61029808365607)) (node (node (lf 9961593105863934074886) (lf 3244397) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 385069) (lf 1695949) (lf 16040960209)) (node (node (lf 47830836387863) (lf 136350046027806) (lf 47830836387863) (lf 47830836387863)) (lf 11879686289) (lf 1810643) (lf 16577781975)) (node (node (lf 990879889489084556) (lf 139654889193596) (lf 990879889489084556) (lf 990879889489084556)) (lf 136901614297241) (lf 69825498701915) (lf 141304224751841))) (node (node (node (lf 2617368583) (lf 3326269) (lf 2617368583) (lf 2617368583)) (lf 125906229436549) (lf 140200551866527) (lf 1908841)) (node (node (lf 7674566190327676371080) (lf 86871082516496) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11879686309) (lf 14832738501) (lf 1007733)) (node (node (lf 118209782161559) (lf 126455917625396) (lf 118209782161559) (lf 118209782161559)) (lf 12282388627) (lf 16577650839) (lf 16980598971)) (node (lf 8191075032088930599054) (lf 4094124083) (lf 140202833862863) (lf 3293443))) (node (node (node (lf 13745036271621) (lf 3227975) (lf 13745036271621) (lf 13745036271621)) (lf 100617059377319) (lf 106115691323553) (lf 1941613)) (node (node (lf 10403111059) (lf 100065759117336) (lf 10403111059) (lf 10403111059)) (lf 4058562945784431820814) (lf 4058707078566841466894) (lf 2023635)) (node (node (lf 17593863946248) (lf 125357211287616) (lf 17593863946248) (lf 17593863946248)) (lf 1098979476296319140) (lf 6376087579) (lf 1153060609606975724)) (node (lf 35736342732825) (lf 35738221977645) (lf 53332555735073) (lf 3260687))) (node (node (node (lf 1155085) (lf 3277139) (lf 1155085) (lf 1155085)) (lf 26940786663433) (lf 56630687883271) (lf 69826438291503)) (node (node (lf 12147925139) (lf 117658213859356) (lf 12147925139) (lf 12147925139)) (lf 35737416605713) (lf 123709085573265) (lf 16712114405)) (node (node (lf 1286173) (lf 138552827412566) (lf 1286173) (lf 1286173)) (lf 105015642742935) (lf 123709890977949) (lf 9445881521099734106334)) (node (lf 106113677910161) (lf 35738356244511) (lf 4280131071041755430980) (lf 3178789))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xf843b28595120d 0xe0437083889343 0xd7436c83668703 0xe2619b838486bb) (w 0x42c4d1c23506b9 0x269e3978774934b 0x10dc15649a98832 0x1b1c3ba442d885a)) (q (w 0x26b626180949357 0x1d8e3b386d50ec5 0xd823b3c5a70a75 0x1b341ba49af8746) (w 0x16b44d449b18c52 0x130c25f81a09367 0x1740308006936b 0x183c36b8614936f))) (q (q (w 0x105c12483708c1f 0x1ffc40b822b054a 0x1ec43db87b30f72 0x1bac31a4615800e) (w 0x29c06049b98dc2 0xdca4ddc4a5012e 0x1b3c29b49bd8d92 0x27061958372937f)) (q (w 0x1cec3ae49c3825a 0x1cbc3a949c58e0e 0x4d409c800e938f 0x272e07683509393) (w 0x273636786c107c2 0x20323b3c11f0ecd 0x1b6c3ae480d915a 0xe9c1d18928939f)))) (q (q (q (w 0x10ac21a82ac93a3 0x27562f7862493a7 0x238c4ebc54f12e1 0x1cec3c8876093b3) (w 0x277645b886693b7 0x222c450c8ad1141 0x8440fe891893bf 0x278e39d876093c3)) (q (w 0x23c44f2c70f13b5 0xab24f3c8e111de 0x15344b549e9888e 0x27b621c878293d7) (w 0xe124f7c4450701 0x251a4f8c71d088a 0x249a4f9c9290736 0x27ce4f983970756))) (q (q (w 0x237c46d839511c1 0x1c8c1c249f393e6 0x27de363877093eb 0xe8447049f98a6a) (w 0x1d7a4e8c9d111b6 0x101c3ba49fb8e76 0x1ef63de87de93fb 0x23ca3efc78f13c5)) (q (w 0x1fc409849ff840e 0x280e0f981bc9403 0x23da502c22f0559 0x1b841b04a078212) (w 0x282e18a82ac9413 0xb5e16d82d706e1 0xd4a16dc32308d9 0x1b0c1a64a0d8656))))) (q (q (q (q (w 0x42449c434d86aa 0x1b0e334876286ab 0x21b23e0c7c10fe9 0xa9424e881b112e) (w 0x283e34882ac8feb 0x284607f833b06c1 0x27e2509c0ff001d 0x119226cc4d909ba)) (q (w 0x8bc1ae44dd8646 0x2856384876093f3 0x285e0fe843908d5 0x64450cc56b0ec1) (w 0xa943e2881c9437 0x287638e8384903b 0x10c450fc2650701 0x288e36686029443))) (q (q (w 0x110c512c6710559 0x1cfc1564a27887a 0x283637a8a0c9453 0x24d2503c103140d) (w 0x249a492c9250736 0x249649283a70722 0x4c43fbc7c50fed 0x28b615f82ac9457)) (q (w 0x165e2cb866f0ec5 0x28522a4c54912d1 0x28c62ca8a2f8e76 0xab2519c25f0701) (w 0xc8c14e4a35887a 0x28e632f8762946f 0xa9251dc7350ee9 0x1b643ae481b9036)))) (q (q (q (w 0x28fe191846a947b 0xe1a520c9ab0a6d 0x1c241b04a438e46 0x81c2364a45866e) (w 0x29262438968948f 0x292e2ba83ef0ea5 0x1ada509c1111425 0x101c1b84a4d8cf2)) (q (w 0x15962b285d2949f 0x174e0e281bd09ce 0xd3a3a2c7450ddd 0x2362528c6f907de) (w 0x27744544a5383b6 0x102c52ac685093a 0x2966206845894af 0x1cec3bf4a5b83b6))) (q (q (w 0x297e45987b694bb 0x21a2530c007102e 0x297e24e800714be 0x1dc4531c40b0d09) (w 0xd3a532c72f134e 0x1b143004a678656 0x29ae2d2853494d3 0x29b60bb85850ad1)) (q (w 0x1f0a537c32b06e1 0xcec07047c38f8a 0x1f4445a88648f8b 0x1bba538c087093a) (w 0x1cb43ba4a73867a 0x29de110828494eb 0x29ba53cc33d0559 0x10a42334a7b880e)))))) (q (q (q (q (q (w 0x138433984a494fb 0x1aca53fc6bb0d6a 0x115a359c6bb0582 0x2a0e0f68a8187c6) (w 0xab2542c7010e55 0x1dfc1708a878e86 0x138427386bb0d66 0x15438985450922)) (q (w 0x116a544c6310c5a 0x49429d4a8b87c6 0x1aea547c5a5151b 0x2a4e2488a9189c2) (w 0xe6454ac27305c2 0x15454a4a9780aa 0x1aec179845a952b 0x1244318862d09c2))) (q (q (w 0x7b402a893907c6 0x2a5c54a839312b2 0x2a4a54ac62d0c62 0x18c402a8a95051a) (w 0x2a5647185450c5a 0x2a1254bc11302bd 0x2a563168713152a 0x2a663dc87b7000d)) (q (w 0x119254dc6ff0c15 0x38254ec2e705c2 0x12f433c4a9f8ace 0x70233cc6b50d76) (w 0x18c0af4aa182ea 0x2a9628c87449547 0x56a553c81d1161 0x12cc3a74aa98226)))) (q (q (q (w 0x2ab653c83849557 0xcdc1af4aaf84da 0xcf41e586ee9563 0x2ace13682ad155e) (w 0xab255ac33b001d 0xfec3b94ab784c6 0x298653082a49573 0xa9255dc65f0e9d)) (q (w 0x1b341b84817902e 0x24ac1338948957b 0x2b0636285fe957f 0x2ad2434c8690939) (w 0x2ad61b38361046a 0xab4139873f14e5 0x1aec35982e1051a 0x15a60bb8568851b))) (q (q (w 0xd82539c7410b92 0x22c1644ac3805e 0x2b1e1c98ab0958b 0x1ede3dc87b7136d) (w 0x18323dcc3930711 0x4741bb49b78cea 0x7b40f088fa9593 0x2b3636487749597)) (q (w 0x1ec63d987b1000d 0x178a3d9c4191591 0x44c29d4acf83c2 0x1d042e4878895a3) (w 0x2b562cd85e295a7 0x56a56bc12102bd 0x1cec3c04ad981c6 0x2b7608f891095b7))))) (q (q (q (q (w 0x1d8256fc5450921 0x1004553451f8a3e 0x1dc43ba82dd0d0a 0xa34372851e95c3) (w 0x154295849109c2 0x1bf4316872b0c5e 0x25a2146c7130c62 0xa36146851f8a8a)) (q (w 0xa32317c32b06e9 0x145c007428d8f3a 0x1c0c1d48ab495c7 0xdd255ac0551426) (w 0x1842572c5390d9e 0x8fc5264ae788ee 0x1b3c29c4a4d801e 0x18b43948a9295d3))) (q (q (w 0x2932549c0550c62 0x1c0c1b0835d0676 0x284c318862d1526 0x127c17082a7051a) (w 0x1542a2849109c2 0x293619b83608c5b 0x2ad431682730726 0x18b638180551426)) (q (w 0x582549c5a50bc5 0x7dc2314ab581de 0x2bb60b9819c95d7 0x30a577c0550921) (w 0x1b243a94af18116 0x245257ac35115e7 0xc7c0614af7823e 0x2bee3d5895895f3)))) (q (q (q (w 0x23ca57ec28d12e5 0x16944ba4aff8342 0x25d2524ca491603 0x1d4c3978b038f26) (w 0x2c1657e86f907c6 0x2c1e28b833f0ddd 0x219c45b88a914c9 0x185c4ba8a49093a)) (q (w 0x15c42b687930996 0x382524cafd160a 0x2bf607e8a6582e6 0x24e2582c517067e) (w 0x18b657d862d1492 0x25ca524c43f0f11 0x2b7c146862d152a 0x1aea146c54f00aa))) (q (q (w 0x1e844ac462d8f3a 0x2c260bb819c952b 0x2c2e44b887909f5 0x1bba586c1cf0bc5) (w 0x224a1e6c3cf079a 0x27762db849d13ba 0x2ca524c7431491 0xc0422d40b385d2)) (q (w 0x2c463638534961f 0x1caa544ca8912e9 0x116a589c7030726 0x2a2258ac3e903be) (w 0x10343ba4a899606 0x1b343004b038b6a 0x12f435a4b1786a6 0x1b2c31244bd8d76))))))) (q (q (q (q (q (q (w 0xc6c2164b198a72 0xd7a58dc46708da 0xb043af86e7057e 0x2c7e05480c4963b) (w 0x1c4c32585f30c71 0x2c004814e9643 0xcdc5618ac69647 0x2c960a2800e9587)) (q (w 0x2c9e23682bf06b9 0x2142594c063118d 0x2cae4398851916e 0xaa419c824306bd) (w 0x14c02a8386965b 0x19f433f87f4965f 0x2cce36586289663 0x26a259ac5f30c69))) (q (q (w 0x29f41564b378b6a 0x29f6236831d0622 0x119c236831d13a5 0xb8409e82749673) (w 0x18f259dc383070a 0xe1a59ec67b08f6 0x274a59fc2470226 0x2d06233846d0636)) (q (w 0xd825a1c0a905e1 0x9b41c14b458dce 0x2d2637889c6968f 0xab2599cb330a71) (w 0x5d41e84b4b8852 0x1c742198382969b 0x94013835c969f 0x2d460ba819c804b)))) (q (q (q (w 0x9ca5a9c64512dd 0xdfe173837f00a2 0x28b25aac6690ebd 0x12c31c4a2d85c6) (w 0xd9c19c8a2c96af 0x7121b3c46d06c2 0x1b8c3c04b598b36 0x1b5c375835e96b7)) (q (w 0x1b5c375836296bb 0xb96172878096bf 0xe1a3e1c7c3000d 0x2a40e24b6184e2) (w 0x28d62218a3496c7 0x2d96386823f06c5 0xcdc1c482e7070d 0x1b6c39f82ad16cf))) (q (q (w 0x2dae2f7862696d3 0x18a25b6c02b0345 0x1cbc5814b6f8bde 0x10cc38e838896e3) (w 0x2dd6543878096e7 0x2dde024804d0179 0x2de610189d308d5 0x18ca5bdc0510705)) (q (w 0x1cbc3b94b7d8be6 0x1e0c3488a8696ff 0xfa447e4b818f0e 0x27a45c04b8392e6) (w 0x2e1638c86891492 0x184a5c3c31d08d9 0x10fc3c14b898dc6 0x119a5c5ca87055a))))) (q (q (q (q (w 0x1b6c3c3436786ce 0x16d44d347858f0a 0xac16182428f0f 0x26b601689ac971b) (w 0x2b1a059c04d0165 0x1c5c3dc4ac78e06 0x2c4e38b8b128f73 0x28825b9c38d16e5)) (q (w 0x1c144db4a21828e 0x2b0e1c98ac2936f 0x2aba573c70b15cd 0x7fc5a04aaf8e42) (w 0x268638389a09683 0x2c3226cc5b309b1 0x1c845594b0d8aea 0x1efe3df80069567))) (q (q (w 0x1a3dac7b5000d 0x204c15240078f76 0x204e40a82a48f77 0xcd2152c8190549) (w 0x20c419a4815905e 0x20b641683349033 0xcd2417c8330669 0x219424e43359056)) (q (w 0x20c6433849c9057 0x1272419c86b0939 0x21bc24e486590da 0x219e4408510893b) (w 0x1442435c87f0a21 0x21f4288486d9106 0x17c644c85f08a23 0x210239cc8b90e71)))) (q (q (q (w 0x22d43ec4841916a 0x1fbe45a87ee8fb3 0x216a403c8b5100d 0x22d4448485b916a) (w 0x21f645a88a690df 0xcd23ddc8b50f75 0x22d44154335916a 0x144645a85109057)) (q (w 0x1f9a3e9c8b70fa5 0x22dc40047e7916e 0x20de45b88369003 0x227243fc8b7110d) (w 0x22dc3da4881916e 0x204e45b88128f6b 0x20c2416c8b71059 0x22dc2f84831916e))) (q (q (w 0x1f2e45987ca8be3 0x200a3f4c8b30fd1 0x22cc40548039166 0x214e45988529017) (w 0x205242fc8b310bd 0x22b442a48159166 0x1f5645687d490ab 0x21da412c8ad1049)) (q (w 0x22b40034877915a 0xa9645682a4800f 0x1f32419c8ad1065 0x225c3f047cd912e) (w 0x1fb644b87ec8fc3 0x218242bc89710ad 0x225c43c4861912e 0x220e44b888c90f3)))))) (q (q (q (q (q (w 0x1efa443c8971129 0x225c43247bf912e 0x219e44b886690cb 0x1f8a425c84d1095) (w 0x213440847e3909a 0x1f3e42687ce9023 0x1f5a41fc84d107d 0x21343fe47d7909a)) (q (w 0x20a642688288ffb 0x2b0a426c3951441 0x1c2458e488d8e06 0x225655783809123) (w 0x2c5a44bc0091375 0x88430248998442 0x884511834e913b 0x22b6323896c914f))) (q (q (w 0x22ce197832d14c1 0x22d61a68351043e 0x3a453c6fb114d 0xdca45bc13d026e) (w 0x26ee20288b9825a 0x99c510c7210c71 0x2abe20c89c29447 0x2872561c32b06a1)) (q (w 0x103422b4a1d946a 0x2c761f0845a962f 0x1fd25c7c3e1162d 0x180c15a8b918966) (w 0x8d41b14b938c02 0x2e5e36a8b44972b 0x26425ccc265001d 0x25225cdc6f10de6)))) (q (q (q (w 0x24f25cec915080a 0x1d8a5cfc6f30dea 0xc6c5a54ba18b2a 0x2d2e2368467061e) (w 0x1dca5d1c46f0a51 0xbc1af4ba58cf6 0x2cb65968339174f 0x119c44882e3055a)) (q (w 0x68a448c36708da 0x1b143a74ba9971a 0x28a25d5c6f70c02 0x28a63b187610582) (w 0x2eb6125825114c1 0x22425d7c73b0f05 0xb1412148918e12 0x1b9c1af8361005e))) (q (q (w 0xd82017c7630ec2 0xab2596c339165a 0x2a6218dc31b061e 0xfec2314bb1822e) (w 0xa1410e881a9767 0x2ed620b836f0822 0x58251dc59f1475 0x93c5b54bb781d6)) (q (w 0x2eee2d085e29773 0x1cfc5dec3391699 0x57c1b78288977f 0x2f0e08b8a5e9783) (w 0x15ac5e2c72d0ec1 0x29b25e3c5e10eea 0x29b639e85c70a32 0xcec28d814301c1))))) (q (q (q (q (w 0x230a070c0fb02e6 0x1efc5da4bc98636 0x56c030805d022e 0x1c3f94bb59782) (w 0x82447c4bcb8266 0x4843e14bcd9186 0x2f461998372979f 0x10c41c24bd3822e)) (q (w 0x1c8c19b838d0296 0x2f5e124881697ab 0x118c1c081c91551 0x23e45df891097b3) (w 0x119c234838d1792 0x7240f081d503d6 0x2f6e2cf85e2977f 0x2cfe1428b3f02b5))) (q (q (w 0x10925eec71b175d 0x2442210c4210546 0x248a212c9570872 0x109621284310866) (w 0x2ac25efc11502b5 0x1b3c1b94be1871a 0x2f9639f876097c7 0xfdc5f3c2a51075)) (q (w 0x173c21c8bdc97d3 0x1c3f54beb8f22 0x2f6e2b78bda97db 0x25a5f7c2bf0485) (w 0x4740af4bf18986 0x1804111847097e7 0x2cfa5fac6f30bfe 0x2ac41b0821901c6)))) (q (q (q (w 0x2cfe3918337071a 0x6425fbc6c517e9 0xc423c4bf981ca 0x1b9c260836517f7) (w 0x43c3b087630a52 0x2ff628987090b2a 0x2ffe08b80e502b5 0x100c5e087b7102d)) (q (w 0x116c1f2845907fa 0xaec5f447b797fe 0x2fee2608bfa9803 0x1d82601c24f0c51) (w 0x3943df4c05898a 0x30263648370980f 0x11a2605c24d06e9 0x22c05e4c0d8872))) (q (q (w 0xe341c24c0f8146 0x2b2c5ea88f89823 0x2f544a44c1383c2 0x305e2098774982b) (w 0x306602e811b02bd 0x306e0ff8bd51185 0xdd45d8c1211761 0xccc07a815c983b)) (q (w 0xa1c1118c1d06d6 0x4741b9436b8fd2 0x57c0758bce983f 0x23ca5e7c16117fe) (w 0x304e0f081d51826 0x30863dd883507e5 0xdac1b84c238786 0x1804140827b102e)))))))) (q (q (q (q (q (q (q (w 0x309636486c50e66 0x309e21182a5108d 0x17bc12e4c29877a 0x1d5c611874e9857) (w 0x30b61fd84689847 0x130c617c02d08f1 0x1c3c08781a30a52 0x1d4c39889dc9863)) (q (w 0xef43b94c339692 0x30d643289dd1036 0xa2c302806108e1 0x30e63998752986f) (w 0x1c6c3c44c3b87ba 0x2c960a68b24987b 0x30fe16782d30ee5 0x310616782d30eed))) (q (q (w 0x2e92621c79113f5 0x19c44e94ba58e5a 0x311e33d86b8988b 0x2f72624c11b14bd) (w 0x312e6218671085a 0xcdc1db4c4d8f4a 0xa1a627c35d06ca 0x314602e815f0082)) (q (w 0x2082629c6710859 0x315618386671102 0x199a62bc2b5095a 0x12b462cc82b1136) (w 0x1841434c5b856a 0x317e3d28bfc98bb 0x318633889d308d1 0x23f2631c1ed12b1)))) (q (q (q (w 0x30c2632c1e118be 0x319456585130b2a 0xad462c4c658392 0xb346048c3e98cf) (w 0x1e646064c09859e 0x31a63428770981b 0x207a635c6c50bde 0x31be1838c6d8f76)) (q (w 0x25ca638c01d0c09 0x2e9435c4c6598ca 0xfec4e986710ebe 0x21c25d2c7a508d2) (w 0xdc2639c4fb1056 0xac413d8c6f0822 0x12a42ff86050d9a 0x1b3413d837098eb))) (q (q (w 0x2e9263bc5ff0c0a 0x31ca63cc4f505e6 0x306c6048c5718ea 0x112c38486f318f2) (w 0x31e615a866698eb 0x31ee23887c310b1 0x88c52f4c7d803a 0x48462c8c7d0c0a)) (q (w 0xe341b04c7f8196 0x167c63f4c81866e 0x2d0e2208b4298ff 0x1a24641c78d14b9) (w 0x32164a889570e3e 0xdd2643c445175d 0x582644c15f04fe 0x1843028c8b803a))))) (q (q (q (q (w 0x45c09087b50446 0x31e45fa86cd1912 0x13ec43988511102 0x224c2db4c8d8de6) (w 0x306c5d248938f6a 0x24525d2c7091222 0x31d448a4c8f97aa 0x31d62d6859f099e)) (q (w 0x5840af8c7f1291 0x31d403182fd09f2 0x133c37985ad191e 0x31fe626895698eb) (w 0x179c63a8c4d12e9 0x313638485e30b36 0x25bc39e84870949 0x15042f685ef0dde))) (q (q (w 0x12a439183370bfe 0x316c289814b094e 0x1bcc48a8c731292 0x1fdc24e4c758e12) (w 0x31d23fbcc510266 0x167c2d684cf0b36 0x101c2548c7698eb 0x1bcc4ac8c7318b6)) (q (w 0x31d62cf84cf18ea 0x17d2647c30112b1 0x297419b86ef0d12 0x144c39d871b0f1a) (w 0x1c244ba89491923 0x251c64889669927 0x205440b4c918e12 0x166c6494c95878a)))) (q (q (q (w 0x31da64bcc8f18ea 0x12a4256878307f6 0x32343c6873b0e36 0x258263bc6f312ea) (w 0x297433d86891772 0x32664b3878d0e36 0x323c63a8c77192d 0x178c267859b189a)) (q (w 0x1dca626cc650bce 0x31d639b8c658d0a 0xe3463bc43308c9 0x1b343144c978f32) (w 0x312662489dc9937 0x1272626cc4d12e5 0xacc33083071052 0x167c2d4874f187e))) (q (q (w 0x3276379872f1692 0xe344ab8c0d1221 0x256464fc42508c6 0x32860ea81ed0392) (w 0x328e16782cd06ed 0x54c09080211531 0x2142fd85fd02ae 0xefc3e986d106e6)) (q (w 0x31bc5e988211046 0x8615a8c29060e 0x4840038223050d 0x2f4c1bb883b02ae) (w 0xa8c16782cd07e6 0x30cc398855b0042 0x1bcc15a866113ba 0x17ee1678370810b)))))) (q (q (q (q (q (w 0xacc3648c2504f6 0x30963ab874f1756 0x846148bd30a21 0x31bc40f87330ea6) (w 0x8633082b5060e 0x88c1f98a991071 0x48436482870ea6 0x2f4c1bb837102ae)) (q (w 0x329615182cf059a 0xad4042849b0042 0x327465086f3184a 0x7840f681d503d6) (w 0x31ca042c2f30686 0x19842cf85e7099e 0x3096379872f0e9e 0x43fa83dd01e9))) (q (q (w 0x20cc3f287f30266 0x5840af80cb1056 0x133c1a18c2500c6 0x30fc2cf85ad0bce) (w 0x1d3c3308b490566 0x1dca612c6f30e5e 0x112c22687af188e 0x1cbc3b4874705e6)) (q (w 0x311e2f786d08f5f 0x30d41988ca78d0a 0x21ac43288af0fea 0x5840af80cb1066) (w 0x30943d78c9d00c6 0x30fc159865f0cc2 0x2d242d6859f0e9e 0x13d437985d90e5e)))) (q (q (q (w 0x1d5a3d7c5e7099e 0x30d63318c258566 0x13ea64ec3d71871 0x1ccc43c874f0cc2) (w 0x30d41838c6f104e 0x32a62f384cf0de6 0x13ec439882d0da1 0x57c14380cb0bfa)) (q (w 0xfca416c34302c2 0x20dc3da808317f2 0x17427d88730fa6 0x21d427d47d380c2) (w 0x45c11181211532 0x1f4c0af8287105a 0x1cc42ad855f0e9e 0x1bcc1a189dd1866))) (q (q (w 0x1684639482d899e 0x179c267882d17f3 0x12a4560874e905b 0xb344164cab8cc2) (w 0x32ac61a8ca90546 0x20b637980850bce 0x32ac2678b0b1035 0x32a63798c9d0bce)) (q (w 0x32a2595cb2b09f5 0x21461a882d05ea 0x17f4368482d8de6 0x2fb65f680f49953) (w 0x2454656c1f71819 0x30ec657c97511fa 0x20646544cb18de6 0x3ac54c812118a2))))) (q (q (q (q (w 0x156c619874f07e6 0x221c41a85b70e62 0x206c3dd82a5102e 0x32c37983431962) (w 0xa1c61586029033 0x2194624880f0446 0x168408e811b18fa 0x57c0658c8f1032)) (q (w 0x18c18082f702c2 0x133c3d78cab105a 0x30d417980850bce 0x31ba042c6f3189a) (w 0x2d244d38c41077a 0x244c2e789668f5f 0x20b610c8c4e9033 0x21e427d849b0041))) (q (q (w 0x30d41838c23104e 0x8461a8ca48043 0x7ac0ea81ed03c2 0x7ac3d78ca11956) (w 0x2142f185e103da 0xbcc1a18c4d186a 0x32144aa40218de6 0x1ebe0218628810b)) (q (w 0x209e16982cd16d5 0xcc43da81211911 0x221e1838c6f1042 0x1802611cc9912c9) (w 0x30d63798c2b8bde 0x1892626c38d06b9 0x322a642c4d509b6 0x32c3e14c8b80c2)))) (q (q (q (w 0xa04111816102be 0x32466488964991f 0x1eba652c7091901 0x2a6441147af8082) (w 0x248462f88f29963 0x267c5fe890a98bf 0x2ff62348c5f0872 0x25945658a3112cd)) (q (w 0x28c60f081c917fa 0xa043668c570c01 0x2ff60af8c891946 0x11c262fc5cf1241) (w 0x12b463c4cb38952 0x21646598605196b 0x32de54c87c3113e 0x27ea62fcc5f133d))) (q (q (w 0x1c246254cb998a6 0x32ee34486ba9897 0x6c265ec5ef0bfd 0x88c638416f82de) (w 0x1ec46478c5c98e3 0xd9262ec89b114a 0xcdc62689650e12 0x32fe4288cb2989b)) (q (w 0x33061c687091561 0x31360b080e31899 0x330e6608b73133d 0x107c0d984d3013d) (w 0x1f7441183070542 0xa8420f47dd908a 0x1ef440f8847060e 0x6b4269809f0fb2))))))) (q (q (q (q (q (q (w 0x1f7454c80cd035e 0x30640af815b00c2 0x126c24c84fa883f 0x13142e584a48f7b) (w 0x276c4fd8c7f0ac2 0x25544a389570e12 0x25543d289468fbb 0x8641408c4c998b)) (q (w 0xa8425a8c58998f 0x181262ccb930c02 0x15ea664c4b1096a 0x2a644458ccb81ca) (w 0x1dca666c8691066 0xc1c34282a1083a 0x211c41488af187e 0x20cc24e88650d8a))) (q (q (w 0x33246338c350c02 0x154c2ee86f3198e 0x62c53848298b52 0x2f2c01e80b9096e) (w 0x1fda538c0cb0446 0x5840658a711992 0x20a403182fd02be 0x176c2a985ad0b52)) (q (w 0x14423fbc6f30bba 0x15ea414c55501a2 0x17bc34284970936 0x21f40ae88290da2) (w 0x331e04582ac94e3 0x42c007826b16ee 0x231438480e1189e 0xe2c1c689651226)))) (q (q (q (w 0xf1453881130712 0x21fc3ba877107f6 0x208440f83bb0e6e 0xac4140830718de) (w 0xbcc13c81510432 0xe2662083370e46 0x244a43fc2b518a9 0xe2c1c1814b071a)) (q (w 0x1ed2538c3370e46 0x31bc41083c701b2 0x214423840d9860e 0xa8420e8843078f) (w 0x1740ac815701b2 0x29c4123828700c2 0x1b14365877507f6 0x21fc30086050d9a))) (q (q (w 0x7ac60983891992 0x31040e481e103aa 0x32542688ca681b3 0x21f441487750ee2) (w 0x58440f87370196 0xa041838c6f02be 0x56662083430562 0x13443428cbf1151)) (q (w 0x18143628c8b0ee2 0x315c0ac8c350c02 0x5662f28c410de6 0x31621c4c0631899) (w 0xfec51d87750d8a 0x86414382470716 0x13dc0af81130712 0x3642f2815900c6))))) (q (q (q (q (w 0x1c8c19b87f71882 0x29c601086f3198a 0x2dde09081170f69 0x88c183815f1042) (w 0x3222609c2b10502 0x18143668c8b1786 0x31446648c670c02 0x12dc0c580869787)) (q (w 0x1f6c3e880a10172 0x48408b87b50f62 0x88c609815f02c2 0x16a45e182b10502) (w 0x17742ed85530b5a 0xa041b583768317 0xac4183882304f6 0x88c183882116ee))) (q (q (w 0xf1c454436b8562 0x215423843c78d0a 0xf1c24d857b1116 0xdd413f815d18e2) (w 0x55c1b78286878f 0x1b143ba8771078e 0x30d430086050d9a 0x7ac1b58cc910fe)) (q (w 0x55e60486f303c2 0x1dc445584d10d09 0x45c3628c8b1532 0x30d4300860518a2) (w 0x1bcc62b8c1317fa 0x31ac5fa436b9812 0x317442c88b1196a 0xf1e255827b191e)))) (q (q (q (w 0xa1c5e1836f1475 0x48408b83c7878e 0xdac03184f702be 0x30240c581570bca) (w 0x84379834314e2 0x2f1c1fd8bbe896f 0x3644aa89470e12 0x12dc379834302ae)) (q (w 0x36601085dd0bbe 0x306c0abcc610ec5 0x1fdc4aa89471222 0x1f462d6856b05e6) (w 0x31420c5cc090315 0x31c41b28bcb0432 0x38c065865f0dce 0x57c0b087630ec2))) (q (q (w 0x1f444aa80630e12 0x1bcc2d6818b0fee 0xdac0ac418b8ad6 0x1b9c3b041598bca) (w 0x25541b5c70906ca 0x18c0b080e30712 0x1f466388cb68713 0x1fbc3dd84130265)) (q (w 0x32d462d889b1476 0xe2410c8c510fa2 0x32c27b82fd0ad6 0xe26031815f02c2) (w 0x32c1c48121078d 0x18c27b815f02c2 0x62c62085e502b2 0x36425b80210de6)))))) (q (q (q (q (q (w 0x56625a8c6681b3 0xa040b080e3189d 0x112c13c81510432 0xe26384818b83da) (w 0x20c420088a918c9 0x180461a86c50fea 0xe241e3c6f31992 0x842a985a902b2)) (q (w 0xe2606c82fb05ea 0x31e425bc81d1149 0x1fbe2b780f48fa3 0x1f440ac84011475) (w 0x30d43628ae08fef 0x1fde37987f70c02 0x100436287d10c01 0x1fdc26887770ee2))) (q (q (w 0x17940c584ab0de6 0x7b401087090712 0x36606c82fb05ea 0x10040c5c7370ee9) (w 0x36606c89728713 0x1fde3c687a512cd 0x46c3f2886f0b6d 0x125c2b98bed01ea)) (q (w 0x1f0a43fc0cb0aa6 0x277424e8ccd17be 0x2ddc1ba4a718aa6 0x31bc18383311042) (w 0x121624284de96ef 0x1fdc4b28799133d 0xbcc0ea8a30977f 0x259a518c0d9177e)))) (q (q (q (w 0x1f746618965145e 0x15cc5f64a2f977e 0x1c3f587ef093a 0x58408b81210f86) (w 0x2a5c5174bc782be 0x1a243c24a2f8ad6 0x267c4cb8c5f17eb 0x206640c8c2297fb)) (q (w 0x2ff43c2867b1771 0x267c4908c5f0872 0x474071881906d6 0xa04517815f02c2) (w 0x20665df856b0432 0x39442988890af5 0x2562444cc7d08e2 0x38c517c973194a))) (q (q (w 0x304e5df87dd02b6 0x44c4ac8b7312e9 0x304e6098bbf0fba 0x1b341998c7d0c05) (w 0x33246288c8902b6 0xf2441f83f89847 0xad463c87d1114a 0x31c407585590aae)) (q (w 0x5846648bc71786 0xa1c1b6836f059a 0x18121b6c6f31846 0x2a6444f8c7918fa) (w 0x308c08b8cc918a2 0x277c2bd43f982c2 0xfe463880eb18f2 0xd0c0b0836d0936))))) (q (q (q (q (w 0x221a1b6c6f31992 0xdc416784230542 0x211c63c86010d9a 0x18c13f800718ba) (w 0x45c08e836d00c2 0x304c6288cc91846 0x3643798a311032 0x324c4b9436d8042)) (q (w 0x15662f787ae87f3 0x267c5fe84451241 0x3642cd83f89033 0x1f9c3f78830907f) (w 0x313a3f3c4fb10e6 0x14a23f7c44b0e12 0x173c48848878a26 0x1f9a4efc957010a))) (q (q (w 0x32c11183010686 0x7b4140815f02c2 0x1fbc62f83f88fcf 0xf040d843f981c6) (w 0x2a6440b83ff08ae 0x134c1fc81b19832 0x54441f85e50fce 0xbd406c802104f2)) (q (w 0x32c111821905f6 0x7b4140815f02c2 0x21fc2f243c186da 0x57c0b083c10956) (w 0x841a182810446 0xf061b681ed01b2 0x18121fcccc914e1 0x2144440847118f2)))) (q (q (q (w 0x17943f3c4fb10e6 0x1bcc6648c5107f2 0x332a3f7c15f00c2 0x31e44518c5d1106) (w 0x1fbc24d88890c0a 0x57c0ad806104fe 0x1fbe3798cc918a2 0x9723f3ccc90fcd)) (q (w 0x202463c883f986a 0x32c3e187b5114a 0x179243fc28702c2 0x25d21fcc3f90fce) (w 0x22064b987e78f1a 0x1c24518c9e312e9 0x21440cc8811032 0x166c2d584d516de))) (q (q (w 0x6c45e548818ad6 0x45440c89de94e3 0x13342698b6f14e2 0x9fc1fc88810bca) (w 0x314417d856b10fe 0xbd43f786f31992 0x9721fcc1ed0602 0x31e42f7889b100e)) (q (w 0x322c14386050c06 0x314466483f900c2 0x36401086f30782 0xf061b682f503da) (w 0xd721fcc3fd102d 0x864140816101c6 0x31e463d86049033 0x21fe66487c3114a))))))))) (q (q (q (q (q (q (q (q (w 0x126c2a98c8d0bc9 0x31e445188830af6 0x322c0b0860501d6 0x1fbc08b887f00c2) (w 0xedc40c8c511992 0x9e40a883c106d2 0x112c06c80210de6 0x3661b6830103da)) (q (w 0x144441480d702b9 0xef43a885fd0da2 0x269c40f8c6f078a 0x1bcc0f585dd060e) (w 0xac43978c3f0ada 0x176c27b8c6886db 0x209404383070172 0x1f943f5887d0faa))) (q (q (w 0x2fb407a803d0ab2 0xdb40af81610196 0x15c415882810446 0xdb63978c3f0aea) (w 0x2564231838d1291 0x7242ee89a707f6 0x104c4d343c185e6 0x204c3e085a90266)) (q (w 0x974404880f1062 0x31c430182b50bde 0x5840658bed1916 0x30fc379828702be) (w 0x1812209cc510e5e 0x213c18384710cc6 0x13443b845db903e 0x1d423f7c5a90bca)))) (q (q (q (w 0x269a40cc6630566 0x17741e08c6f0822 0xf063978c3f03d6 0x104c127836f18c9) (w 0xc1c031828702be 0x20ac418881f1152 0xd0c1b683c10fde 0x30fc2ba856d0ae2)) (q (w 0xdb6379872f1032 0x32c07a882b0fc9 0xa04111815f02c2 0x104e20084568783) (w 0xf041e387f50e9a 0xd0c1b681ed0fde 0x30fc2ba856d0ae2 0xdb6379872f1032))) (q (q (w 0x1f0c43184850939 0x328c4138bd30242 0x2ddc16782d305a2 0x7ac2ef85dd1942) (w 0xdb42b6857105e6 0xf06111827b0562 0xf1e05c84f71055 0x1d42242c7491951)) (q (w 0xcdc60845df9582 0x11c424285de8e93 0xc1c151833507e6 0x209441c8087078e) (w 0xf428888550faa 0x1f943f587e90242 0x58406580f517da 0x15c41a183c102be))))) (q (q (q (q (w 0xac42ba86f30ada 0x313a01ec2230502 0xf1424243358e1e 0x1eec1eb84570bbe) (w 0x144442a857108e2 0x32c07a87e50fd6 0x7b417a815f02c2 0xac41408223007a)) (q (w 0x15d4379856d0686 0xf060658bec807b 0x16ac0d884d30bc9 0x7b43e18bcb093a) (w 0xcd41ad8886878b 0x1c6c4a48337070a 0x9c44b7435b92ea 0x1216018800e878f))) (q (q (w 0xe2c1e3833506b6 0x25d438d8949066e 0xf5c22b83fb021e 0x18121adc8fd0896) (w 0x109c23884570e9a 0x204c3dd8843109e 0x1ccc623835a8bbf 0x35c06a81150bbe)) (q (w 0x9e40a883c50192 0x15ac2ba856d0ae2 0x44c0f68c510de6 0x1f041ff813281af) (w 0x115c404880f1026 0x18142f7874d04ba 0x18464582870c06 0x314437980d70006)))) (q (q (q (w 0x52c1ad40d783da 0x15d42b885df122a 0xffc22b435b8ad6 0x134c0d643c587ae) (w 0xf143fa85ab0bca 0xd6c3998c46835b 0x3344a481ad0bbe 0x2fb406480d1019e)) (q (w 0x35c0af815b00c2 0x15c413c834302a2 0x314437985750ada 0xff41b840d783da) (w 0x180c40d827f0d9a 0xf0463d87bf02c2 0x9fe08b82fb05ea 0x18141b7874d08ad))) (q (q (w 0x9fc0308c8b050e 0xbec62880d71846 0x15c41a181ed05ea 0xf42ba86f306da) (w 0x327a06bc02101b2 0x5ba13fc9151836 0x16ac15182cf05a2 0x1ec43fd849d0bb6)) (q (w 0x9fc08a80070f86 0x208a0b7c2f312b2 0xad412e83071016 0x180c30282cd0bde) (w 0x5bc0308c8b050e 0x4cc04d80b882df 0x203c41887c109ee 0x180c2f7825d1012)))))) (q (q (q (q (q (w 0x32c5f680191916 0x18c17b828702c2 0x179204dc34302de 0x176c41585ab083e) (w 0x5be0af806300c2 0x5bc16782d10355 0x25645f6827f019a 0x57c0ad806100c6)) (q (w 0xd0c6508c510136 0x32bc4ac409b85e6 0xbcc611811d02df 0x29a440c427f8aea) (w 0xbcc0b742d18cc6 0x35c04d827f03aa 0x15b42ba836d007a 0x1bcc01080d90ae2))) (q (q (w 0x19c4121402192da 0x26e02e8ad6807b 0x309206bc01b050d 0x6a421340d9856a) (w 0x4540d8416f8b52 0x30dc11187ef084e 0x210c0b785e509a6 0x1fd43dd8813109e)) (q (w 0x116c22c83bd0de6 0x6c60878c4e82df 0x1a243c4427f8daa 0xf1c13a827f060f) (w 0x252447e83370716 0x2dbc4ba871b04ff 0xd6e2cd89dd09aa 0x9fe38d85cf04fd)))) (q (q (q (w 0xdb6485870f0361 0x31cc2668b6f04fe 0x18c48a835b0bca 0xb5414282890432) (w 0x5bc165840b0812 0x112c13c81510226 0x109a0b7c45907f6 0x204c0d688430fde)) (q (w 0x86419a41ad8fea 0x3340d682d5050a 0x18402e80e317da 0x5440b7815f02b6) (w 0xef422582790686 0x1d2c22d83e708b2 0x15c42b685750e9a 0x314441f416f88b6))) (q (q (w 0x203410e82bb050a 0x6b642188471026 0x21943338bf70fdd 0x226c1fb856f0ae6) (w 0x1eec40d8835109e 0x116c1de81ad084e 0x204442c41ad88b2 0xcd661a8c3704ba)) (q (w 0xaec1428cc918a2 0x116c37981ad043a 0x88c030828a835b 0xfdc0728bde86b7) (w 0x1eec40d88350f7e 0xa146648334878f 0x30641e3821d0576 0x11641de86f3035a))))) (q (q (q (q (w 0x17920d6c35b08b6 0x179219ac5530f7a 0x15ec24b84ab0b6e 0x21bc43b8883066a) (w 0xfdc41a883b107a 0x1cec3c68a1a883f 0x6044b9870912ea 0x18c20f818f031a)) (q (w 0x102c20482d50512 0x11641de8343053e 0xd0c0b781ad08b6 0x60613e837482df) (w 0x1efc61b8333022e 0xd6c3dd881b109e 0x6362b8874d07ce 0x56c43983351111))) (q (q (w 0x332461b836f10a2 0x87415d82850c0a 0x107a0c7c09b06b6 0x18c0c6818f0f6e) (w 0x2f042018407080a 0x1bcc1a1816f0136 0x8422d8459077a 0x58402083c082df)) (q (w 0xd8a0c6c28902be 0xa1407182190e1e 0xe0c089824702b6 0x63e1c683370e92) (w 0x24544ba85ad134d 0x63c5ea83fb0866 0x63e4ac89490e46 0x225a0d6c7230e91)))) (q (q (q (w 0x252214fc6710e7a 0x25220d6c959035a 0x6b40898ad9145e 0xcd60c783fb035b) (w 0x25641e0c70f167d 0x244421a81ac883f 0x1cfc15687750b5a 0x1d8c3b086710e5a)) (q (w 0x251c66289550fba 0x63c3878335083e 0x63e0b7856b0042 0x144c46382091861) (w 0xcd603181ad91fa 0xd0c1ad818d12b2 0x10d62ba856b083f 0x1fba269c1ad12b1))) (q (q (w 0x25d43d28869178a 0x2a64387897313b6 0x15bc2b98bff12b2 0x26c1ad8435083e) (w 0x5bc2b58021031e 0xa2c071882c82df 0x7dc0be418f82c2 0x144c0878528883f)) (q (w 0x15ac0d68c62886b 0x5be0b781eb03c2 0x55a0d6cba9189d 0x231c48a87a5064e) (w 0xfec3ba415792e6 0x53424284348bb7 0x86414282470716 0x38c5f68c4f0192))))))) (q (q (q (q (q (q (w 0x25240ad871b066e 0x296420281a912ea 0x54446381f5122a 0x178c22c83fb04f2) (w 0xd6c0c6806300ba 0x177e47e834312b2 0x5440d6c10f0359 0x8413c85df11fa)) (q (w 0x52c1c545df82de 0x252439183370e93 0x86414287b7048e 0xfec13c8151189e) (w 0x1542a0474b88b2 0x252439183370716 0x11641fd800f0f6e 0x44407f815b0226))) (q (q (w 0x166c3a587eb81c6 0x1d2e4ac85130bc6 0x24546288409078d 0xd0c0a88c4f0432) (w 0x178c2cd87eb04f2 0xf541f4845906b6 0x1d2c289845b07ca 0x5440c743c792b2)) (q (w 0xf1c2ef418f84f2 0xf1e387816f0042 0xd0c1ad83350319 0x25245ff8a98866b) (w 0x1ed408b89488bbf 0x13ec2ef88748e97 0x178c267805d00c6 0x177c5eb47eb8bce)))) (q (q (q (w 0xa24020821d1292 0x30ec3f5815f0516 0x179c1ad86f31956 0x206610c8604901b) (w 0x13ec3d284ad06d6 0x25cc2ef846f10ea 0x129c14f45df910e 0x1fac19387630ec2)) (q (w 0x2ca44b9800f0f4a 0x1642f384f502fe 0x18c2ef811101fe 0x178c26786f300ba) (w 0x1e941b5429f8bce 0xa2c071821912e6 0x2cfc406829f02c2 0xfc45eb429f86b6))) (q (q (w 0x16840318c330512 0x2a6443a886909f6 0x178c267809b17fe 0xcd22efcc3b0bce) (w 0xf1c0b78021053e 0x28405b429f8e1e 0x248462f89ec816f 0x7842694335933e)) (q (w 0xa7e14f81eb03da 0x24521e3c31f0d71 0x16a43ba44d3982a 0x203619388d48fd7) (w 0x24544a4814b04fd 0x2dac142821906da 0xb74205840305aa 0xf9c1fd88130596))))) (q (q (q (q (w 0x54422d8459193a 0x844ac86f304f2 0x1bcc65584fb10e6 0x5bc2f385e3099e) (w 0xdb61f4845a84ff 0x20c41f8855f0fa5 0x9fc61d836d1866 0x13ec43980210686)) (q (w 0x133c3798cab00c6 0x9fe0b785e70bc6 0x9fa1b6c40908b1 0x178c267806317f2) (w 0x1bcc0b785e71956 0x9fc387818e84ff 0x12a4595427f8042 0xb5460047d39966))) (q (q (w 0x208e1de82850c0a 0x1ef42db840b17d1 0x20d441d886f10ee 0x133c411821d07ee) (w 0x1edc12e43f7877a 0xb5440b85ef1016 0x1ede22c82850c06 0x20c27d87d710f5)) (q (w 0x1c3fd4083895e 0x644069855f02e2 0x313c071815b0106 0xfdc1f287b70432) (w 0x63c02e80630fa6 0x54422d8459077a 0xd6c37982790686 0x1c3c2f385e3099e)))) (q (q (q (w 0xaec3db408392b2 0x313c10c86051046 0x56c03180e30fa6 0x11641ff81a9031e) (w 0x9e41a1815108b6 0x1c3c267835b0de6 0x326464840d39832 0x20c2d680d312ca)) (q (w 0x178c2cd85e70042 0x16da041c27f02de 0x34e5a487530e62 0xa8c1de8bd304b9) (w 0x198c2f783f30f6a 0xd6c1428bab0c06 0x2f3464f418f906e 0x1d2c2cf83771792))) (q (q (w 0xfcc1dd83bd1062 0xd0c0c7821d04fa 0x174379844b06b6 0x134a0c7c83700c6) (w 0x20c20d4c2850492 0x133c2ef842117b6 0x20aa13fc5e30bce 0x9fc16f868317b6)) (q (w 0x204c0d4827d16de 0xf040c78c3b07e2 0x21f404e848101a6 0x1f64403885b10de) (w 0x13ec43988711082 0xd6c02e80630fa6 0x32ac22585e3099e 0x63204ec6f30bce)))))) (q (q (q (q (q (w 0x92405b40d38686 0x1fc4439813309f6 0x30cc0c487b50fb6 0xa2402080cb01a6) (w 0xd6c04e815f02c2 0x179c65585e3099e 0x18c639409d8de6 0x57c08a8c48816f)) (q (w 0x2742d685a1016e 0x133c1ad86f31956 0x2ff204ec5e70bc6 0xfec2f7897517ba) (w 0x33c3ee83730da2 0x156c2ae815b177e 0x1ed4418874b0b3e 0x13ec439859b0de6))) (q (q (w 0x2ed444940cf899e 0xdd41b88155022e 0x17fc30286cd04fa 0x1bcc0678499095a) (w 0x133c03187d300ba 0xc9c5d240cf86b6 0x33c4aa88c318fe 0x1c3c225859b09ea)) (q (w 0x1dca067c3c100c6 0x312c19a41558e6e 0x6262258bbf12ea 0x2a644588c75102d) (w 0x57c0b080cb179e 0x2f0412782490312 0xd9437086e71292 0xd6c069870f0782)))) (q (q (q (w 0x38c144815f0082 0xa2c10e821902c2 0x33e267859b019e 0x25ca069c11d06e9) (w 0x9f406980851982 0x181436685ef0432 0x1f4c05b84ad0bfe 0x1f72042c6f300c6)) (q (w 0x44c08e82191986 0x2efc042815f0516 0x27406785ad0b42 0x178c267859b06b6) (w 0x84041844b0bce 0x1654479402182de 0x2163478a5c8107 0x276384867113f5))) (q (q (w 0x8205bc67b078d 0x65c06140cf98c6 0x12942e68501037e 0x30a0b7c1490146) (w 0x12940c4c0ab0a02 0xc9c0b7800f0112 0x231c07085930b06 0x2ae20b7c8fd122a)) (q (w 0x7240b7418d8cf6 0x5be0f581d503c2 0x1404345848709e5 0x234a0c7c5cd0156) (w 0x33a0d4c8bd0b2a 0x8614f802102de 0x1c24067c78d13c5 0x86010896c82df))))) (q (q (q (q (w 0x7dc5c0831d08d1 0x19920dfc7990872 0x1a1213fc8651146 0x19c4164429f9162) (w 0x22b401043bb8116 0xf5c209402192d2 0xbd417d881a8783 0xfce2058458878f)) (q (w 0xfde346826d0c69 0x2e02209c78d0139 0x1c742198c97063a 0x1bb461844218f32) (w 0x12660d18b8d06ca 0x109a010c02112e1 0x1b8c3c44427908e 0x134e2898540895f))) (q (q (w 0x1fd2279c247050d 0x10b45c0455d8712 0x10b45ba455f8f32 0x16de3cc831d0622) (w 0x177e387810f1901 0xdca341c8af0d09 0x7fc234474b8662 0x19ec3b847b7864e)) (q (w 0x1f5e43184808fa7 0x18e431982eb0559 0x1d8433886e30e7e 0x1cfc3af47d98ec6) (w 0x862a280208fb7 0x1c0c558888d0485 0x19c43af47dd8726 0x1b8c31a47fb855a)))) (q (q (q (w 0x193c3c986890efe 0x1dfc3718632900f 0x201c344828d1047 0x2e02403c7930c9e) (w 0xfa43a94829888e 0x167c434482d8aea 0x173c48a48378b52 0x52c4f8483992ea)) (q (w 0x20fe3c589fa907b 0x179a420c56b0bc5 0x15d42f1485189f2 0xc7418882ac90ab) (w 0x27604e842c90b7 0x1502437c6e706c5 0x231a43ac11308f6 0x9ca43dc9151682))) (q (q (w 0x21f631c863305d6 0xd8243fc40708b1 0x301441f4881974e 0x223639787709113) (w 0x1e02449c08d0345 0x16444e248978d22 0x2a406148bd8cde 0x111c3c048c38626)) (q (w 0x11045a348d38d22 0x267e087836092cb 0x2f2010c02112d1 0xb1456349dd8146) (w 0x1e2c39d87dd0ebe 0xf41af47dd8e06 0x1b6c370875f1102 0xbe617c836c807b)))))))) (q (q (q (q (q (q (q (w 0x11e24efc82708b1 0x32142f249ed8982 0x100c12a837093e3 0x28be12b83749437) (w 0x206c40b87bf1762 0x1344266862494b3 0x3a4f8c9f114e3 0x8c0614ab98112)) (q (w 0xbfc22d4ac1818a 0x2cae2ba88fc95af 0x1d4a114c2b90451 0x2a2431a4b3f8d8e) (w 0x2a2638887690c66 0x19925a3c3e30ea1 0x8c04b489b9136 0x10b2011c0c3018a))) (q (q (w 0xd9a04bc79b164e 0x1c7456d43678e12 0x2dd63d1875c964f 0x2d825bbc6690eb9) (w 0x1a242db4b618e42 0x1245ab4ba58e32 0x2e9e33586bc96af 0x2b6c23286a11885)) (q (w 0x2eae2d68b0c9753 0x2b6a5dac26b0701 0x1e9453e4bc38f22 0x2e1c2168466978b) (w 0xc43038242978f 0x285e3cc8a168c0f 0x18325e4c08b018d 0x1caa5e6c66d047a)))) (q (q (q (w 0x193c3954bcf8e26 0xa3431a4bd78e26 0x169c2f2428d8c66 0x17cc3064bdd83b6) (w 0x2fde32a872a97bf 0x17cc54d4bf98f26 0x51c0074bfd8c96 0x2c82600c14117ff)) (q (w 0x2dec3dc4c0584e2 0x2fda3dcc3370e2e 0x2745d44b7b8f3a 0x3046028827497ef) (w 0xa32609c59513b5 0x3056389864b0be6 0x3066389864b0e55 0x137a60dc6a908c9))) (q (q (w 0x273c5bd44d989b2 0x11b226fc6ff0cd2 0x30218dc2090636 0x961768243004a) (w 0x71c0e281f702f5 0x308e2c48762939f 0x178a5a5c2131695 0x116a612c56d0b3a)) (q (w 0x14e206cc3e701b2 0xe8416d4c33824a 0x30ee0f085e6986f 0xd741b0833b0909) (w 0x3126076815a988f 0x7b40ad4c4b83c2 0x311e6238528989b 0x1e12628c7a10ec1))))) (q (q (q (q (w 0x14242f54c558d22 0x71262cc7a318af 0x1a243bf4c5d8162 0x16fc3c24c618e32) (w 0x291a632c68f18c7 0xe841ae4c698646 0x18242944c6b846e 0x31762e08c5c98eb)) (q (w 0x1e1263cc5c30f09 0x1d9263dc68f0ba2 0xd8263fc7070b2a 0xcac60f4c85874a) (w 0x7ec03a816a9913 0x323618084589917 0x27f25fcc6ff17f1 0x10646444c8f8e5e))) (q (q (w 0x324e0a485409923 0x321264bc6690c19 0x16946474c858e06 0xcac37c83509933) (w 0x32861f08350993f 0x118a244c4890a81 0x7242f14ca593a6 0x13d42f04ca78ad6)) (q (w 0x32ae0ea85e29953 0x7125bbc70516ed 0x74c22b40af815e 0x1af265ac405195f) (w 0x19a43ed4cb78646 0x32fe3d387608fb7 0x11525aac70516a9 0x1c1c6094cc3880e)))) (q (q (q (w 0xcac20383729827 0x332e1f1834e998b 0x333e283808d018d 0x334638183a50e55) (w 0x272a669c4e50d69 0x1ad266ac32b0dea 0x79c22b4cd78d26 0x336e2d385e299b3)) (q (w 0x1b0a5bdc6ff16f5 0x1c8c1c54cdd8f46 0x19a43c6875c99bf 0x1a1a3aec7050e76) (w 0x1e743954ce185b2 0x1e3c4e24ce38dfa 0x99c1c349c58b12 0x339e194835099cb))) (q (q (w 0x338a0e6c1cd171d 0x1c341b14b8f8c9e 0x3dc1b14ce9866e 0x21207bc70d046e) (w 0x202c12e40858b7e 0x1c74222838a99d7 0x33be1c7836099db 0x33c61c7823719d1)) (q (w 0x2ef2679c9bf06e9 0x2ef61568a87087e 0xd7a67ac31f0626 0x282a67bc2370672) (w 0xc3414d4a0b8612 0x1c841c14cf984c6 0x33f638c863299f7 0x33fe34487190c75)))))) (q (q (q (q (q (w 0x340620884170fe9 0x1b0a681c0310481 0xb6412c4d058f3a 0x288a683c6250c52) (w 0x7b45294d098be6 0x342e3d2876294a7 0xdca593ca35164d 0xd02686c125137e)) (q (w 0x312206ec0dd06ae 0x22cc1a843578396 0x292e3978a4a9167 0x184a687c3ed0ea5) (w 0x193468446778cee 0x4bc605822a9a13 0x206c40b87bf1006 0xd3c15c87569a23))) (q (q (w 0x11429c4d1387da 0x120a68ac12f06ea 0x16945204d17899a 0x10345204d19880e) (w 0x4241b04d1b8b6a 0x4445ca4d1d8e1e 0x47c68d4b958e1e 0x2cd61368b349a3f)) (q (w 0x14da690c85f1155 0x18c0b04d2393ee 0x349e0fe84669a4b 0x34a6344871915b5) (w 0x1e12695c83310d5 0x1caa696c67b0b36 0x34c632d8d2f8f26 0x34ce3c486e50a81)))) (q (q (q (w 0x34d639785a50ee1 0x32923cac79519a1 0x7740b04d3783fa 0x28fe2198a3e9a73) (w 0x34ee31a84e90921 0x336a69ec1530a75 0x1a245444d3f83aa 0x350e19e83829a83)) (q (w 0x14a26a2c52317f9 0xeac6934d478dca 0x3526255857a9a4f 0x16946a5c1ed0bc5) (w 0x13343638a6a9a9b 0x1c8459a4d4f8fde 0x354619e8b4c966b 0x348a6a9c4f50bc9))) (q (q (w 0x44c375853b167a 0x169439083810706 0x1cac36b8a889aab 0x2a263c9864f0d12) (w 0x35026abc1ed08b5 0x140c35e4d418c9e 0x1bf441f4d598cde 0x1ee61c987b8907f)) (q (w 0x1e52694c78d1a51 0x1c6454447958e22 0x356e3d285969513 0x2dba21ac70f0869) (w 0x19045b54b6f8c82 0x156632085589abb 0xa32403c719100d 0x1c844b2428d8e26))))) (q (q (q (q (w 0x1f6e38287da92cb 0x314226fc79d09bd 0x1c2465f4c518e06 0x33e63288cf8997f) (w 0x3da67bc70d19ed 0x1bec44e40f7874e 0x30d63208c34913b 0xbe2444c73b1111)) (q (w 0x1be452542f983ae 0x357e1c68a7c9497 0x2cfa4cfc70f133d 0x1b4c01e4b3f8d82) (w 0xbe384802e807b 0x2725e3c799178d 0x1c3c623409d8f32 0x2d2e3d38b4a988f))) (q (q (w 0x1fea44cc6fb1131 0xac416847fb8e12 0xc1e38c830685a3 0x2ea25fbc79917ed) (w 0x2403e4ba98f22 0x1b7431d407b80f6 0x1c445fc407d8c6e 0x3de19d80f68c6f)) (q (w 0x222231dc6431771 0x1bd456148898f16 0xb4637b82d09587 0x26325dcc70917ed) (w 0x28325fbc6450c8e 0x8bc6604bf98442 0x88437d86029ac3 0x3ac6034d638bde)))) (q (q (q (w 0xdac3728c74980f 0x43c2ca87610ec6 0x1b945fd852898eb 0x43c50a836b0ec6) (w 0x24aa5fdc7070b2a 0x2ca44714d6596a6 0x35a63208d629acf 0x29826b5c6f506a1)) (q (w 0xb3c1de80cb0f5e 0xdd41428353069e 0x35b6127832b14de 0x35b414282b3069d) (w 0xd4a6b6c24f0656 0x35b61958d6d0026 0x35be00b84b308e1 0x35c6434885308e1))) (q (q (w 0xa1a6b9c22706a5 0x315a6bac25100ba 0xe743954c578f2e 0x93c1ba4d778e2e) (w 0x35ee32d8ce29af3 0x1d8a6bec8791145 0x46429c4d7f8982 0x196c6bb4d818a1e)) (q (w 0x321e38e8c869b07 0xdc2658ccb10609 0x189a6c2c3bd077e 0x2af616982cf157a) (w 0x5726c3c06d001d 0x19c43b14d89824a 0x363601c82589b17 0x5840af80cb18f9))))))) (q (q (q (q (q (q (w 0x364608c85369b1f 0xdd26c9c6471265 0x33ca6cac1290666 0x4244d14d97824a) (w 0x166429449a38746 0x16b42d389808b33 0x245c2d289229b33 0x11e42cc4d999b32)) (q (w 0x1dec3bc86ee8b33 0x1dee34b87888ef3 0x1e944ba89a712e5 0xfec2a387991b32) (w 0x366e1d1832308c6 0x81c2f18b2b12e5 0x1e646cc8d9b0392 0xc8c69b85470f4a))) (q (q (w 0xe8c084835d045e 0x127c25185989b37 0x16660078057091e 0x28542b58d990bc5) (w 0x10b41768cf90b32 0x724103816302ce 0x366c61b8465153a 0x8bc19182ad1a6e)) (q (w 0x1b9c376833b0672 0x1c3c635836106ba 0x151c4d183a30212 0x16d420c8a4082c7) (w 0x25aa176c12d02cf 0xae4333416382c6 0x1b2c36086030bfe 0x268e3c58a5c8b33)))) (q (q (q (w 0x31ae281858d0bd5 0x33e621883950701 0x33ba435c55b10d5 0x7a456b4cef866e) (w 0x1cd42d787709b37 0x47c2da8d229b3b 0x47c2d885369b3f 0x36864de87728b63)) (q (w 0x1fd26d1c8630905 0x12926d2c5af0b66 0x14a227fc50509fe 0x57a282c6d70dd2) (w 0x178a374c11f03a6 0x32ba6d3c5e50956 0x153c4724caf881a 0xbfc27d48e58a8a))) (q (q (w 0x20c641887f510e6 0x96a439c79d1b05 0x25426d4c7bf101e 0x222a6d5c94f0c82) (w 0x36be6a48dad9066 0x36c620681db08ad 0x6be06580cd035d 0x36ce2f28da71061)) (q (w 0x237c477871719c5 0x36de4dc83869b6b 0x358c30084b30ccd 0x36e611086fb0bde) (w 0x19c6ddc7b10f8d 0x8ac3df88049b7b 0x205c40582589b7f 0x268e38889a29b83))))) (q (q (q (q (w 0x2662439c6fd10e5 0xf1a6e1c7110e26 0x371622b845b07fa 0x12926e3c1e710a9) (w 0x157c5e1856109da 0x1c2462189e5098a 0xd92262c413013a 0x23b461a82190a4a)) (q (w 0x23ac26286e10e22 0x197c4f2809d1a52 0x2d5447487091886 0x11a2262c73b0f22) (w 0x1b343134bc38412 0x105c5374dc986ea 0x6dc0d14dcb84aa 0x12fc6bf41b78342))) (q (q (w 0x35fe1108352897f 0x373614d80270529 0x15e251ec6e71479 0x36fa6e7c82b110a) (w 0x36fe1a783510036 0x1b2439783511289 0x1ed45004dd18ea6 0x168c2ce88689403)) (q (w 0x375616986849ba7 0x33926ebca350f11 0xe3c5ca4ce58e42 0xcac0928372972b) (w 0x16d408f85369bb3 0x37766cc89a69bb7 0x12426efc5a5134d 0x192431a4de18096)))) (q (q (q (w 0x324e2468c929bc7 0x5826f2c24f14dd 0x2b226f3cd6703a2 0x7440af4ac9849e) (w 0x37a61278d9683a3 0x30461c18c110709 0xdda6f5c0630511 0x1c643c04ded8ede)) (q (w 0x37c623d807c9bdf 0x1d3a6d1c7c31b45 0x11ec5684df38e5e 0x1c8431e8ad18716) (w 0xdd43678c329beb 0x182a6fcc1251bef 0x1b42681c60d1a06 0x4a429b4dfb8a1e))) (q (q (w 0x37fe2c585ea9bfb 0x30ca700cacd06e1 0x35325f1c12517c6 0x14cc1bb4e038ad6) (w 0xadc15d86009c0b 0x93c64d8a4e9c0f 0xfec089838a9c13 0x1966dd80649c17)) (q (w 0x2cce23f812f1665 0xdda6ddc1ed08b1 0x38147004e0d849e 0x381612784071c12) (w 0x1d42707c0550925 0x16943ba4e118e5e 0x15b45984e13880e 0x88437d834e9c2b)))))) (q (q (q (q (q (w 0x386602784929c2f 0x3bc70dc0e714b1 0x387e5d888169c3b 0x8a630182290bfd) (w 0x1dc2710c32d069d 0x1efa711c5a90cfa 0xbec1454e258ab2 0x50457e4e27843a)) (q (w 0x2dba57ec517067e 0x552128c25108fe 0xb6440e4e298802 0x58403087be9c57) (w 0x205c1268a989c5b 0x38c61278cf29c5f 0x38ce39885530e9d 0x38d608c81230f85))) (q (q (w 0x1d4271bc0611531 0x2b3a71cc73307b6 0xe542354acf8aea 0xec01c8df69c77) (w 0x204c4044e3d824a 0x39061fd84569c7f 0x206a71fce3f04b5 0x38ea721c40b0802)) (q (w 0x91c1bb4e3b8862 0x391e36286269c8b 0x26ea724c4d10fe9 0x392e2d3812d137e) (w 0x2142726c59d0fe9 0x4bc54c48518ae2 0x2cce12b8b329c9f 0x189e16a82dd0c4d)))) (q (q (q (w 0x1154537827b069d 0xbe427b87f49ca3 0x17bc6b6828685f3 0xcfc5324d6d8442) (w 0x39560f78c8c9ca7 0x395e02e812302b9 0x120c01d80450511 0x396e1f28e429cb3)) (q (w 0x39760e9811f02b5 0x14e272fc12f0f85 0x398671a87c308fe 0x398e5b784d70d0d) (w 0x2232732c5570da1 0x16cc29a8e6789ae 0x39ae2e18c569cd3 0x1d42736c4451a51))) (q (q (w 0x18c1454e6f8cc6 0x39ce02282869ce3 0x1dc273ac7a7005d 0x1b4273bc7650e5a) (w 0x83448c4e798c3e 0x18843684e7b83ee 0x25544f289569cfb 0x3a0631183769cff)) (q (w 0x188c53b4e839b42 0x3a1e1f0834c9d0b 0xacc5f3cbe707e9 0x20be3df882e9d13) (w 0x3a2e1ef82250699 0x2912737c3e71cdd 0x205a522c1010722 0xf0c3684ceb99d6))))) (q (q (q (q (w 0x23bc26288f09d1b 0x9c431c44c591ba 0x1cb42ed83849d1f 0x10bc1564e918db6) (w 0x3a561c28e938852 0x1d8c1b5865f1031 0x35e00980d69033 0x3a5e009801b0515)) (q (w 0xd3217bc2f7102d 0x305a74cc21b07be 0x1cd424e4c178e6e 0xd3415d86669d37) (w 0x1852333c2211132 0x3a76110832b0436 0x1dd274fc0a300ad 0x33f2750c737077a))) (q (q (w 0x3a8e32486890be6 0x388217bc2fd05ed 0x102440b42fd87b6 0xe8c1ae4e2187fe) (w 0x39ce01d8e729d4b 0x14e40208037050d 0x1e944ae4e739ce6 0x2a6444f4ea78f46)) (q (w 0x251c64389129d53 0x86c1f5834c9d57 0x3abe3448dee9d5b 0x1c642f986891bc5) (w 0x1c7421987829bc7 0x18ae127862a9d63 0x24d449b873b1d61 0x1b8c3054eb3928a)))) (q (q (q (w 0x24dc3c88eb29d6b 0x19243054eb3928a 0x2f460948bd09d6f 0xe8c108809708cd) (w 0x3ae61278482812f 0x3a3275bc5f31d6d 0x32c5004e8d8662 0xe341d188de9d77)) (q (w 0x239c10188d89d7b 0x51c1c049e193c2 0x3b06201881a9d7f 0x24424a1ceb31285) (w 0x2d0a759ca4503e6 0x2d0e13683130d1a 0x30da71dc3231c75 0x2e1c5bc4ec3841a))) (q (q (w 0x23ca762c7ad0646 0x39ee73d89010406 0x8cc763c66d0c19 0x28d45c04ec98cae) (w 0x282c2314ecb8e3a 0x27426e4ecd93a6 0x7f44ff409d8f22 0x119c2148a0a93ff)) (q (w 0x234c5c54ecf88da 0x31562238c549da3 0x1cec2098a091da1 0x1b4c5044ed38e12) (w 0xce450787889413 0x2240194ed58dce 0x3b5e1f187568067 0x206a76cc6c9069d)))))))))) (q (q (q (q (w 0x3b4a76dc3d307be 0x17bc3014ed38f1a 0x1c64223877a9dbb 0x3b7e33d87848ef7) (w 0x115a770c3df0fe9 0x2240d14ee387ae 0x3b9e05480bc9dcb 0x287a774c05b02bd)) (q (w 0xc641564a1f827a 0x47c1ab4eeb861a 0x22c0ba82ac9ddb 0x244a777c1a3033a) (w 0x8aa778c1f9041a 0x80c4884ef38ffe 0x47c0e5815a9deb 0x110421d82ac9def))) (q (q (w 0x131626288e08877 0x2ebc56d84ed0ba9 0x17242e884a49df3 0x1ace3598a349df7) (w 0x3bf61ef8225069d 0x1ad277fc33f19c9 0x3c0632886890632 0x3c0e67286eb1445)) (q (w 0x2f44782c2d504b5 0x99c67d4f079b2a 0x3b360ba8ecc9e13 0x118c18a8f0b833a) (w 0x131c19080949e1b 0x274c785819908c6 0x3bd44a640959d9a 0x30de3d38c36898f)))) (q (q (q (w 0x3afa77ac141001d 0x2d1450a4f0b84ca 0x80c7674b458e12 0x1eb47614f0f8f4e) (w 0x1b409c816a9d87 0x11b418a89d29e23 0x195c1224d279a4e 0x28ca789c2930536)) (q (w 0x1a7c03e4f158882 0x3c6615c834e9e2f 0x1e8c78dc4fd0bd5 0x3c7e3d68a7c9e3b) (w 0x2a8621d8aa10559 0x3c0a790cc3f08a9 0x1c1475a4f038ca2 0x3ad65bb86570cd2))) (w 0x25cc47e87a518d1 0x216c2344c6992b2 0x1e47 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(16,8412530502476195242009),(17,515044718053547161499015979150),(18,2542568099300820069856105198197536802735267980),(23,77380587534779237883355304),(25,59243416400319521383055493),(30,77380587620352028849905832),(50,885524789128048197636),(61,92369178460297),(62,1071984270166769830),(65,1139532212363051036),(66,9445881522749001441487),(74,3914960667429275375352312807719044),(75,77380661308229890230919316),(77,247720521641435143),(78,9408978994412817653929),(87,67103020796430335752716423),(89,113260906021007),(91,9445795929612170174575),(103,140204713083100),(105,247725469846462489),(107,468396903785209861),(108,4612208486566060204064),(110,837771247731761301),(112,968373436358566035),(123,1031423831812808851),(170,69826370846779),(171,8117436675129537183760),(172,4575283473772683313201),(177,1008912431551160473),(179,572004985123102742),(183,140204712886453),(192,2029367050631890780169),(196,7637744768021773295756),(197,69825297104955),(198,131404458352762),(199,1040449725315408017),(212,995374690807808016),(214,41211017341842838986178640163351273624),(215,3468267126628559265811),(216,614092011044910076936628445336),(219,8228238736214193242252),(223,9408947485158948462749),(230,571992890360979485),(232,139625333820366856),(276,5922750837791199965689772211765252),(296,4464575992130506661895),(319,4021840617514677665836),(326,9187550532977523703905),(335,1837529677708247086),(338,220455974060076),(360,563007134804353069),(363,30239925592079),(365,1153027619828342944),(370,77380661420849018577494191),(374,69824827285535),(379,1783457341564592145),(380,1967616585244835444633674426081297),(382,563013729055580196),(387,1148555359436914878),(397,9445602262734303633553),(410,5192920855881567952567665219829790),(422,32988905898004),(426,10268876852),(427,238707824627228694),(429,3837377657284981891077),(430,101167217803412),(435,77380587377133459514589332),(437,9445872497403442266260),(438,292760367212527647),(447,105014636109975),(448,855785096552431766),(452,69825297129531),(477,9334845229950213267601),(480,572025876515348512),(482,562985691508899871),(483,1819489987478298665),(486,9076897086833086128283),(505,571992890025566240),(507,9076843046387410460847),(508,14610114074992051601452),(521,140204712566957),(527,65893578449967793822720146),(528,1148539963723669685),(530,869299739899117598),(531,120897230824728158263427102),(534,140200686117036),(538,990910128676315293),(541,105015642783903),(578,108312969494662),(580,74357129229057803783684231),(588,604183656060366244348203081876),(590,224306412503116),(599,9408947493957323702462),(603,200664764760108),(606,1153052362061488304),(607,140754468577477),(610,5608377720134768689176),(611,7121262956101197283358),(617,1108007568553853078),(620,38387453479846891496267846),(622,1153027620231119017),(623,1139547610292125880),(633,752158315127275528),(639,123709689569425),(642,124809335308436),(648,1751949738842415122),(655,2039894),(676,16711360598),(684,544992186538844167),(686,314465183056012789434441646124),(687,1148553159809441964),(690,9371954918370892693659),(692,75566055071195379098968221),(715,140754468577437),(716,110016824845891427021455428),(728,409875400349704217),(731,1148553160883183793),(745,5152286701149998147341654684778638),(749,105011884277854),(751,106115154485405),(760,216060880781411),(765,247725470584791078),(771,1049447026616762533),(775,1062977070777794724),(778,21103522817663573781386730943262277636),(787,468430992672546863),(789,4058752127206894788649),(790,9335174028461703037104),(791,30240126844950),(795,140204444524728),(797,495452590638030889),(819,901257829137542566309928443924),(827,73752924623204367514050724),(828,77380550686333686760472748),(833,1819515279198765102),(857,77380661366798127675728055),(865,140754468774108),(884,391848903789715464),(924,14905536733288342437946),(930,74357940935341590908985522),(932,74356870862035935812698271),(933,34088820334614),(942,140204712960220),(945,140754468831452),(947,436896997308620825),(956,77682892848727232232439986),(957,9408965504507206557855),(962,1153061708313116862),(963,572025877991768095),(970,1148554809747972277),(983,468430992672219143),(984,213856219611140),(985,571987391796207641),(986,216055242866692),(987,1153027620230914193),(988,1121500773102297223),(989,213858904293420),(990,184724061036560),(991,222652312633348),(992,3318039),(993,224851335888900),(994,7748447747163028619411),(997,3252489),(998,3318025),(999,3350793),(1000,37480722140567033904218156),(1001,131400163344478),(1002,3285261),(1003,1837515932202229766),(1004,633901773749102416176682336454),(1005,140754468774075),(1006,77078356174455570743861416),(1007,1148557009576796380),(1008,3318031),(1009,3350799),(1011,17249050750),(1012,3252501),(1013,572024229395554366),(1014,3318037),(1015,572024229395554336),(1018,3320765255823988736044),(1019,141304223744064),(1021,9445872513896452366510),(1022,3350817),(1024,3219749),(1025,3252517),(1027,1148554809681100897),(1029,3252519),(1030,1144020420103487504),(1032,3350823),(1033,216057927548972),(1034,14646976032994075500562),(1035,217707194990636),(1036,5192923322692304497705406257995844),(1037,222105241501740),(1038,224854020571180),(1041,633902378211985201893505482950),(1042,3285297),(1043,468430992873758767),(1044,77380661402821424921804959),(1045,213861052039244),(1046,4612235521360111607837),(1047,17531416866987303042596868),(1048,222853690697250030531020988462),(1049,220458121805900),(1051,1783495277937418316),(1052,122609975935006),(1054,9408807852679108116639),(1055,140204713124076),(1056,121502545199136),(1061,3350847),(1062,869295344739147911),(1064,563003284902903825),(1065,3252549),(1066,563003286043754525),(1067,3318085),(1069,12953534641),(1071,3252551),(1072,3318087),(1074,222657145061452),(1075,1824007332880343058),(1076,217709342736460),(1077,1801492083522560018),(1078,1837518131762454546),(1079,9261364504478491115668),(1081,139104932520105),(1082,9076798001593969074199),(1083,3285329),(1084,3318097),(1085,1153027619827204112),(1086,609136625549358428175966994566),(1087,571992890495336480),(1088,1098979476296319109),(1089,3318109),(1091,1098999269787467924),(1092,1148557009912496333),(1094,69827377872990),(1096,633901773084789919550507647136),(1097,8117490718327281189009),(1098,8523251547150365327510),(1099,9445881521099733713071),(1100,3984965149811403989012),(1101,1747456585514975276),(1102,3984965149812410720297),(1104,3285357),(1107,3837377668281373466665),(1110,125352446599209),(1113,287220224957064504800886964228),(1114,287220224957064504802296365062),(1115,100615582834820),(1116,391847256133091359),(1118,140754603188429),(1121,7674633752569565028492),(1129,9445881521099733590175),(1138,16710811672),(1170,833250047327371304),(1185,67102024384000181699788852),(1202,8523224525002509770911),(1231,101167217918109),(1232,626473226892776309469433274421),(1233,1148557009912447198),(1234,828761848581169285),(1235,69827377741886),(1236,572025878461472799),(1237,69825297276990),(1238,108313439240333),(1239,9002880402216092639380),(1240,3837386676579804168214),(1241,572025878662799391),(1242,923346236043640980),(1243,9335097462319832473764),(1244,1071984270166614182),(1245,391848905400533023),(1246,67624126308374),(1247,51682885394454),(1248,34088551882774),(1249,391847256133115935),(1250,140204713017569),(1251,572025879938170940),(1252,87421443301508),(1253,4279914870218672021529),(1254,373834506756661273),(1255,4503234732205480656826965045690510),(1256,833265441161150488),(1257,106115691282591),(1258,495453140528439366),(1259,1253496),(1260,983064),(1261,1148557009576755393),(1262,53198639737299335484866695),(1263,31435871794158843363450912),(1264,869283245211238424),(1265,1153061709319930076),(1266,1148557007965921461),(1267,66497598484775708381413400),(1268,1148522920823586975),(1269,1253472),(1270,130307430326404),(1271,9408668240539762811030),(1272,3837386691975785865248),(1273,833201119059836952),(1274,7932955736791659724950),(1275,69826371108947),(1276,828761848849703060),(1277,1153061709319930092),(1278,572024229194113079),(1279,869283249036443676),(1280,16321605477540953080250372),(1281,57429843203460139597349006),(1282,837769048171552933),(1283,84122639171612),(1284,135802035544212),(1285,106115355779241),(1286,544965795038658580),(1287,140203773083820),(1288,134152768102547),(1289,12147925126),(1290,1153060609606779061),(1291,9408708773486836048025),(1292,1153060609606975581),(1293,463906499438460975),(1294,9408668240540568223894),(1295,7010591510957722378375),(1296,8560329705973257527462),(1297,8560329705973257527465),(1298,139104127238318),(1299,1148557009106755767),(1300,9445872510600199151790),(1301,123614657439076978249580550),(1302,105015844151461),(1303,463901001544548359),(1304,1153060609204125822),(1305,7010591510958125162646),(1306,140200551833772),(1307,8560158546095726952584),(1308,140754468700269),(1309,69825498669118),(1310,1153060608667254963),(1311,77380661164109754487087264),(1312,572008835561537558),(1313,7932928714643804045462),(1314,1139511323186667673),(1315,9445602261634255134873),(1316,9408947493956987871391),(1317,572025878662783005),(1318,1098979476430561428),(1319,571992890495352870),(1320,562979093835186205),(1321,711652310518341665),(1322,4095636601008770613294),(1323,314470321433522053673241813055),(1324,2089231806845254059076751080964100),(1325,572010483352469535),(1326,9445881522749001547998),(1327,3320765255821304053764),(1328,2140029502323630850052),(1329,110621398467688930677891135),(1330,63475173286816934754680979),(1331,522450545815232548),(1332,4538421519069932724260),(1333,572010484829143110),(1334,1139531116677685405),(1335,34088551882790),(1336,468430992672694351),(1337,9408830389920510238877),(1338,137997232881726),(1339,3837377660034230853670),(1340,100617327853740),(1341,571992890495377446),(1342,1153027619828457632),(1343,77380034150470326601253037),(1344,562985691710398496),(1345,4612122903329531928601),(1346,1153058410315186360),(1347,140204578291884),(1348,140204444541112),(1349,562985691106377760),(1350,423386198426705945),(1351,4685909891719534927897),(1352,9445804950007846592688),(1353,572010485164728352),(1354,141304224751680),(1355,83015275585544),(1356,218254266122244),(1357,9187541525778134745284),(1358,1153027619828392103),(1359,75868175800576053846638739),(1360,549700692219197856098387468438),(1361,184665178586136593),(1362,74357940935341591244529842),(1363,201764276387884),(1364,83015275585556),(1365,4612235521359776161861),(1366,74355948497810652302508182),(1367,572004985123282975),(1368,1098979476430561444),(1369,4949479939901214698630587385962646),(1370,238708374114467845),(1371,1040433780048076967),(1372,707145415577936006),(1373,1067421839351775324),(1374,3837386668333064380454),(1375,127004800630824),(1376,7674638256168252850309),(1377,544968543952085012),(1378,8707655931444088512657),(1379,136901480063140),(1380,3800308532600386084889),(1381,864776896871931929),(1382,69825297104947),(1383,563003286043729945),(1384,609126650398519927660924878935),(1385,9408947493956786569375),(1386,122602056810528),(1387,292766964148076561),(1388,81915763957782),(1389,9445881522749001547966),(1390,6715326459403781218327),(1391,136903023714438),(1392,38387896237737305700835372),(1393,14161068164),(1394,391851654179504150),(1395,1044961022799282309),(1396,47833453846550),(1397,7121298997547969536157),(1398,8117288055794293702803),(1399,117661570228391),(1400,62870636653085369849487502),(1401,563013731270230067),(1402,4612208486565724725268),(1403,86867257270295),(1404,7674624745369370738828),(1405,17249017920),(1406,100615985537171),(1407,66496749943567612698148892),(1408,139644487065687),(1409,572024228724351007),(1410,824246153520529555),(1411,9224480056518695641235),(1412,8117553768722198667412),(1413,1824002384541089808),(1414,563003286043746333),(1415,292766963879641105),(1416,67626274054214),(1417,1153058409375260853),(1418,562985690770677785),(1419,571992890830749727),(1420,4058752127208035762198),(1421,9445881489759491326097),(1422,292763116058705949),(1423,62870636662092569238446216),(1424,1121523316177813670),(1425,963857191877664901),(1426,118209782145156),(1427,9445881522748464226476),(1428,79167588868105),(1429,85770296369245),(1430,9003038031501988372648),(1431,9076694401758298259591),(1432,38387490413869084560539692),(1433,468430991934283783),(1434,8781695141208258961583),(1435,572025877991710751),(1436,1153027619828269215),(1437,4990042272347147856988088550359193),(1438,9076838540034976899143),(1439,68725651431484),(1440,1153027619828261009),(1441,1040432130981879953),(1442,9445872497403643732116),(1443,4612235521360849805365),(1444,572025880273715260),(1445,9335065917328413089937),(1446,9224227823600260079773),(1447,9408708773487305965734),(1448,8117409653534122811540),(1449,126451958226985),(1450,140754468946149),(1451,9076843046387410083975),(1452,7010483411371250794591),(1453,9445881518900173889726),(1454,124806919266468),(1455,1022418282630906004),(1456,8523224525002509566087),(1457,67102393539577835217404049),(1458,8449437547608159715461),(1459,9076626847213997645974),(1460,76473819184913246393303190),(1461,495453140528439334),(1462,8117310574342186369157),(1463,544992186539229222),(1464,572025877991792671),(1465,1148524020133961878),(1466,9335178535360133865692),(1467,1153060609606852828),(1468,77379554359465331444252831),(1469,1139547611433050296),(1470,9076870068535266418886),(1471,69827377872958),(1472,9445881518899099844780),(1473,138548934615101),(1474,9445881510652762488991),(1475,1153027619828375712),(1476,9261364533069014925476),(1477,77380661402821424854696095),(1478,125355601207437),(1479,1139547611433066680),(1480,32946549349750620708782124),(1481,19275915559573569869821912760382242852),(1482,824258249557876869),(1483,138001058799764),(1484,824251651749724292),(1485,138553766912117),(1486,100066161860671),(1487,125356406153333),(1488,140754468831389),(1489,1098999269451530309),(1490,140203236270257),(1491,9445777926760882086064),(1492,77078356160953568625934520),(1493,572025878662602781),(1494,31131979875570177766735876),(1495,9445881522749001416894),(1496,1787959290313760772),(1497,869295894964731967),(1498,7010591510958125006983),(1499,144131132672245765),(1500,9408979023550479794357),(1501,436899747496984607),(1502,9408654724793481027741),(1503,141295700901952),(1504,257510570782376071020819980296),(1505,9445602264932790018193),(1506,1139516820946346144),(1507,140200686059680),(1508,62870636653085369849487496),(1509,25993897505195122300600324),(1510,9003056068993060610221),(1511,9445854496202495418552),(1512,47832917008403),(1513,34088551653395),(1514,968380035039142047),(1515,1153058410180960440),(1516,477902285929814555621947809812),(1517,572010485097168925),(1518,436896997979987999),(1519,9003074085041173471396),(1520,1098984424232886436),(1521,391851654649405465),(1522,1153060609204125883),(1523,37479061866046405432672284),(1524,37478951172067865758367772),(1525,1148557007630377119),(1526,1918587496001439842308),(1527,1026918033095172228),(1528,887303695062114436),(1529,247715573772001288),(1530,1153061707843354814),(1531,1035953266741813289),(1532,4464566959640202780692),(1533,1153060608130064541),(1534,1121526065091354820),(1535,824246153117843588),(1536,100615985488004),(1537,3837386691973973729321),(1538,9187519006128649724039),(1539,1823973793681547270),(1540,69822679752751),(1541,247725470047715335),(1542,1148524019664027807),(1543,435807185773826451725500874887),(1544,609136019573626447386241253544),(1545,140204712665245),(1546,1121527164602982497),(1547,69825297080351),(1548,9445854496202428293304),(1549,9445800446957035438264),(1550,14646962519995230396420),(1551,279253416822431769),(1552,19345063877848428137775132),(1553,140754468831457),(1554,563003285842878496),(1555,38083524784860919274766366),(1556,38083524784862568542208030),(1557,4280131071041889673252),(1558,1153027619291398207),(1559,125358017388685),(1560,8412706204990445977757),(1561,391858252256043033),(1562,544994935452770340),(1563,9335065917328211648672),(1564,563013731270230075),(1565,436899746758762521),(1566,9408965508355497582782),(1567,69827176046639),(1568,69825296998447),(1569,1148557009576886465),(1570,1139541010806202527),(1571,8117513249521168187526),(1572,238708374383042582),(1573,436878302859436054),(1574,436884899660742676),(1575,614092011044910076936628404372),(1576,9335178538107838931125),(1577,1148557009106772159),(1578,1153061707238989983),(1579,9408852909568585629841),(1580,9335065933273747423377),(1581,4575283472122811891761),(1582,68009715161149554038136982),(1583,9298163434072474353694),(1584,1153061709118496990),(1585,9445881514501254799550),(1586,1153061707440578750),(1587,4575283472122610548785),(1588,6789163011583102156828),(1589,9445746397714998100125),(1590,167679415926828),(1591,2361444477154332344336),(1592,35062833733974056664997893),(1593,405368501919383568),(1594,9445872510600803164317),(1595,9445881489759491514544),(1596,9445881514501254660255),(1597,1153061706232479903),(1598,342311506240749574),(1599,139105000063133),(1600,1098984424232886420),(1601,1148557009711120606),(1602,1121502422235496596),(1603,9445881522747390484639),(1604,279253417023758361),(1605,55616823417926319323906193),(1606,292768063391268881),(1607,572025878461554743),(1608,571987392802840601),(1609,74357461301979076927676551),(1610,19042574141505591390339090),(1611,9335151507164830122148),(1612,4686035998007800373303),(1613,468430990793400358),(1614,563013731270271035),(1615,562982942461566996),(1616,4279937388216808874004),(1617,30239858483222),(1618,7121271971551890374815),(1619,121506840191070),(1620,114905475432540),(1621,436900847075713049),(1622,1148524019664019613),(1623,571992890830741529),(1624,121332028120386467543837097988),(1625,178126320082948),(1626,292766964819157017),(1627,9445795942808658911401),(1628,9445881522748866961599),(1629,9445881511203122577584),(1630,4280131071041889673284),(1631,9335178524913699397813),(1632,1139516820879220900),(1633,571992890830938160),(1634,571992890495377430),(1635,837765198739808397),(1636,4280113054993441464356),(1637,4612208471721847963684),(1638,2515249074903823188992562502352900),(1639,7563957791726800871560),(1640,9445854497302006735029),(1641,9445795942808726134960),(1642,4464382312055480492057),(1643,9445795942808591663279),(1644,436884902144081949),(1645,436899747228549151),(1646,139103590686940),(1647,7932955736241568268438),(1648,1648386740299874343),(1649,1139547611433074872),(1650,8523224525002509721750),(1651,806208109000695828),(1652,8449437548707872800916),(1653,30829748465705265861550086),(1654,9408663734191356371094),(1655,1098978926540431508),(1656,1031424932129874068),(1657,423386197419933718),(1658,9408654726441876037777),(1659,1031427131354554537),(1660,7121267464103569645718),(1661,8523251547150365376678),(1662,9408911461862038323398),(1663,1148545463832068262),(1664,38386715538020300621275180),(1665,604186074354943536044875022504),(1666,139104932896988),(1667,727940178971584252433408524294),(1668,1040457421293019305),(1669,139104060408001),(1670,423386197889835033),(1671,4612235521359775965229),(1672,16617114660564635238629881849370001412),(1673,4612208486565254938669),(1674,391858251249369095),(1675,1468229559052197894),(1676,4685909891719199383574),(1677,572004985794191382),(1678,101167217918105),(1679,572004985794191385),(1680,3006791),(1681,572017632124526614),(1682,184665178586120209),(1683,77378373727303969975558297),(1684,140204712976574),(1685,3320801288470640820242),(1686,1153061705090981983),(1687,9408961009155393257656),(1688,9408961009155392864425),(1689,631423777755100336306609701014),(1690,572025879535558743),(1691,7121271971551890366617),(1692,130618134431408136),(1693,609136625549358436973200851078),(1694,3468379737510098706453),(1695,436899747228540953),(1696,140204444541154),(1697,9076653871010986516646),(1698,1121526065091354845),(1699,1130537661654139028),(1700,12839492372788973019164),(1701,436900847075991577),(1702,4685909894469454929945),(1703,4685909891720273322016),(1704,9224227823600595624093),(1705,114905475432480),(1706,571985728915503451014106456151),(1707,436884902009765913),(1708,9445872504003465158832),(1709,139101979811997),(1710,544996034964398118),(1711,1153027619761332384),(1712,9334921796642577686697),(1713,3837386693623106936873),(1714,126455112474729),(1715,83572547723273),(1716,4464575992129231691817),(1717,544968543817842708),(1718,287233524986002377121798103078),(1719,178128199131145),(1720,405366852517666820),(1721,4280099517803394138117),(1722,3837386660635610390535),(1723,9445854496202495025321),(1724,463901001544704022),(1725,1139547611432681641),(1726,2990417),(1727,4280099517803394310164),(1728,47833453633555),(1729,1153058410180567209),(1730,33539064520742),(1731,761192459464155268),(1732,391843405828882440),(1733,140754468700333),(1734,10846928735012546469897),(1735,2804215865172004241414),(1736,423386199231766547),(1737,9371702663459204046949),(1738,47832447107091),(1739,423386197419933721),(1740,1144031963700273247),(1741,292766964148019217),(1742,69826371084375),(1743,572017631654305817),(1744,572017629976780822),(1745,3763487110841554223108),(1746,38386900045993434027507756),(1747,53332622811168),(1748,30829305680793252013326340),(1749,8486529194685113376822),(1750,191870819483724),(1751,37480131907819716311875612),(1752,572010483352567839),(1753,1967626491485306608785084436037664),(1754,75264192389006769999233048),(1755,609138438975003848568770707606),(1756,901257829137551587253078556713),(1757,436884902143983641),(1758,1475820599486753849348),(1759,2353007120167293719528285115924486),(1760,17531416839961858464342022),(1761,136905774579814),(1762,14905261978522136944672),(1763,563003286044024861),(1764,4058752127205888016406),(1765,572013781216305199),(1766,8560118009301034123397),(1767,3542193746400837730332),(1768,76773430936409219302653972),(1769,1783478785128718412),(1770,1648378493358686257),(1771,77078245480485829779841196),(1772,391847256133115929),(1773,572004986935042073),(1774,76774685463631068784238654),(1775,572025878663061566),(1776,117661570228361),(1777,140203236565158),(1778,463904850171043881),(1779,45944493992313765820006417),(1780,3800452665381587591193),(1781,3837138962656239230993),(1782,4685972946511357853718),(1783,9445881521099197178046),(1784,1071984270166507591),(1785,572025879938302044),(1786,4827785482278566801817606686490711),(1787,3210048751038498021398),(1788,391851654179504153),(1789,4501528025423814213651),(1790,423386199232012307),(1791,9445746397715199426717),(1792,572008833883758630),(1793,8154032891064450818073),(1794,38387232159450402621153321),(1795,4280113054993776877613),(1796,38387232159441056772317225),(1797,9076622340864583655447),(1798,463904850170945558),(1799,126457663250599),(1800,572025879938302012),(1801,4686022487208918261815),(1802,2576175538225075449395465706487852),(1803,454896551270432809),(1804,126457663250575),(1805,17114986961677228093904426061900455940),(1806,2089231806845364757556692634509333),(1807,17531453733450004876681220),(1808,1783461190794838047),(1809,572024229798355023),(1810,122408203811973330150506500),(1811,3837377666631099293704),(1812,69826370871355),(1813,1842033274382549031),(1814,122405252013124181435760646),(1815,143617668984422448746939432964),(1816,3800452665381587591190),(1817,563013732344258651),(1818,1842020078028251140),(1819,14646899455855209553926),(1820,563013732343963701),(1821,9445602261084029583519),(1822,391843405828792327),(1823,30829748429675369062522886),(1824,105007723020320),(1825,1819524072808636460),(1826,91813382119446),(1827,554003234286264358),(1828,33551012273072582468943916),(1829,436896996973273119),(1830,240189082819664412155060797484),(1831,14647106637931078631428),(1832,287221736446443472858439368745),(1833,63475357754257671850197139),(1834,436884902143926289),(1835,391835709247488007),(1836,98531291680769657035685929),(1837,14905541204448350019613),(1838,391848903789715476),(1839,15089828495700107870212),(1840,123616465476733266517180420),(1841,906210194384828244073138995238),(1842,4280086028997496553522),(1843,572025878461669447),(1844,572025877991931983),(1845,9408852908465047462033),(1846,1148557008704037023),(1847,4612235521360380043309),(1848,3837138962656105013265),(1849,3837314625581896466439),(1850,626466576952146184164456439976),(1851,76473561164703732423573598),(1852,36876517642827479434805287),(1853,869283245211238428),(1854,36876517606787136805552167),(1855,66498041341771702936240182),(1856,4095641094161963606038),(1857,4685936904520669257750),(1858,274854124593148583168899940393),(1859,292763115253374996),(1860,37479061866046405634015260),(1861,454899300049461268),(1862,4280086022948169146423),(1863,74357498236005667501957255),(1864,75866884406893704238850142),(1865,106115691372716),(1866,74356059178275094828253334),(1867,468400752277233669),(1868,292763115857453076),(1869,1837538475210555468),(1870,2576009637333004807194080471728132),(1871,59847953106111429574983815),(1872,69825297096763),(1873,140203236565190),(1874,869294244891926676),(1875,141304223498304),(1876,200662080077828),(1877,633902378470167539329960165406),(1878,238715522013962260),(1879,1153061709118496958),(1880,9445881521098123124919),(1881,76471236537145840095379486),(1882,9445872502353862099113),(1883,1099008066954502340),(1884,98530332310453589293457414),(1885,16321605477540953281576964),(1886,869296445055221784),(1887,7010591510957521100935),(1888,14905261980171605827628),(1889,1013416031178530973),(1890,8301904129063793197215),(1891,9003056068993060544676),(1892,1099004218327802025),(1893,1153061707239055532),(1894,477900472098300216717811622043),(1895,9445602261634724995232),(1896,77380661420849020724936863),(1897,77078356052834191414648980),(1898,77078097798420458015973548),(1899,4612208495363965329461),(1900,554006529867948068),(1901,1819489987679658030),(1902,4280113056093489889316),(1903,1153061707239112815),(1904,222852783929048801469377454126),(1905,562985691710447648),(1906,8117288054694178070661),(1907,53199193144132843315757192),(1908,144128933447737351),(1909,12483698857),(1910,391842306719981593),(1911,66497340266405617623793809),(1912,1013398437381013534),(1913,14315123785353289572356),(1914,824246153117745284),(1915,391830211957825556),(1916,5192928284428498070106432943407262),(1917,140202699489439),(1918,4280099524400665477165),(1919,8523224525001905586323),(1920,9445881513402145546409),(1921,8523287575947384266902),(1922,10847144917140509089798),(1923,88859811269309687924940806),(1924,8523251547150365376681),(1925,7010591510957722427527),(1926,4462608015089297244764825885843604),(1927,76472859994754360032960671),(1928,55616823422433217687486599),(1929,455616342612931225477283119236),(1930,6789226074075533926550),(1931,8744801653059497803942),(1932,4280135550448905371693),(1933,9445746397716005118112),(1934,9335065933273747808416),(1935,1013416031379972256),(1936,4686022469615054454831),(1937,1153027620231135392)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2728312,get4 s2728312 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2728312 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x34ee3298d3b0c71 0xa6a610c2bb1841 0xab418c8f259bc2 0x26e451182ef09d2) (w 0xcf437583810ca6 0x1fd2793c717070e 0x194c5e74f29855e 0x3cb611989b69e57)) (q (w 0x2564d289f90129 0x56a4d2c68d0c69 0x170425249f9824a 0x3cc62e08f1c9e5f) (w 0x2dda607c06b181d 0x26dc1564f338f46 0xa741708cf716ba 0x4041ae49b78532))) (q (q (w 0x2d7654c8dd28203 0x28124dbc237136d 0x28161b0835d0672 0x14ea18bc317181d) (w 0x1b6c3954c0f88fa 0x314638187a118a2 0x129267bc0090489 0x1dca79ac57f0b1a)) (q (w 0xe46d44f3785b2 0x20a64148b8a9e73 0x361a5c5c20d1d9d 0x3dc32b89b700e6) (w 0x26de3888d3081ef 0x26e42748eeb1e49 0x99c6728f03067a 0x361e2058f209a63)))) (q (q (q (w 0x1f2781c47b0a69 0x16cc6074f218cf6 0x3cee0b9800e9e4b 0x18a269dc2671a75) (w 0xb8413b4f3d8072 0xdd416a8c289e7f 0x12dc3324c299bb2 0x3d0e54c8e209e83)) (q (w 0x2e2a7a2c4410715 0x1c5c69d4b8b872a 0x196437f8d769a77 0x3d260bb819a9e8f) (w 0x19647a5c6ff0e55 0x11fc23e8a5e8cb3 0x3d3612b8a6094bf 0x8aa790c47b1e41))) (q (q (w 0x3d3e1a8835307be 0x3b027a8c7bf1c85 0x111c56d4ec187fa 0x349a34bc7190d2e) (w 0xc245144adb83fa 0x3d4e02f8ab49a4f 0xcf47aac9a50559 0x1c8421d838b0dd6)) (q (w 0x3d6600a834c9eaf 0x166c2d28c871339 0x3d7615b8be69eb7 0x3d6c48f4f5f877a) (w 0x1f4c1464f5b8b4e 0x3a7610f8e9c9ec3 0x1242171c2e31451 0x8843004f63809e))))) (q (q (q (q (w 0x1a8c2db4f658bde 0x2a8e0f58aa29ecf 0xf2692c1eb1a49 0x304201ec7a1074a) (w 0x226254ec383153a 0x31142324a399472 0x32e46944c118ebe 0x15862b084a4988b)) (q (w 0x264a64bc705192d 0xe547874cb99b26 0x35866b08e929b27 0x1da787c9d31e45) (w 0x349c2344047808e 0x49408f84c69a4f 0x30b60e48c2c9ed3 0x216a7b5c39508c9))) (q (q (w 0x1a2c2524f6d8fb6 0x2d5435a873d1edf 0x340c30582bf097e 0x1c1433485f30c1a) (w 0x191c322895f12c2 0x3c0225fc63f04f2 0x1a341564f018ce2 0x19c4371873f051a)) (q (w 0xfdc51287629ee3 0x3dce3b086e30e7e 0x25c27bac43f0559 0xc4c58f4f778c9e) (w 0x36de3908db6963f 0x2c9a6a8cd510559 0x190c6154f798d22 0x1a3c2b087829857)))) (q (q (q (w 0x19c43378b27146a 0x1e3439d89fb0ec2 0x1b6c5aa45618e3a 0x77c4804f7b8f3a) (w 0x340c15f860c9efb 0x1cf42c28764857f 0x3dfe1238f208b0b 0x7124f4c43f13d1)) (q (w 0x19245ef4f818876 0x1b8c3968f6097bf 0xdee1bd807c9ec3 0x17927c1c43b1129) (w 0x7a40b04f8589ee 0x1efc76d4f8780c6 0x19d421d8d509f13 0x3a741a74d518eca))) (q (q (w 0x3e3602e815e9f17 0x5aa7a2c26d1e89 0x2342644f8f840a 0x3e4e10d834e9f23) (w 0x2fc27a2c7211e89 0x1bf44444bf1805a 0x2e5619b8b949113 0x31f250fc39b143d)) (q (w 0x1e3c0424f958962 0x358e3218d62810b 0x356263ac70d18e9 0x1bc46f94d598f46) (w 0x39ae1008e6a9be7 0x314204ec3a10139 0x1c841fb4c51874a 0x1f4615a87d087ef)))))) (q (q (q (q (q (w 0x16c2687c6f91a1d 0x1bec6b945b18a1a 0x375e38e8dd69ae7 0x3b3a77ec6fb1df9) (w 0x83478f4ecf872a 0x28fe3cc8a3e9e3f 0x3b5a5a3c6f9168d 0xeac56d4ed78df2)) (q (w 0x3de1d380f695b7 0x344a7b8c64f1ee1 0x1e6c04b4d138df2 0x3b563708ed4812f) (w 0x252762c3a11d89 0x1bc43a940958742 0x2af612a8abc9f2f 0x3a426dcc6431b71))) (q (q (w 0x7dc7664e918dce 0x3c1e0028f069d9b 0x34c27b2c6431ec9 0x7dc7864d318ca2) (w 0x35463828d509e1b 0x27b23ecc6510fb1 0x14a43048c470012 0xd8437387650dda)) (q (w 0x43c1ae87090b2a 0x2fee63a8bfa8c13 0xc5a51fc395147d 0x80c762431783ea) (w 0x2560fb8094988f 0x3b9263ac6fb1ec9 0x1c4c5c74ec583ea 0x3b965978c04971f)))) (q (q (q (w 0x3a7b2c43f0ff5 0x28927ccc06f00d2 0x3e6e3b087630e7e 0x1b8c39f8f2d0559) (w 0xfec6f24f9d9aa2 0x1b6c373838a9f3f 0x3cbe2dd8f2e9f43 0x2a8621d8b631541)) (q (w 0x34a25b1cd210d09 0x1e3439d86971eca 0x5e60bc83d08d2f 0x702690c1df02b5) (w 0x87c1a94fa382ee 0x3e9e1cb8bc49f4b 0x3ea60f381ed11ad 0x1c4452e868f0949))) (q (q (w 0x3bea52ec59b0f16 0x1cec48a8ed11112 0x2226209878b0e22 0x2242768c7091659) (w 0x24aa7d5c2110746 0x191c48d4fad915a 0x19044984faf921a 0x26125fbcbf7125e)) (q (w 0x1dda7d8c92d0c8a 0x16945358e011efe 0xe127dac4071f67 0x28d27dbc6dd0dd6) (w 0x3c063c68d291e02 0x3ee64c986411331 0x19ec1c583fb0eed 0x44c31c807d0dd6))))) (q (q (q (q (w 0x1c84535853708f6 0x163c3b14fbb8b4a 0x14d22c7c7a30cd2 0x1c245024fbd8c32) (w 0x1c245f282ac940b 0x2f96320896e8e13 0x1b5c3b04fbf92da 0x16547b94fc18dc6)) (q (w 0x3a1c47e4fc38e42 0x24ac4b682211f86 0x1fbc52b4e879272 0x3a1a52bc9ab0ee2) (w 0x1e744b84e878e0e 0x25aa743ce871f87 0x3f1e4b88fc58a96 0x24042ca8b431f35))) (q (q (w 0x3a1a5a1c9191196 0xec45c74e879eee 0x3a1e2258e8712a6 0x390a7bbc32f06a5) (w 0x3ddc6dd87bf1d32 0x56a7e4c06100ba 0x145c5324fcb8232 0x3f36091815a94cb)) (q (w 0x3a2c1a682271165 0x155429a4fcf8df6 0x345e43088651a2e 0x15547e8c1230a6d) (w 0x115a7e9c8651a2e 0x165447e4fd59c86 0x9727ecc7611faf 0x1e2c3b0425d8072)))) (q (q (q (w 0x35146824fdb8e76 0xf847ec4d458cd2 0x25c46a28e869fb3 0x16042c884a49a8b) (w 0x2f3c1cc89489d0f 0x193c38389590f42 0x28a25e7c9711a8a 0x1162187c469061e)) (q (w 0xd326a2c3c71c86 0x278a140c45b0502 0xc442344fdd8e0e 0x2ac2524fdf9f36) (w 0x1b9c3388c7e9fc3 0xee43908895070a 0xf4c1e34fe38e4e 0x3e0c33887649fcb))) (q (q (w 0x3fa66a785e49fcf 0x3f727f5c3290715 0x1cec630859b1082 0x3fbe29585509fdb) (w 0x3fce2ec8ff18e4e 0xbd41f94ff5979e 0x24041f082809fef 0x3fe62c4859512ba)) (q (w 0x1b9c1c386711565 0x1d843b18ab38dca 0x1c1c7fc87211f82 0x1c9c0b081130772) (w 0x3fee3388c229ff3 0x3fe4486892d1f06 0x1c9c1dc8113023e 0x1e8c3c6898a9ff3))))))) (q (q (q (q (q (q (w 0x1efc1e98d449ffb 0x3ff47538e990502 0x584091811900c2 0x1e8c49642819ff2) (w 0x2f3c7fa8ff90502 0xa060ad89491272 0x197c44cc6471131 0x3a663838b429a8b)) (q (w 0x308c7e08ab30ec1 0x2ace2c487070e42 0x3a660f481df1d32 0x162451c8cdd12bd) (w 0xee474c895d097e 0x1abc5ab44bf8e4e 0x3c05e80c30dc6 0x4340dd8fe7063e))) (q (q (w 0x2c1404581a3033e 0x24047c185951fc6 0x1c9c1dc89191196 0x77c3d187070e42) (w 0x3a9c0e481e90d5f 0xa0408f8ff5097e 0x2aca25fcbcf0226 0x44c25f893b0f46)) (q (w 0x2f3c39383b91fea 0x2ace72e8958897f 0x1b9c39f89651449 0x16243838c230ec2) (w 0x3fd4559891512d6 0x28965e787270772 0x1abe03181c90d5d 0x2ace044810d0345)))) (q (q (q (w 0x3a662c48b29001e 0x14e47f1c4d51b45 0x3f9e367832f137e 0x24540a381411d31) (w 0x77c357896b11fa 0x3fd451289591cba 0x12fc0ae82810392 0x1e8c7fd44bf979e)) (q (w 0x13fc05f46af9f06 0x1640cd81770372 0x30040ae8089021a 0x230447a86af0226) (w 0x7a40ef8589121a 0x12fc494892d1cba 0x2f3c39383b91fea 0x6e64a482810392))) (q (q (w 0x1704140c0ab0389 0x1b342388602897f 0x71427180c489ff 0x9b47d046af8156) (w 0x230623487611452 0x246a512cff512d5 0x308c32f86751132 0x10c42178429055a)) (q (w 0x1c1c089811f1182 0xc3a214c7a70b12 0x23063d385890e0e 0x23044b686751d25) (w 0xd4c1108c231ace 0x10a40ae80611fce 0x395c3d386170dea 0x22fa214c92b1272))))) (q (q (q (q (w 0x56c08f890d00c6 0x724101821302c2 0x6e45e78a250852 0x119c171846c8853) (w 0x7247b4815a85c7 0x1c1c2c487a705c6 0x6e421483b5129a 0x238c7fa8bcf0e4e)) (q (w 0x10a61fd8fea8373 0x35da33acf5b0bc5 0x1c1c33a88c18ca6 0x99c1ce8f268ceb) (w 0xd442148456944b 0x1c8451289631342 0x19d43ac875b04ce 0x2b2c2b5852b0226))) (q (q (w 0x23047ad44298b2a 0x10a40ad46758e0e 0x288a214c5951596 0x26863298d3b00a6) (w 0xa546e682c50489 0x294c0ea8912848b 0x914160843b02b6 0x1bac2f987650706)) (q (w 0x289408989a10dc6 0x1c1c2958653073a 0x263a160c2670e42 0x3b6c3df82270cd2) (w 0xd4433882ad0596 0xca419e876506a6 0x258c390838b1f42 0x19c453a87648ca7)))) (q (q (q (w 0x111421d899d0b4a 0x48c48f865307f6 0x1c1c089811f0232 0xa94213465384ce) (w 0x7b4329815a884f 0x6e421482c112c6 0x263c7818d088853 0x194e38386751182)) (q (w 0x2ff45658a931325 0x148c2b585950eb6 0x247a160c78b0582 0x99c089811f1eae) (w 0x3424796847b0a72 0xb044c785f30c9a 0x10a436086fb0ca6 0x39041c542c18372))) (q (q (w 0xb0443989868853 0x21cc4a042c18372 0x1d82160c1b90582 0xb044a446539ee2) (w 0x25c43cf88c08583 0x152c4a946758e0e 0xb060dc82c10cea 0xa5233ac7a11181)) (q (w 0x117c749875f058a 0xe5467283810dce 0x154222fcecf04ce 0x19d629587070cea) (w 0x1b062c487211ee5 0x1c1c33a86510f4e 0xeb43d08f2a8ceb 0xb0433a89530eb7)))))) (q (q (q (q (q (w 0x3b82160c1b90e0e 0x26ac1a887ef0816 0x369c36786c70a1a 0x1bd42d28fbb0712) (w 0x24046a6890a8ceb 0x3dcc3cfc56b0b2a 0x3c0439083e11283 0x25147018f729343)) (q (w 0x115a511c7211276 0x28960ef8d211c16 0x26841a883291282 0x99c3908a230dea) (w 0x2b2c2f149419e02 0x3dcc2d2856b0b2a 0x1c844a0895d12ce 0x19d44ba49419e02))) (q (q (w 0x18d233ac26703da 0x1b8c3968fa1031a 0x1c847ab86710eca 0x7a476288ca831b) (w 0x44c600815b021a 0x99c3cf8901031a 0x63672e86751232 0x1e7e1f08ce71449)) (q (w 0x1e3433a818d1ff9 0x1c8413386f50f3e 0x1b1c2868a56831b 0x7b42d28da71f76) (w 0x1e340c6893b128a 0x2b9a0c6c2670c2e 0x250233ac5f30472 0x6360dc82c1031a)))) (q (q (q (w 0x19ec03e89b915a1 0x1b1c4d5877107f6 0x1e7e39085a51f76 0x6344ae82670fee) (w 0x1c1c0dc82c11282 0x6343d186c0831b 0x3b6c7e7418d8e0e 0x102c2278fce8583)) (q (w 0x1fde32881b88d83 0x25061ea83e51035 0x206a0c6c7f70319 0x117a3fbc3d907d6) (w 0x56c0898ce50db2 0x1e9476781c9072a 0x6360dc818d0ca2 0x180a0dcc5911df5))) (q (q (w 0x6344a4445f802e 0x19443cf418d91c6 0xcb41a849a184ce 0x18f43758cfa9447) (w 0x26ac23d867b07f6 0x1c8429b853b1a46 0x19ec6f88be2944b 0x49472281251b42)) (q (w 0x295e2878da89453 0x38f415b83bd1c7d 0xdd46c48ac305aa 0x4941958a0d1bb2) (w 0x33cc7bf8d2294eb 0x60453a4acb951e 0x24e4092832b141a 0x6060c686171b12))))) (q (q (q (q (w 0x3312568c0fd15d9 0x105c52b4aed824a 0x4946868cf30a6e 0x152c3ef899c94af) (w 0x3f6a5e7c7070b12 0x24044c3898b0b2a 0x1c1c0928d21189a 0xd34158845a99cb)) (q (w 0x2bb40c64ce787be 0x34245e78ce49a13 0x2b2a5e7c18d0302 0x2562565c5a5024a) (w 0xeb47954bcf979e 0x339638387a712e2 0xc5c4e987a51a4d 0x16545598ad1001e))) (q (q (w 0x75448388d1123e 0x56c0e481e103d6 0x33944c38707024a 0x6043838bcf0eb6) (w 0x10146ec4317831a 0xc5e18b893891a3 0x25c25e7c6fb1afd 0x6341b483b1171e)) (q (w 0x25c2672c3170302 0x6047e34d098302 0xb1c05e41818bb2 0x117400789d30146) (w 0x2e84568830f1566 0x23f448a85951682 0x75402c87a11652 0x5740ad81c903c2)))) (q (q (q (w 0x1c1c092892b12d6 0x3394684818d062e 0x19447da41818302 0x101c2d289ab031b) (w 0x6060c088e2858f 0xc5e2d289ab1f65 0xdd43d0c0450a75 0x16543b04b41825e)) (q (w 0x98c7cd4ce58e0e 0xa5c6f0807c9a13 0x17ac78e86ad0d3e 0x3bac6ac469f8ca2) (w 0x1cf431a868b094a 0x194436d86e30e7e 0x1a7c67b84908d5b 0x19442f58f171e3a))) (q (q (w 0x342435687608d3f 0x33de2c487070d5b 0x1c8438386511ee5 0x33dc4a689010b2a) (w 0x37d267bc18101da 0x1b8c373872d0fa6 0x12923e9c72d0bb6 0x3cc43b08d098e7a)) (q (w 0x162438381f918d6 0x31661058c589a77 0x8846b383010515 0x3ebc48d8913117e) (w 0x316466e8d3b121a 0x1a9c4dc48bf8b12 0x1a344b285eb147a 0x247c7cd81f904da)))))))) (q (q (q (q (q (q (q (w 0x16d447e88bf12a6 0x1c1c0c080ed0b36 0x12924b2c5890772 0x165c2524a3d88e6) (w 0x22fc48a85c10b76 0x31661368f9a917f 0x47c68f8947144a 0x25c42c48707117e)) (q (w 0x3b41dc896511fa 0x2a5c7c148bf8302 0x2d0c153806303d2 0x165468f89191f36) (w 0x2534496890112ba 0x3b467b83b9117e 0x1e7a45fc7070302 0x1f4c3b0479f84ce))) (q (q (w 0x2a5e0f6845692cb 0x16944b2cc5912c9 0x1c1c47e85951292 0x22fe45f818101da) (w 0x22fe45f87a312d5 0x368a5a1c5d91fdd 0x348c26b815f00ba 0x2d0c45f4cf78a76)) (q (w 0x47c2da8a24917f 0x99c1ca8ecf1cf6 0x353610682e29a77 0x23e44a683b50b2a) (w 0x25342ca86ac9aef 0x1ab63838d3b11f2 0x16d42a88ef11e39 0x1d8468487d30b36)))) (q (q (q (w 0x23f42ca8c591ab6 0x22fc383844b0a56 0x1ab46bb818101da 0x1c1c45f818101da) (w 0x1ab42ec85508d5b 0x88414346ad8a56 0x22fc3d286ac98b3 0x48c7c646ad9272)) (q (w 0x259269dcc07117f 0xa9c34f49658b2a 0x3bc47cd87630b36 0x2574753853b0b1e) (w 0x19446d48acb008a 0x49430b852b04f2 0x163e2ca8707048e 0x1d842cb8f311a11))) (q (q (w 0x244c4ae8ea71de2 0x39622cbc5950e0e 0x14ec691863f09ae 0xacc2cb85a51596) (w 0x1efc1a7885d1036 0x24a41268e9d0f6a 0x105c20888fb0b1e 0x37646628aaf06ea)) (q (w 0xcac09286170dea 0x163e0928d18849b 0x39c1268cc512c5 0x24e409280ed01de) (w 0x349a126c6ad0302 0x15442c487a70e0e 0x36a401c815f0392 0x4941ba852b04f2))))) (q (q (q (q (w 0x376420b83fb0656 0x88410d8d108b2f 0x295c0228a8e8d3f 0x21762d2812519e6) (w 0x21723d3c7a71a99 0x39ec193815f1ace 0xfec23384650392 0x165c1da8dd9155e)) (q (w 0x1ab409283690c2e 0x60407380ef01da 0x295a126c24d0f4a 0x165e0928cf30f42) (w 0x2b7a126c24d1271 0x141427084790012 0x269433786690c5a 0x3f14126462d861a))) (q (q (w 0x3d8467288fc8d5b 0x1e7432785a501da 0x9360c0824d0d5a 0x194e2ca86531a15) (w 0x1d8c3ec82630c59 0x3e6c346864f0e26 0x18b637e879d0b2a 0x194e3ce86fd0ca5)) (q (w 0x116c22b8401078d 0x93612689388d5b 0x339234fc32b0d3d 0x16e425247a18e76) (w 0x21663080850cde 0x1f6639d8719138a 0x21767fe890b1202 0x25d24b1c7a11315)))) (q (q (q (w 0x3b442e89630fb2 0x1f661268ffd0302 0x333242ec12515b9 0x15ac69f4963899a) (w 0x1f665a187d89317 0xec252bc24d12e9 0x18b65c786530c5a 0x268a2b0c6fd0ac1)) (q (w 0x2b7634a89a38ba2 0x1bf456e8e870ec1 0x25723c5c78b0e76 0x234648c894d11a2) (w 0x175624f84a10ba9 0x23f4609862d11a1 0x152c52b85610f16 0x1f640c080ed01c6))) (q (q (w 0x31840dc87608303 0x1c1c316c73b0f1a 0x1e2e0c0824d128a 0x1cec4e2878f0109) (w 0x60412689450e32 0x1e3e3838760810b 0x25143ecc78d1fb9 0x24ec4c5824d0302)) (q (w 0x6043c5890f010a 0xb401480be810b 0x143429b402988f2 0x238a23cc5af049b) (w 0x1f94079478b810a 0x143c6fe48d18f62 0x27160fa8eee9317 0x234475d850f0a6d)))))) (q (q (q (q (q (w 0x91c7908a6a94af 0x169452789ab0eee 0x9245374add880e 0x1c9c4ec4adf882e) (w 0x2cf659e85349827 0x34461cd81371dfd 0x1dda69fc9eb0f15 0x2fa59ec9ab167a)) (q (w 0x4bc60540bf8146 0x19c47a282ac9817 0x1d843b186e70e7e 0xa7e40e829e9a9b) (w 0x1944354837f08c9 0x3dcc3b187d31d22 0x22521bfc7210ec2 0x19c478746a99d26))) (q (q (w 0x1f4e3b087630e7e 0x356e07480f10f7d 0x2c0c7398ebb1fcd 0x1b24367834d003a) (w 0x191c70b8221114e 0x356e6ad87f69aef 0x385a382c70517bd 0x10cc5d44bdf8656)) (q (w 0x35ca6bfc71d072e 0xcbc63e4de181e2 0x197c6214df1869a 0x27e26fac221186a) (w 0x1a3c35a4dfd81da 0x1d7433486571d0e 0x382e20a8e3e9c07 0x35e2722c1251895)))) (q (q (q (w 0x314c2324d798656 0x3a1c4ed4c539886 0x39ee21c8c7b0e0e 0x1d8274cc5810949) (w 0x3b162528ebb8b02 0x3e9a770c69305e1 0x7dc3e94ef183fa 0x3c0e3838eff8b2a)) (q (w 0x38c2787c11f1891 0x10947b54e31825a 0x242c0f08dfd12ae 0x2b6c19188f11e06) (w 0x1edc46a4f17834a 0x3b46fe8d25084a 0x3c860f08425834a 0x11a45b78f6d1325))) (q (q (w 0x37941ba83fb0a66 0x3bc44ab832b049e 0x266421288f103fa 0x73c78744259266) (w 0xeac1918c529e1f 0x11a2793c7071686 0x19c42168c5302d2 0x38c449541699886)) (q (w 0x166c4b789151292 0x10b40b486a10f0a 0x1c1c6bf8c430ce2 0x1c1c6228f271686) (w 0x2d0e0928d7882d3 0x1abc0de85650389 0xe8c50445658152 0x10b477c85511272))))) (q (q (q (q (w 0x176462186710a56 0x1c1c4ed85810a4a 0xc8c1d084648d5f 0x314e23d853a9887) (w 0xd7a6bfc1251545 0x1b9c718c3a1045e 0xe846218c1113a6 0x10fc63d4f278646)) (q (w 0x2b2221fc7fb094a 0xaa42244ac98832 0x4241b34449854e 0x20fa795c1fd0746) (w 0x27b27a2c42d0ce2 0xd042948f5b8016 0x1c1c76240dd81ba 0x24721a0c8bd0e76))) (q (q (w 0xf8447c4ec59c96 0x3aec77c4f61928e 0x236a75dc73b0e0e 0x231a77cc8f51c8a) (w 0x39144714f6b9546 0x3c3c47c4f7191fa 0x3c3e7b8891111be 0x268a7b8cc7b0949)) (q (w 0x3f742c084a50d1e 0x2abc48e49a3917a 0x1d7a6e1cdc31eff 0x10646ec4c1b9836) (w 0x24ac63a896c9f1b 0x1c1c3af865f1b86 0x30aa6e1c7130db6 0x1bec110875f0cbe)))) (q (q (q (w 0x253c4a889271f5f 0x1b6c38b87131b86 0x3e3446d4dc38e0e 0x23627c6c933121a) (w 0x23f2557c8f1155e 0x2abc48a812506ae 0x246c56488e886af 0x2662557cc751326)) (q (w 0x197c4958aaf1efe 0xd5c2ca86531a16 0x245477688fc86af 0x3a4c54e4aaf91c6) (w 0x19c437389490732 0x16543298d0b0ec2 0x1c1c6e18357155e 0x16541cc8f0e86af))) (q (q (w 0xd5c6828f7b16f6 0x3b45e743578a9e 0x312c481465391fa 0x3be460981250ca6) (w 0x194e3838eff0656 0x2a72557c7171291 0x10c43958c1b0dce 0x1c1c30b89490732)) (q (w 0x25ba557c653155e 0x2abc4a48399171e 0x139425246538ca6 0x2d52557c6bd0d6a) (w 0x1954291860b0dc6 0x2b263838d050cd2 0x2b242a7865306ad 0x194e7d0876086af))))))) (q (q (q (q (q (q (w 0x2a6a564c0ed02c1 0x19a426f8b8f8a46 0x306e0768c4c89bf 0x2ddc75a873d1479) (w 0x28f439e8b769a0b 0x30545fe868b0a46 0xe945dc4c158cd2 0x392c4444d0b8e22)) (q (w 0x2d52444cd0b12b2 0x1f744a44d0b8e76 0x8523eecd0b1112 0x1fec33886a7004a) (w 0x1b9c5c6875f1822 0x14942328c8506ba 0x3b440178cd110b6 0x153c5fd8891007a))) (q (q (w 0x137a012c707074a 0x19545bd803d8dba 0x964ac83a5004a 0x197c294846f1139) (w 0x1d843b184df8dca 0x28346058d5a8d4f 0x1d82444c32b15be 0x28e40718c2309be)) (q (w 0x25b426fc5890e0e 0x249a608c8ad16f7 0x216c7c684651d26 0xb8c338873f0406) (w 0x1da43838c230ec2 0x137a642c54d0b12 0x37644a74cd18c8e 0xfec7498cd111d2)))) (q (q (q (w 0x19c439f885b08ca 0x16243838c230ec2 0x321664289710a9a 0x3182276c4ed0d71) (w 0x16243c74cd18b72 0x370e3ae89748f1f 0x3ad61fd859b1a19 0x33041c688810485)) (q (w 0x4244d74cc1866e 0x3b462e88c54935f 0x59c48682031e61 0x27442528927024a) (w 0x285439e8e750896 0x23644f08f3082cf 0x39d475e84a505da 0x19bc50a873d1f56))) (q (q (w 0x2b624e8c5891846 0x181c29449e18392 0x2854372870706d6 0x724031815686d7) (w 0x55e092815b02ba 0x1b943838ba31031 0xbb40ab4819942a 0x244256cc5890e8e)) (q (w 0x23e477b84c70fa6 0x274440c80e315b2 0x59c5fd86f30c8e 0x362c6608c230cde) (w 0x1c220b3c5890e0e 0x1cec3c744c79ef2 0x362c26347d392ea 0xbb44a644c78b12))))) (q (q (q (q (w 0x10e463d49d19232 0x3764616815a95b3 0x3a1c6824ba3824a 0x3bac66b82ac985b) (w 0x19a4371873f1e5a 0x1cf43b04cd78cae 0x1ae273ac5890e0e 0x39d4252866f0a06)) (q (w 0x3741224ebd8646 0x14545ba86ef0d36 0x3762c487070e7a 0x374252866f1845) (w 0x1a3417585f50e4a 0xaac191852b1d7a 0x1da438385891f36 0x2c8c0238f1281bb))) (q (q (w 0x2d2c749825f1466 0xa9c19183951b26 0x16247cd80dd008f 0x376295854d0e0e) (w 0x91617880b11229 0x1f7a175c54d11c5 0x1a6e4ba85890e0e 0x1b342f78da906e9)) (q (w 0x38f4294846f0bfe 0x57c07180eb01ca 0x3ae379812502b6 0x66a392c80b1155) (w 0x34123efc529185e 0x93c6fc4b2399ae 0x9bc245863c9697 0x27845a2426f8d32)))) (q (q (q (w 0x122e4a283a1186e 0x2e2c4918eed1215 0x242a34cc9571b26 0x2e8c69380ed041a) (w 0x1b7e36f852893c3 0x2b2220fc41f0341 0x31d449c4ac983be 0xe5463b4b459256)) (q (w 0x362c3844b758646 0x30be1278d6c9747 0x31163838c4512dd 0x24ac6228df512d9) (w 0x39ec3574c458e0e 0x1c9c622896b0d5f 0x3dd263ac959188b 0x34b263bcc7b1da2))) (q (q (w 0x197c4fd4cd787f6 0x24ac1108c351a4f 0x2412696c70712da 0x385c1f087610b2a) (w 0x1d826b6c7071262 0x243470b83e10106 0x3a1c4f140838e0e 0x35b463080830ba2)) (q (w 0x3182041c73b0e0e 0x20c4c6891b1df6 0x22f439d832b1376 0x1b3469386008107) (w 0x35944988d6d0442 0x24c637a873b0e0e 0x24b448681db1fd9 0x16545938f60921b)))))) (q (q (q (q (q (w 0x1c1c4fd87610ce2 0x39cc3df4b278e76 0xcb4197801d078e 0x385c453834d0d9e) (w 0x2432693c6470442 0x115469389271cda 0x34a434483fb164e 0x34b40418c451262)) (q (w 0x79c481408398ea 0x260c4c68fed0f42 0x20e63a8d2d0106 0x24363c28c551ec9) (w 0x18ec49c8efb0cf6 0x22f439d89151256 0x160421f49279c96 0x24fc77d816f18aa))) (q (q (w 0x18b421fc8bd0e76 0x1c1c7258927122a 0x28642f1462d92da 0x1cec38385a703b6) (w 0x3bec4864927922a 0x10f40bc490d8e76 0x1fec2528949067a 0x1cec48686910d1e)) (q (w 0x22f4493893902f3 0x31d4041896b0c5a 0x1904617892a8107 0x3a2474b462d8dea) (w 0x2224750898b11a2 0xcac60585a515be 0x8845fc8e1712ea 0x1e2c0a8892b0c8e)))) (q (q (q (w 0xcac1a1874712de 0x1fec69f89848ff7 0x3e9a3fdc3430c5a 0x3a5c2384889841e) (w 0x15ac0ac884f1472 0x2f6c2f189f11056 0x24545d088fd039e 0x197c32085ef0e8e)) (q (w 0x35a41108c350966 0x14ac6cc892b12ea 0x23c4790890a909f 0x259c4ab8ef11742) (w 0x27c46928c72921b 0x7840768bdb0bca 0x3bc45d088e311fa 0x24342d2894912b2))) (q (q (w 0x12cc32f86410bde 0x24ac6b48221186a 0x31c4468484f909e 0x178c2b5837e924f) (w 0x1e2c1cb8fa70392 0x25d44b7894912b2 0x14ac6cc83430e0e 0x3bc43c5437f909e)) (q (w 0xd0c4b7894912b2 0x1fec4b5837f109e 0x1a9a1bfc96d0106 0x38c1f0890b0b2a) (w 0x24cc65c8bf91c2e 0xa7a353c32b0e0e 0x1ddc53584d705b2 0x101c53d83891356))))) (q (q (q (q (w 0x18b477e86a70b4a 0x27c462d462d8656 0x76c5ee8a5b1476 0x88461a8915081a) (w 0x1a9e2f786411256 0x1b3c3fdcefd1b81 0xf846938b1c909f 0x39c52b493183ce)) (q (w 0x165451c8c7d003a 0x30d4259893111fa 0x24ac1108d6904a2 0x25d42d286a7034a) (w 0x249a353c7470c82 0x4ac6d38c410fa2 0x76c0938a5b1472 0x24742ca8d1f1a36))) (q (q (w 0x16941c48747120a 0x49e32386f51262 0x1c1c488896511e5 0x2c0c3968fd88257) (w 0x1e2c0a88d770256 0x16941a18707024e 0x16546a641279262 0x252447e878b0276)) (q (w 0x24ac498812712de 0x1c1c31686a712ea 0x25ac1bf83430106 0x329c448412792da) (w 0x4ae08483a31032 0x8e15383130045 0x24e44ac812b0aa1 0x1c9c295892b0c8e)))) (q (q (q (w 0x49c37989750b4a 0x3712095c96b0106 0x15cc2f3437f9282 0x100c17a84588c5b) (w 0x396c22d437f86fe 0x2f6c43283c708b2 0x369c353c5e51a9e 0x16941c488fd03ce)) (q (w 0x24ac49c897517f6 0x25ac09581270106 0x49e4a0845a8107 0x1f0a041c08312d9) (w 0x3f3424e8c7300be 0x2f6c07681611f96 0x4ae2d285e51b4e 0x1aba0b4ce7b02d1))) (q (q (w 0xd0c4ac86af8e4e 0x10640968a409033 0x242c64388f89123 0x1654743890b0ba2) (w 0x31ec7688f64924f 0x76c66d49318e76 0x259613d8d5c9267 0xb6426b8b630905)) (q (w 0x2b341b88a6b0c46 0x101c09789ab0eee 0x30d24c6c5a51a32 0x116c7e787d10692) (w 0x1f4674b8a568693 0x325441780611c4d 0x301c7e58e2c9433 0x2d8e1e38126964f))))))))) (q (q (q (q (q (q (q (q (w 0x4128812319ed 0xe245b18b27000a 0x1dbc4b28b92964f 0x1bcc22d84570802) (w 0x9f45b749658bde 0x56c0b08c350a66 0x25043b18c070cbe 0x16bc2d9825112ca)) (q (w 0x10944854251964e 0x36647b686bd0c92 0x19a42958d0b12ce 0x243a212cdc30b2a) (w 0x109449b89451cf6 0x178c2f385a709ea 0x5a2212cdc30ad6 0x14ce4ac81698e4e))) (q (q (w 0x3dbc2348f9f1331 0x248c28086b9121a 0x7940e788d5101a 0x14cc4b3890b094a) (w 0x16442c085950cd2 0x109621281c91b86 0x109449b86af1289 0x109440c8974884b)) (q (w 0x262c2088f8a884b 0x3a72406c32b1816 0x20341a78c0b0316 0x1ae20c5c32b1316) (w 0x1cb43b8867b1eda 0x20362d2866916aa 0x1cb415680b70ee1 0x2ac0118b550fb6)))) (q (q (q (w 0x73c4628913016f 0x203447d84a503ca 0x16042ca85a50cd2 0x178427a81c90b22) (w 0x1694361856b0bc6 0x1096041892b084a 0x19a438389fb12e9 0x23cc05b81a88fb7)) (q (w 0x7240f381ef1d0e 0x16942f085e309ea 0x19a43a389330fb6 0x1b0c2c885950ad6) (w 0x20e4b58083084a 0x280205bc3130559 0x54c00e8e73034e 0x1b3c566832f137e))) (q (q (w 0x229c1108e17069a 0x262c468418b8316 0x13147958922834f 0x2fec48581e1039e) (w 0x10964b38747128a 0x1f6e107839708d5 0x2c2a406c24f1b91 0x17946d38e431a9e)) (q (w 0x116c17d830108ae 0xe4452648c58b4a 0x1ef24b2c109121b 0x21e43df8a019ea6) (w 0x28ec20581ed1db6 0x21e628685370232 0x2562585c59502dd 0x2c9e2ec80830f4a))))) (q (q (q (q (w 0x33245b1cdad0af5 0x385c6f888a6988b 0x1a40b548a78442 0x31d60308e3498ab) (w 0x2d0263ec98b1cbd 0x262c3e18c7d137e 0x57c02e8ccc98fb 0x2eda64ace3502b6)) (q (w 0x18455a4bb780c2 0x32e623e89d4994f 0x369c353c3890d4d 0x1f9c0414cdb83ce) (w 0x2c9c66d8cf78bb2 0x2b8c2944d0b9256 0x224062802900d2 0xc4c46180a9011a))) (q (q (w 0x23542ca81031dde 0xa6383890b1246 0x29dc14580390fa1 0x31ca333c2210cce) (w 0x2d8c2f185e103de 0x342c3e8cb270e8e 0x346628084a495c7 0x7bc46a80290a0e)) (q (w 0x346e5ee85e50392 0x22c4142881104b9 0x2b84342821d1c4e 0x88c417425d93fa) (w 0x188c368828501aa 0x113c0c5825d0bde 0x14dc29a804308a2 0x345a0c5c40b13fa)))) (q (q (q (w 0x231476d844d1d0a 0x17942f1840b0c8e 0x23f4759849884bb 0x15ac12e8a071272) (w 0x2c0c4fe818b0bc6 0xe2439a8a3b1b3a 0x14d429b80430fce 0x20c3838ae30a1a)) (q (w 0x191c3798b270bb2 0x2b82227cd0b1256 0x114610e86c50bde 0x12d466484b10bfe) (w 0x17fc2288604905f 0x20bc2f084ad0952 0x1bcc593844f0fce 0x1764041892b0c8e))) (q (q (w 0x14540bb87de889f 0x346c49181c90942 0x16543838bdd0bca 0x24e2228c90b0206) (w 0x199c50388fd0932 0x220c45083c7131a 0x17842b5857b1116 0x24ac32387070e8e)) (q (w 0xe2424d849702a2 0x25d47f481db0392 0x342c2ec80830f1a 0x29aa24ccb27089e) (w 0x126426684d113ee 0x20c3c6844f12ea 0x169467b444f8bb2 0x325424e444f889e)))))) (q (q (q (q (q (w 0x229465985988933 0x14d429d8e3510b2 0x15bc5db8499099a 0x369c2f185e511e2) (w 0x15ee0f3864719b6 0x38d42f38aa309f5 0x20ac24e849910e2 0x8e05480228933)) (q (w 0x1d1c3c68b010af5 0x113c49585d90106 0x16663e8857b964e 0x1dc43ba83890315) (w 0x17840f6855711e2 0x143432386f30bca 0x1f4622788e28ccf 0x36e46c780171d51))) (q (q (w 0xf7c3c589991ac6 0x1f7e3a38343114e 0x7d446a83011ce1 0x313c10c8b8d0346) (w 0x1f7c4a2810f0896 0x1f7e383890b1246 0x1b442f78fd30d05 0x36747fb825d1432)) (q (w 0x4643ef83891476 0x155c3e885b1024a 0x1bcc39385e30ad6 0x14dc021857b0c8e) (w 0x1664333850d0a6a 0x113c2ec80830f1a 0x367212ec92b164e 0xe2439a8a3b0316)))) (q (q (q (w 0x143412e81ed11e2 0x191c3798b270b32 0x20c3c6844f1256 0x4643ef418b8bb2) (w 0x23c43b3853b0246 0x17946a7856b099a 0x191c59387270bc6 0x1e342bd844f1256)) (q (w 0x9760c585d90106 0x6b62ca87070359 0x1e2c475867d1971 0x7b447888d7035a) (w 0x1c9c0c5825d0392 0x24ac3238b270896 0x20c3c6857b089e 0x12a444e418b8bb2))) (q (q (w 0x6b42f088dd095a 0x7b447888d7105e 0x62c24b8da70392 0x1bcc593844b0e4e) (w 0x15ec227892b0c8e 0x62e2ec80830f1a 0xd6c0b08c6718e1 0x191c379849900c2)) (q (w 0x8840d88944835b 0x18120d8c7070432 0x31142f384ad0952 0x242c0f681ad0362) (w 0x16942d1859d11e2 0x1c9c3a3878d0316 0x2c9c22585d90106 0x113c49586470de6))))) (q (q (q (q (w 0x1694353418b8af6 0xf8446241ad83ce 0x62c4b641b183ce 0x9762d28fe88317) (w 0x113e1f282fb08b5 0xafc73b867b0d6d 0x126633486490be6 0x12a63b882dd0d09)) (q (w 0x178a2bdc6c71356 0x1f9a2ccc59d0ade 0x1f9a0d6cda7035a 0x24ac0d686058b4a) (w 0x6b659385d90106 0x199e2ec878d0105 0x187414283450da1 0x23144b7844d0c46))) (q (q (w 0x14d449c84990dea 0x155c51d8d9d148a 0x26346d789490a1a 0x24ac4ba88fd04ba) (w 0x17946d3856b09ea 0x62c38387470bc6 0x2c045938667035a 0x15920d6cff30cce)) (q (w 0x3e642b244998626 0xc4c09d8b050876 0x40c4e28949054e 0x2454463898d0b2a) (w 0x724295897511fa 0x6b40f781e703b6 0x1764041878d164e 0x199c0f688e28ccf)))) (q (q (q (w 0x25220d6cb27035a 0x26341aa8939121a 0x1c1c47e89750362 0x1764041878d164e) (w 0x1cb457041b19256 0x29146818c7f055e 0x1c1c12e898d1292 0x185c334863f164e)) (q (w 0x6b44ba8d650be6 0x6c42ec80830f1a 0x161425246678316 0xc4c34686b70a02) (w 0x7bc48a88c7138a 0x182c239866703b6 0x16540818d650be6 0x62c38386690362))) (q (q (w 0x3fcc0d6863f164e 0x62e2ec80830c0a 0x15ac35d868d1f35 0x1e942f285e309ea) (w 0x5a63d28168835b 0x1abc4ba41b192ea 0x2b6c48a45858f4a 0x1812333c7a50c0b)) (q (w 0x62c3d281b11122 0x61c0c28ac28c0b 0x3c427f41878bc2 0x1fdc112834d069e) (w 0x21a443287f510a6 0x305c4b68c6917b6 0x15ac7cd86670596 0x1d1c7f485e31b4e))))))) (q (q (q (q (q (q (w 0xeac3d28b9f0896 0x13fc0e4846c89ff 0x58c1d587070362 0x62c19187a50bb2) (w 0x62c2ec81631272 0x199e20d877689ff 0x28c2341c9e31215 0x1f9c2f1856b0e0e)) (q (w 0x114427a80288d0b 0x7244b381e703de 0x11467eb8fdc8053 0x256472581e70052) (w 0xa63f3868509fe 0xa427f898d12b1 0x244438e8eba8053 0x16547cd468d9246))) (q (q (w 0x244434688f30886 0x3f72221c78d0e0e 0x110c491468d924e 0x1abe2b587d88d4f) (w 0x25d4346c78d0d19 0x1a140ed81e70d4e 0xa44ac85d90a56 0x28ec5b1468589fe)) (q (w 0x3fa44ac81cd081a 0x20c2353cda70bc6 0xf8458e8457059e 0x2b5c3de47d197b6) (w 0x1f0440988771db6 0x2b823dec7f10fe6 0x35467386d10c3a 0x10c3de81310196)))) (q (q (q (w 0x367429b85350816 0x2d8c28687351476 0x1a9c4ac83890fa2 0x17947f481510dea) (w 0x20c206acda70bc6 0x103452d8a3b1882 0x20c40934131982e 0x24e40848a050596)) (q (w 0x369c7f48bdb10ca 0xe2413c89250bca 0xa43a380d512b2 0x426342818b09fe) (w 0xfec47c81131465 0x28ec3048a050a6e 0x281c5b189390a1a 0x369c06a89250212))) (q (q (w 0x9e43a38fe90bc6 0x1a1401484ff0316 0x23f40818c8a81ab 0x25241cd813b118e) (w 0x76c0f381ef122a 0xa406a89590213 0x3e3a014c4ff0316 0x231c47e839b00ea)) (q (w 0x4ec64540d59292 0x252446389150736 0x13fe3d28cb6824f 0x1a161f080f11585) (w 0x195c33484ff12b1 0x17943dec4f50d4f 0x25d23e8c18b0052 0x1f443efc75d131a))))) (q (q (q (q (w 0x1f4601485e30ad6 0x181427a8187126d 0xa40c580f70d4e 0x1a9a0c3c7d103ce) (w 0x15ac353c18b0fbe 0x1f462f285e309ea 0x1d740d483251c05 0x7bc4c689750fce)) (q (w 0x62c3a3860512b2 0x61e01481870fa2 0x2b44766808f001d 0x40c78881a3033a) (w 0x6a61d5891511fa 0x3c1f08e41143d 0x181608380f906aa 0x178c2b581cd1b85))) (q (q (w 0x21947218974839b 0x49c27b82ff0eba 0x2c741f08457039a 0x15bc3028cf11272) (w 0x61c4a487bd1b4e 0xa42f285e30ad6 0x3fa409841cd8316 0x369c2f2875d12ea)) (q (w 0x3e72098c5e30ad6 0x4c448a813b1e2a 0x73447e86570263 0x15ac4a4839b0f7a) (w 0xa40c585e50bc6 0x3e40074029830e 0x2454093884d020e 0x73c0f2894912b2)))) (q (q (q (w 0x231c04488b681f3 0x40c06a81a31292 0x3f5c0d481d911fa 0x4240e4895901f2) (w 0xa60c581870052 0x1394682856b0bcd 0xc8c27f86b509ea 0x35633486570f4a)) (q (w 0x3e649c816312b1 0x24e41aa8cf11291 0x4a60948e4e824f 0x1d1c5df89fb12cd) (w 0x61e33485a50e0e 0x6a639d878d16a9 0x3aaa0e6c3fd1025 0x169c2cd878d02d2))) (q (q (w 0x79c6728904839f 0xe9c30442ff92c2 0x1e3463082fe8c0b 0x1b8c31e42ff8e76) (w 0xa42d389148c7b 0x16940d889588ebb 0x3dc23e8c0290f7b 0x1e3445e845707f6)) (q (w 0x1e343ec85811fb2 0x1d743e8873b0e0e 0x1e340f384508ebb 0x3b4a228c7d10eba) (w 0x245449c8355074e 0xa42d3859b0316 0x181447e445188a2 0x169422889748c0b)))))) (q (q (q (q (q (w 0x1e3464340298052 0x1d1c5df853288a3 0x39c3e145338ed2 0x15bc666475d81de) (w 0x178c6d3853b099a 0x13e4316456f8bca 0x1f24033856f1ba6 0x4c0728a990f6a)) (q (w 0xac45998a608adf 0x23ac074840307fa 0x37f45618457069e 0x79c58e868507c2) (w 0x1f62316c32b0dea 0x1f2646b86858b2a 0x14cc1a1878b0c5a 0x14346a447d18052))) (q (q (w 0x1f9e2f285e30a6e 0x1a1c58c852d1cf9 0x1f9c2d1859d0e72 0x1ec43df88a9110a) (w 0xff471e8da90f6a 0xdd407780e70806 0x4946268dd902be 0x62c13c87470fa2)) (q (w 0x18b419586f50ed2 0xa429983430f16 0x1ce40f687c88e73 0x14cc1a1878b0c5a) (w 0x24c474c462d8052 0x23743c688bd02de 0xa42998e4b11b2 0x1d1c2b747398c5a)))) (q (q (q (w 0x1f260af818b04f2 0x1f464878b0b11e5 0x5ba3f3cce511ed 0x1e3463d87e71d0e) (w 0x2f4c1fd87d10e76 0x4c72587c917da 0x494626815f1c7a 0x5be299862d0e72)) (q (w 0x79c46e8b0b11ad 0x14cc316816f03da 0x3784474416f8052 0x2f6c24e8c7d01aa) (w 0x16946d38fe90316 0xcac014816f11e2 0x14d430e86d081ab 0x2d8c28685571b3a))) (q (q (w 0xcac3c588eb01aa 0x3fa43a383430dea 0x23c42d28da70bc6 0x3c9a06ac02902de) (w 0x35446e862d8f4a 0x62c383889111b2 0x5bc47885a511c2 0x14344b140d58052)) (q (w 0x14dc2f285e31b4e 0x2efc23447398a76 0x5d46ec8a0b07f6 0x2540fb819d128a) (w 0x259c2b7890b0b2a 0x4c39c85a51b32 0x56c0af80e31c7a 0x14ac3a380d5024a))))) (q (q (q (q (w 0x3560b7818b04f2 0x3c5a39cc02911c5 0x1d1c3e4c967177e 0x3bc53a47d18316) (w 0x11426b86231b46 0x348c3e489228fcf 0x62c13c87470fce 0x1f26092853b1316)) (q (w 0x10963a38bbf0849 0x188c2bd872504b5 0x1f242128d2309ae 0x14dc0ea818b04f2) (w 0x1096092853b008a 0x242c4a2810f0129 0x203a04ac92312ce 0xb54212457b90c2))) (q (q (w 0x4940b78d0d19e6 0xc3a212c73901aa 0x16546ec83fb0f4a 0x259c48588d5012a) (w 0x7540f584250b4a 0x3540e4873903c2 0x3560b7818b0e0e 0x14d4311818d11d5)) (q (w 0x101c70089ab0eee 0x5bc0c588f10b4a 0x25d20c6c02901aa 0x3540c6830f8b1e) (w 0x7245e240d582de 0x1b2c296862482df 0x143c0778dbc831b 0x11fc29b815b02be)))) (q (q (q (w 0x1e445ba44258a76 0x14340778ccc8a5b 0x369c2f1853702b6 0x1d9c23e8dae8e4b) (w 0x28023c8ceed0b62 0x210c42387b510ee 0x464368832d083a 0x14d416e861d0246)) (q (w 0x155c51d8d9d0a6e 0x3fa40958daf0a1a 0x1e4437a89150fa2 0x1d1c2f285e31b4e) (w 0x24e406a87390a66 0xa43c5896e8f23 0x3544a447918f22 0x13dc01d87248fcf))) (q (q (w 0x1794212815f0a76 0x31cc02f8a5e884b 0x11f4076859902c2 0x27344f88dae8b33) (w 0x178a392c6cb0a1a 0x143c5f647f18d5e 0x14ec009803b0ade 0x15be0af815b0a6e)) (q (w 0x25b432b86690d6d 0x116c36882f30692 0x21e4205867b0c3a 0x25d41c48a3b1b3a) (w 0x14c409186f509ea 0x4642cc8daf0aae 0x17946d38279084a 0x10962f1874708fa)))))))) (q (q (q (q (q (q (w 0x117e55a822708bd 0x14d439c84250315 0x17946d387470e4a 0x1fc449c87390bc6) (w 0x298c6ce44258f22 0x4ac4578daf1476 0x1fc44cc825d1fa6 0x178c6d38425127e)) (q (w 0x1ce43a387910bca 0x73a014c0290f16 0x1f446cc41cf81aa 0x14ac3a38943039e) (w 0xa42d2859b01aa 0x2d400a8cb0839f 0x339c167832f0246 0xd346b5815b02c2))) (q (q (w 0x2c741f080ed152e 0x169406a868c816b 0x179c05a84430052 0x9e42ec852b0d5e) (w 0x169c2d280d50316 0x2d639c81cf0052 0x2d605a8b010051 0x24d44a28451121d)) (q (w 0x16942cd80d5016a 0x310a014c0290b4e 0xa6a05acd610f4a 0x16435286ab1732) (w 0x2da40b087610eca 0x2ac407180ff045e 0x1c1c1c78b9519de 0x15bc2b581130fce)))) (q (q (q (w 0x62c13c87470bc6 0x73e01483430e72 0xa43c688bd02f1 0x73c06a85a71222) (w 0x8bc5548a1c82f3 0xcdc6778ab101c6 0xa43838179071e 0x3c2a0bcc7390316)) (q (w 0x3fc117800f0876 0xe3c5ca8cef1562 0x16940bc8d9912ae 0x62c383852b039e) (w 0x5ba014c02901aa 0x7b40c58959072a 0xa63f387390052 0x252406ac8911229))) (q (q (w 0x238c3d2818b15b6 0x5be3de89590362 0x5e609287c919e5 0x2d8c35d867b1b39) (w 0x178c6d3812b09ea 0x24e42d28fe90bca 0x1d1c19187a512ea 0x5bc014863f0316)) (q (w 0x10644b3412b82d2 0x61c2998dd902f2 0x25844a3864112be 0x544042812b126e) (w 0x3efa095c02902de 0x1aea0b4c0290352 0x166c22c82f31aa6 0x1a246948c6107f6))))) (q (q (q (q (w 0xa431f878d02d2 0x36aa0bcc73b0256 0x61e30b8fb9131a 0x13d42b586a71291) (w 0x61c58085e50bc6 0x61e0bc80290256 0x73e4a8898d1331 0x18fc1958add12e9)) (q (w 0x5e40e789490052 0xc5a212c12b030e 0x251449f8317880e 0xa431f8425126a) (w 0x4ae0c381790256 0x238a0bcc78d1031 0x185c0c58fbf01ee 0x169406a40f78052))) (q (q (w 0x25644ba862d01ab 0x5e44a4818b0e0e 0x10967df8028830f 0x61a0b4c61702d1) (w 0x4ac0b480f7061e 0x3e447140f79292 0xc8c2d281ac81f3 0x62c2ec80f882d3)) (q (w 0x247207cc12b0686 0x266431685a51122 0x18fc565418792c2 0x16144b341ad8052) (w 0x62c3838187035a 0x5a44a841878686 0x3e40c3894712ae 0x18fc0c5870702f2)))) (q (q (q (w 0x3e607b812b0052 0x5a63c6843f1d89 0x1a5c0c3ce4b1229 0x25d20b4c34302d2) (w 0x73c014863f062e 0x3e407b812b02d2 0x186c29d40f79292 0x2b6c06a40f999e6)) (q (w 0x256447187a50362 0x1e945d040d58316 0x3540f0895911fa 0x252407b84250cd2) (w 0x246c316895e81ab 0x251c31689108257 0xd0c0bc80951596 0x54404281e103aa))) (q (q (w 0x62c38380d502de 0x21607b80290c7e 0x79c47e85950fbd 0x21401480f71f7e) (w 0x7b408488de812b 0x3dc042818b012a 0x1e840dc8682812b 0x2b744ba878d05fe)) (q (w 0x1c1c49c89150656 0x79c22580290c7e 0x2144a4861703b6 0x237a06ac09501ee) (w 0x294c34b88f1058e 0x79c04a80d50c0a 0x3dc0c5808503da 0x34142c8850a810b)))))) (q (q (q (q (q (w 0x13fc44486b509ca 0x256433483230f4a 0x18fc0c585d9084a 0x154204ac0850052) (w 0x3ef46ce40d58e4e 0x25406a40f78a1a 0x256204ac5d90a56 0x4f40078dcd0646)) (q (w 0x3444133863f1a62 0x1e7c4b3413d8736 0x14ac09e878b016a 0x25478080290c7e) (w 0x36ca04ac18b010a 0x116c620838901ee 0x9744b7812707c2 0x3de4ba85a503ce))) (q (q (w 0x23f408485950261 0xe6c1b4863f01ee 0x10940d489750b4a 0xa40c58085012a) (w 0x1764393852b0aa2 0x18fc3cf8974812b 0x21404a8f010052 0x3d640b040298316)) (q (w 0x23a426f88dc810b 0x256753854d11b6 0x2384474816713cd 0x16243a380950a9a) (w 0x2560148ea70106 0x57c0768d6711e9 0x5440e4821302b6 0x10b46ec895681ef)))) (q (q (q (w 0x321407b846b07f6 0xa9c5bc893910ba 0x1c1c7cd83110f4e 0xa475380830b12) (w 0x2540a88727076a 0x137c49b409597ee 0x20c04a892912be 0x2565fb80291d4e)) (q (w 0x17a435d86931a11 0x129207bc3111ab2 0xbbc35d810989fa 0x1cf46ac80f708d2) (w 0x25642c48a150622 0x20c2c480951746 0x24ea04ac0291d4e 0x24b44a68983185e))) (q (q (w 0x2dec4954127930a 0x2e7c09389390f46 0x25aa093cbf70052 0xedc01741318052) (w 0x112c393854d027b 0x49c09887a30b12 0x38147fe4095812a 0x13140b388e8824f)) (q (w 0x1e8c014874711c2 0x59c73f41698686 0xa43a3894f128e 0x2520b7c7a30b12) (w 0x3a9a04ac7270cba 0x24b47d8894d024e 0x20e01489850106 0x49e33487a31845))))) (q (q (q (q (w 0x239a041c083012a 0x3f2c3df409593d6 0x116c20083c7180e 0x24e20bcc1df08ae) (w 0x4c449587a31822 0x2562093c131024e 0x362c383818b9982 0x20c09385890f46)) (q (w 0x4c42c48cdd0262 0x6b617581308107 0x2e8c0ef82cb04a1 0x1f4c4b7896d11fa) (w 0x20c2c4892b035a 0x4c409387a317f6 0x4c42c48cdd1aca 0x49e10085ea8107))) (q (q (w 0x29ca0d8cc071281 0x51c1c541b98a2a 0x162438389da839f 0x1c1c6ec83fb13c2) (w 0x2dd44a442518b12 0x94619182510d32 0x37412386930489 0xbb41ba83fb1f36)) (q (w 0x1c1c19581251bb2 0xd0c19185890e4e 0x3e6c023894881bb 0x16240a887070a56) (w 0x37612880dd0686 0x3aa04ec09d1271 0x308c37281c90cbe 0x311c65f8c3711e6)))) (q (q (q (w 0x3e6c49c82cb1d86 0xbb42c482790e0e 0x3ac04e848a81d7 0x20c06e8589024a) (w 0x11c49a409d9f7e 0x11c05a8948808f 0x3e6c0a8852b013a 0x1c1c04181ad01ba)) (q (w 0xa475381310b12 0x253c1768992808f 0x24f405a89e50256 0x20c38380dd008e) (w 0x16240148ea7035a 0x1ed2023c9590262 0x9643688809065e 0x27aa04ec6270eda))) (q (q (w 0x1e8c73a40dd8052 0x4ae0a88ff081d7 0x4942038e8317c5 0x11fc36487fa848b) (w 0x10045b589d50ee2 0x156442742518816 0x966311853b0a6a 0x3a2a163c0e71f95)) (w 0x11fc04e8dc101de 0x1dbc5b589d5031a 0x27620584010bde 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,220453289377796),(16,8412530502476195242009),(17,62871669679760696973426833),(18,77380587629357028879958080),(20,139096341880919),(23,77380587534779237883355304),(25,59243416400319521383055493),(30,9335174033409505534136),(35,9335088454563774783552),(50,885524789128048197636),(61,92369178460297),(62,1071984270166769830),(65,1139537160837210199),(66,2213847997219260760069),(74,15033171992),(75,9408852893623049724052),(77,247720521641435143),(78,11601962831110137187698693896790655456139897274393),(87,67103020796430335752716423),(89,113260906021007),(90,1139516820879220905),(91,102266461061265),(95,62870046294216368882516103),(103,140204713083100),(105,247725469846462489),(106,123159664853113),(107,468396903785209861),(108,4612208486566060204064),(110,139098489561175),(112,968373436358566035),(117,16980386011),(123,633901773933515809867408203937),(124,3874280177923510427670),(128,828761848245624985),(132,123709689569484),(147,77379554490089513994674321),(148,1787976884513071108),(149,123153423196185),(152,139103254290519),(158,42540427928834208180237918424834310296),(170,69826370846779),(171,4462607995138442039297357729964052),(172,4575283473772683313201),(177,1008912431551160473),(179,2854839789054805651772086133777981099259723863),(180,42041460313215324831988866365482598424),(183,42041460313215627543131173533262544950),(188,2576081440877856162699231914672132),(192,76473081297118850762317849),(195,711622073277489207),(196,7637744768021773295756),(197,626471412765938467339324686400),(199,1040449725315408017),(211,232759023551496071958751133700),(212,17114833125),(214,139096341798936),(215,3468267126628559265811),(216,19647295278696244109811718),(219,8228238736214193242252),(220,1148538865956675741),(223,9408947485158948462749),(230,14499433610549794291756),(231,74355948493304303359090823),(232,139625333820366856),(276,5922750837791199965689772211765252),(290,4685936913316963606553),(294,51683154124822),(296,1416247061630193065896825367377596038880075816),(300,11053843963886590350135077246864081438904603181095),(302,572010484829118496),(311,9076838540037728886919),(319,4021840617514677665836),(320,67103020796430335752716433),(326,9187550532977523703905),(335,4095636594410358423596),(338,220455974060076),(351,604186074354943536044875063464),(352,122105234316143551899140102),(355,391842306787057683),(360,563007134804353069),(363,30239925592079),(365,1153027619828342944),(369,77380587606836832525287584),(370,77380661420849018577494191),(373,1843224),(374,69824827285535),(379,1783457341564592145),(380,1967616585244835444633674426081297),(382,563013729055580196),(387,1148555359436914878),(397,9445602262734303633553),(410,5192920855881567952567665219829790),(416,140754603188430),(420,11327987024612126935276132092973844360765928374278),(422,32988905898004),(426,10268876852),(427,5192925808548530040171241310707765),(429,3837377657284981891077),(430,101167217803412),(435,77380587377133459514589332),(437,633901773269378955827670745236),(438,292760367212527647),(445,71939646596761015520010423),(447,14905261975772418277405),(448,855785096552431766),(452,69825297129531),(477,9334845229950213267601),(480,572025876515348512),(482,562985691508899871),(483,1819489987478298665),(486,9076897086833086128283),(505,571992890025566240),(507,1044962122311065775),(508,14610114074992051601452),(521,140204712566957),(527,4462669912998029629435390536597644),(528,1148539963723669685),(531,38083487868852574695555102),(532,609121814252443034781590454304),(534,140200686117036),(538,990910128676315293),(541,105015642783903),(548,1144019320927789214),(551,292758717542432797),(559,287233524912201888927156740101),(572,69825095983126),(578,108312969494662),(580,74357129229057803783684231),(588,42207532655818064186526380050776989832),(590,224306412503116),(596,110621398517228527652814911),(599,9408947493957323702462),(603,200664764760108),(606,1153052362061488304),(607,68009715161141307633746065),(611,9445881522747591811253),(617,1108007568553853078),(620,38387453479846891496267846),(622,1153027620231119017),(630,9445795937860856701104),(633,752158315127275528),(639,9335115478366401601705),(642,124809335308436),(648,1751949738842415122),(655,2039894),(662,1148557006153900201),(676,16711360598),(684,544992186538844167),(686,314465183056012789434441646124),(687,1148553159809441964),(688,140204713124023),(690,345764107516461582118808967110381446242440),(692,75566055071195379098968221),(701,2679079),(711,4685909891719199383577),(715,314467601055266492132563820548),(728,50033617788953),(731,1148553160883183793),(745,5152286701149998147341654684778638),(746,1008928926440464542),(749,105011884277854),(751,106115154485405),(760,216060880781411),(765,247725470584791078),(771,1049447026616762533),(772,139100570427549),(775,1062977070777794724),(778,21103522817663573781386730943262277636),(787,468430992672546863),(789,4058752127206894788649),(791,30240126844950),(795,140204444524728),(797,495452590638030889),(798,9261373541367915528358),(809,633901773675207330397821386902),(812,9445854497301805334697),(819,572017632124198943),(826,1044962122512277637),(827,73752924623204367514050724),(828,77380550686333686760472748),(834,17114833053),(845,16980385918),(847,1764713253186938012756388855562244),(852,8523265057949247438998),(854,14905541204448148529184),(857,77380661366798127675728055),(864,314467297753792344709077827590),(865,140754468774108),(879,1112523263144657044),(884,391848903789715464),(898,1139540463600836772),(900,9445872497403442348204),(930,74357940935341590908985522),(932,74356870862035935812698271),(933,34088820334614),(941,9335174031760170688681),(942,1842001386330562566),(945,140754468831452),(947,436896997308620825),(956,77682892848727232232439986),(957,9408965504507206557855),(962,1153061708313116862),(963,572025877991768095),(965,1139537711398584407),(967,140754468946145),(970,1148554809747972277),(983,468430992672219143),(984,213856219611140),(985,571987391796207641),(986,216055242866692),(987,1153027620230914193),(988,1121500773102297223),(989,213858904293420),(991,222652312633348),(992,3318039),(993,224851335888900),(994,7748447747163028619411),(997,3252489),(998,3318025),(999,3350793),(1002,3285261),(1003,1837515932202229766),(1004,17114833116),(1005,77378373754333265394868369),(1006,633902378470289130479564890199),(1008,3318031),(1009,3350799),(1012,3252501),(1013,572024229395554366),(1014,3318037),(1015,572024229395554336),(1018,3320765255823988736044),(1022,3350817),(1024,3219749),(1025,3252517),(1027,1148554809681100897),(1029,3252519),(1030,4058752127205888040982),(1032,3350823),(1033,216057927548972),(1034,14646976032994075500562),(1035,217707194990636),(1037,222105241501740),(1038,224854020571180),(1041,633902378211985201893505482950),(1042,3285297),(1043,468430992873758767),(1044,9445881518899099697311),(1046,4612235521360111607837),(1049,220458121805900),(1051,1783495277937418316),(1052,122609975935006),(1054,9408807852679108116639),(1055,140204713124076),(1056,121502545199136),(1061,3350847),(1062,869295344739147911),(1064,563003284902903825),(1066,563003286043754525),(1067,3318085),(1069,12953534641),(1070,819741999438700567),(1071,3252551),(1072,3318087),(1074,222657145061452),(1075,1824007332880343058),(1076,217709342736460),(1077,1801492083522560018),(1078,1837518131762454546),(1079,9261364504478491115668),(1081,139104932520105),(1082,9076798001593969074199),(1085,1153027619827204112),(1086,609136625549358428175966994566),(1087,571992890495336480),(1088,1098979476296319109),(1089,3318109),(1091,1098999269787467924),(1094,69827377872990),(1097,8117490718327281189009),(1098,8523251547150365327510),(1099,9445881521099733713071),(1100,4464598510126361813012),(1101,1747456585514975276),(1107,31435797894589808457883654),(1110,125352446599209),(1113,287220224957064504800886964228),(1114,287220224957064504802296365062),(1115,100615582834820),(1116,391847256133091359),(1118,140754603188429),(1119,391835709717291015),(1120,9445854496202427916457),(1121,7674633752569565028492),(1128,1033125766064871882756),(1129,9445881521099733590175),(1138,16710811672),(1177,436899747228819487),(1184,1819489987679600669),(1202,134152700993689),(1221,51682885427219),(1231,101167217918109),(1232,8523220013702877814871),(1233,1153061709319970975),(1234,9076843046387410395302),(1235,69827377741886),(1236,572025878461472799),(1238,108313439240333),(1239,1098984424098644121),(1240,3837386676579804168214),(1241,572025878662799391),(1242,923346236043640980),(1243,1148554810553204905),(1244,1071984270166614182),(1245,391848905400533023),(1246,67624126308374),(1247,51682885394454),(1248,34088551882774),(1249,391847256133115935),(1250,8117351106189076889745),(1251,572025879938170940),(1252,87421443301508),(1253,4279914870218672021529),(1255,4503234732205480656826965045690510),(1256,8264961087024002760791),(1257,106115691282591),(1258,495453140528439366),(1259,1253496),(1260,983064),(1262,53198639737299335484866695),(1263,31435871794158843363450912),(1268,140200551743647),(1269,1253472),(1270,130307430326404),(1271,9408668240539762811030),(1272,3837386691975785865248),(1273,833201119059836952),(1274,7932955736791659724950),(1276,391843406298685460),(1277,1153061709319930092),(1279,869283249036443676),(1281,57429843203460139597349006),(1284,135802035544212),(1285,106115355779241),(1286,544965795038658580),(1287,140203773083820),(1288,134152768102547),(1289,12147925126),(1291,9408708773486836048025),(1293,463906499438460975),(1296,8560329705973257527462),(1297,522450546083667988),(1298,571983915489803958286568579094),(1299,1148557009106755767),(1300,70126220505415531538866201),(1301,123614657439076978249580550),(1302,105015844151461),(1303,463901001544548359),(1305,7010591510958125162646),(1306,140200551833772),(1307,8560158546095726952584),(1308,633901772789241148365995319316),(1309,69825498669118),(1310,125908712800453),(1311,1148524020133863584),(1312,572008835561537558),(1313,7932928714643804045462),(1315,9445602261634255134873),(1316,9408947493956987871391),(1317,572025878662783005),(1318,1098979476430561428),(1319,571992890495352870),(1320,562979093835186205),(1321,711652310518341665),(1322,4095636601008770613294),(1323,1906761920631698171574775615373316),(1324,2089231806845254059076751080964100),(1326,9408979025201425121375),(1327,31133160660864922755940356),(1328,2140029502323630850052),(1330,6567757048903082606739),(1331,522450545815232548),(1332,4538421519069932724260),(1333,572010484829143110),(1334,1139531116677685405),(1335,34088551882790),(1336,468430992672694351),(1338,299612320325443395514253123604),(1339,3837377660034230853670),(1340,100617327853740),(1341,571992890495377446),(1342,1153027619828457632),(1343,77380034150470326601253037),(1344,562985691710398496),(1345,4612122903329531928601),(1346,1153058410315186360),(1347,140204578291884),(1348,140204444541112),(1349,562985691106377760),(1350,423386198426705945),(1351,4685909891719534927897),(1352,9445804950007846592688),(1353,572010485164728352),(1354,141304224751680),(1355,436884902144081945),(1356,218254266122244),(1357,9187541525778134745284),(1358,5192905994554511962464472683397288),(1359,75868175800576053846638739),(1360,549700692145356836058130727057),(1361,436871705521209361),(1362,74357940935341591244529842),(1363,201764276387884),(1365,4612235521359776161861),(1366,74355948497810652302508182),(1367,9445795942809330090160),(1368,1098979476430561444),(1369,990879889489010821),(1370,238708374114467845),(1371,1040433780048076967),(1372,707145415577936006),(1373,1067421839351775324),(1374,468430989786751023),(1375,127004800630824),(1376,7674638256168252850309),(1377,544968543952085012),(1378,8707655931444088512657),(1379,136901480063140),(1380,292763114783580168),(1381,70126220505421030774726681),(1382,69825297104947),(1383,563003286043729945),(1384,990879889623326867),(1385,9408947493956786569375),(1386,122602056810528),(1387,292766964148076561),(1388,1153061706232504479),(1391,571987392802971689),(1392,38387896237737305700835372),(1394,391851654179504150),(1395,1044961022799282309),(1396,47833453846550),(1397,7121298997547969536157),(1398,4685864843627626668057),(1399,117661570228391),(1400,62870636653085369849487502),(1401,563013731270230067),(1402,4612208486565724725268),(1403,86867257270295),(1404,7674624745369370738828),(1405,17249017920),(1406,100615985537171),(1407,66496749943567612698148892),(1411,9224480056518695641235),(1412,8117553768722198667412),(1414,563003286043746333),(1415,292766963879641105),(1416,67626274054214),(1417,1153058409375260853),(1418,562985690770677785),(1419,571992890830749727),(1420,4058752127208035762198),(1421,9445881489759491326097),(1423,7674633752569565028488),(1424,1121523316177813670),(1425,9445872514449094181033),(1426,118209782145156),(1428,79167588868105),(1429,85770296369245),(1430,9003038031501988372648),(1431,9076694401758298259591),(1432,38387490413869084560539692),(1434,8781695141208258961583),(1435,572025877991710751),(1436,1153027619828269215),(1437,4990042272347147856988088550359193),(1438,609136323133165828765366542398),(1439,68725651431484),(1440,423386197420032007),(1441,3800421122591875735577),(1442,810740299152023653),(1443,563017030878896181),(1444,572025880273715260),(1445,3800421130838347161625),(1446,9224227823600260079773),(1447,9408708773487305965734),(1448,8117409653534122811540),(1449,126451958226985),(1450,140754468946149),(1451,9076843046387410083975),(1452,7010483411371250794591),(1453,9445881518900173889726),(1454,29319956398883712532529156),(1455,1022418282630906004),(1456,8523224525002509566087),(1458,8449437547608159715461),(1459,9076626847213997645974),(1460,76473819184913246393303190),(1461,495453140528439334),(1462,8117310574342186369157),(1463,544992186539229222),(1464,572025877991792671),(1465,1148524020133961878),(1467,1153060609606852828),(1470,9076870068535266418886),(1471,69827377872958),(1472,9445881518899099844780),(1473,138548934615101),(1474,9445881510652762488991),(1475,1153027619828375712),(1476,9261364533069014925476),(1477,9445746381770603176093),(1479,9187541525778134745309),(1480,32946549349750620708782124),(1481,19275915559573569869821912760382242852),(1482,100617462030469),(1483,138001058799764),(1485,138553766912117),(1486,100066161860671),(1488,140754468831389),(1489,1153060607593193646),(1490,140203236270257),(1491,9445777926760882086064),(1492,77078356160953568625934520),(1493,572025878662602781),(1494,31131979875570177766735876),(1495,9445881522749001416894),(1496,1787959290313760772),(1497,869295894964731967),(1498,7010591510958125006983),(1499,184665178854596613),(1500,9408979023550479794357),(1501,436899747496984607),(1502,9408654724793481027741),(1504,257510570782376071020819980296),(1505,9445602264932790018193),(1506,1139516820946346144),(1507,140200686059680),(1508,62870636653085369849487496),(1509,25993897505195122300600324),(1510,9003056068993060610221),(1511,454892702778335252),(1512,47832917008403),(1513,34088551653395),(1514,968380035039142047),(1515,1153058410180960440),(1516,477902285929814555621947809812),(1517,572010485097168925),(1518,436896997979987999),(1519,454896551404675113),(1520,1098984424232886436),(1521,391851654649405465),(1522,126451958227045),(1523,37479061866046405432672284),(1524,37478951172067865758367772),(1525,1148557007630377119),(1526,1918587496001439842308),(1527,1026918033095172228),(1528,108313439338637),(1529,247715573772001288),(1530,1153061707843354814),(1532,4464566959640202780692),(1533,140754468380829),(1534,1121526065091354820),(1535,824246153117843588),(1536,100615985488004),(1537,3837386691973973729321),(1538,9187519006128649724039),(1539,1823973793681547270),(1540,69822679752751),(1541,391843407506776071),(1542,1148524019664027807),(1543,463922444504784918),(1545,2039832),(1546,9445872513349716844641),(1547,69825297080351),(1548,9445854496202428293304),(1549,3578961113414436593686),(1550,14646962519995230396420),(1551,279253416822431769),(1552,32945590042491546430193692),(1554,563003285842878496),(1555,38083524784860919274766366),(1556,171516769580832406488843954350690505269270),(1557,4280131070491999150116),(1558,1153060608197378217),(1560,8412706204990445977757),(1561,391858252256043033),(1562,544994935452770340),(1564,563013731270230075),(1565,436899746758762521),(1566,9408965508355497582782),(1567,69827176046639),(1568,69825296998447),(1569,1153027620231094441),(1572,238708374383042582),(1573,436878302859436054),(1574,436884899660742676),(1575,614092011044910076936628404372),(1576,9335174025162362724533),(1577,109407715909654),(1578,55616491349509745386070151),(1579,9408852909568585629841),(1580,3837377660033761067016),(1581,4575283472122811891761),(1582,68009715161149554038136982),(1583,9298163434072474353694),(1584,1153061709118496990),(1585,9445881514501254799550),(1586,1153061707440578750),(1589,9445746397714998100125),(1590,167679415926828),(1591,2361444477154332344336),(1593,405368501919383568),(1594,15089828488003660734473),(1595,1153061706232332447),(1596,9445881514501254660255),(1597,1153061706232479903),(1599,139105000063133),(1600,1098984424232886420),(1601,1148557009711120606),(1604,279253417023758361),(1606,292768063391268881),(1607,572025878461554743),(1608,571987392802840601),(1609,74357461301979076927676551),(1611,1139538264443338916),(1612,4686035998007800373303),(1613,468430990793400358),(1614,563013731270271035),(1615,562982942461566996),(1616,4279937388216808874004),(1617,30239858483222),(1618,7121271971551890374815),(1619,238713322386694149),(1620,114905475432540),(1621,436900847075713049),(1622,1148524019664019613),(1623,571992890830741529),(1626,292766964819157017),(1629,9445881511203122577584),(1630,4280131071041889673284),(1631,9335178524913699397813),(1633,571992890830938160),(1634,571992890495377430),(1635,837765198739808397),(1636,4280113054993441464356),(1637,4612208471721847963684),(1639,7563957791726800871560),(1640,9445881521098727366875),(1641,9445795942808726134960),(1642,4464382312055480492057),(1643,1153061699789250623),(1644,436884902144081949),(1646,139103590686940),(1647,7932955736241568268438),(1648,1648386740299874343),(1649,1139547611433074872),(1650,140754468946077),(1651,292763115857379348),(1652,8449437548707872800916),(1653,30829748465705265861550086),(1654,9408663734191356371094),(1657,423386197419933718),(1658,9408654726441876037777),(1660,7121267464103569645718),(1661,8523251547150365376678),(1662,9408911461862038323398),(1663,1148545463832068262),(1664,38386715538020300621275180),(1665,604186074354943536044875022504),(1667,727940178971584252433408524294),(1671,563017029805056045),(1673,563000534513369133),(1674,391858251249369095),(1676,119860794851473),(1678,101167217918105),(1679,572004985794191385),(1680,292749920375586836),(1681,572017632124526614),(1682,436871705521192977),(1684,140204712976574),(1685,3320801288470640820242),(1687,9408961009155393257656),(1689,631423777755100336306609701014),(1690,572025879535558743),(1691,7121271971551890366617),(1692,130618134431408136),(1693,122406949154115208255578133),(1694,3468379737510098706453),(1695,1139537711398125655),(1696,140204444541154),(1697,9076653871010986516646),(1698,8744301682022133604372),(1699,1130537661654139028),(1701,436900847075991577),(1704,626473226191728011716364329117),(1706,571985728915503451014106456151),(1707,436884902009765913),(1709,2250741493063529701382),(1710,544996034964398118),(1711,1153027619761332384),(1713,463926291520200745),(1714,126455112474729),(1715,83572547723273),(1719,178128199131145),(1720,405366852517666820),(1721,454892702778163205),(1722,3837386660635610390535),(1724,463901001746030614),(1725,1139547611432681641),(1726,2990417),(1727,3579060193706555678737),(1728,47833453633555),(1729,1153058410180567209),(1730,33539064520742),(1731,572024227247915055),(1732,391843405828882440),(1733,140754468700333),(1734,10846928735012546469897),(1736,423386199231766547),(1738,47832447107091),(1739,423386197419933721),(1740,1144031963700273247),(1741,292766964148019217),(1743,572017631654305817),(1744,572017629976780822),(1745,3763487110841554223108),(1746,38386900045993434027507756),(1747,53332622811168),(1748,30829305680793252013326340),(1752,572010483352567839),(1754,75264192389006769999233048),(1755,71939646596753318401589398),(1757,436884902143983641),(1758,1475820599486753849348),(1759,2353007120167293719528285115924486),(1763,563003286044024861),(1764,4058752127205888016406),(1765,572013781216305199),(1767,3542193746400837730332),(1768,76773430936409219302653972),(1769,1783478785128718412),(1770,1648378493358686257),(1771,9408965508355497320620),(1772,391847256133115929),(1773,572004986935042073),(1774,76774685463631068784238654),(1775,572025878663061566),(1776,454892702778236933),(1777,140203236565158),(1778,463904850171043881),(1779,45944493992313765820006417),(1780,3800452665381587591193),(1781,3837138962656239230993),(1782,4685972946511357853718),(1783,9445881521099197178046),(1785,572025880273846364),(1787,3210048751038498021398),(1788,391851654179504153),(1789,4501528025423814213651),(1791,9445746397715199426717),(1795,4280113054993776877613),(1796,38387232159441056772317225),(1797,2068961777548874065597864459100166),(1798,463904850170945558),(1799,126457663250599),(1800,572025879938302012),(1801,4686022487208918261815),(1802,2576175538225075449395465706487852),(1803,454896551270432809),(1804,126457663250575),(1805,17114986961677228093904426061900455940),(1806,2089231806845364757556692634509333),(1807,17531453733450004876681220),(1808,1783461190794838047),(1809,572024229798355023),(1810,122408203811973330150506500),(1812,69826370871355),(1813,1842033274382549031),(1815,143617668984422448746939432964),(1816,9002880402216092803241),(1817,563013732344258651),(1818,1842020078028251140),(1819,14646899455855209553926),(1820,563013732343963701),(1821,9445602261084029583519),(1822,391843405828792327),(1823,30829748429675369062522886),(1825,1819524072808636460),(1826,3579060193707361017881),(1827,554003234286264358),(1828,33551012273072582468943916),(1829,436896996973273119),(1830,240189082819664412155060797484),(1832,287221736446443472858439368745),(1833,63475357754257671850197139),(1834,436884902143926289),(1835,391835709247488007),(1836,98531291680769657035685929),(1838,391848903789715476),(1840,123616465476733266517180420),(1841,906210194384828244073138995238),(1842,4280086028997496553522),(1843,572025878461669447),(1844,572025877991931983),(1845,1148541614802854033),(1847,4612235521360380043309),(1849,3837314625581896466439),(1852,36876517642827479434805287),(1856,4095641094161963606038),(1859,16980353230),(1862,4280086022948169146423),(1863,74357498236005667501957255),(1864,9261094287949012394078),(1865,106115691372716),(1866,74356059178275094828253334),(1867,468400752277233669),(1868,139103053660364),(1869,1837538475210555468),(1871,59847953106111429574983815),(1872,69825297096763),(1873,140203236565190),(1874,869294244891926676),(1878,238715522013962260),(1879,1153061709118496958),(1880,9445881521098123124919),(1882,1004407726102994969),(1883,1099008066954502340),(1884,98530332310453589293457414),(1885,633902378470275643323270545566),(1887,7010591510957521100935),(1888,1819489987813892140),(1891,9003056068993060544676),(1892,1099004218327802025),(1893,1153061707239055532),(1895,1153027619761234080),(1898,9408839381174900383916),(1899,563009333223759925),(1900,554006529867948068),(1901,1819489987679658030),(1902,4280113056093489889316),(1903,1153061707239112815),(1904,7637807827213723418766),(1905,562985691710447648),(1906,616568497025452864129841119367),(1907,53199193144132843315757192),(1908,144128933447737351),(1910,391842306719981593),(1913,14315123785353289572356),(1914,824246153117745284),(1915,391830211957825556),(1917,140202699489439),(1918,454899300049502253),(1921,1153060605781074077),(1922,10847144917140509089798),(1923,10847144930335655264275),(1924,8523251547150365376681),(1925,7010591510957722427527),(1926,544751954966955230073764159636),(1932,4280135550448905371693),(1933,9445746397716005118112),(1934,9335065933273747808416),(1935,1013416031379972253),(1937,1153027620231135392),(1938,572013783364001814),(1940,6382978816356022435886),(1943,123710025072799),(1945,1139548160047980764),(1946,123709890871453),(1947,572024227046481959),(1948,30829305680793252013350916),(1949,716158662817661060),(1950,3837386691973973352455),(1951,1035927981732978822),(1952,4021840609816753848364),(1953,19647369056666438735020036),(1954,1148557009912078527),(1955,1153058409173934249),(1956,66499000473372251483439244),(1957,9445854497302007029944),(1958,255033179546521786635035754500),(1959,5922750836580945777829956307550212),(1960,38385793133245025526792196),(1962,74357498236005666696560806),(1963,70126220757663846895968406),(1965,130307430326419),(1966,37479061866046405432614940),(1967,37479061875055253954797596),(1969,117661570228367),(1971,1148553160547639473),(1972,58337386136381010359820311),(1973,648571675406966806),(1974,1153060608197271729),(1977,633901773749102416176682336439),(1979,522446696249196563),(1982,8264843959344669401113),(1984,67102135271650004401569934),(1985,8523224525002106986646),(1986,436900846203306001),(1987,292756517445337105),(1988,19647295310230786880356356),(1992,71334740861516989099909265),(1993,4279914870218672152617),(1994,418872699906048006),(1995,563017031751532604),(1996,84122438606985),(1997,1153060609204125870),(2000,1130507972356915350),(2001,67103463518288104782012566),(2002,4279883343371408932869),(2004,702645111263600673),(2006,125355600846953),(2007,633901773896676297839133237289),(2011,1022421581367271574),(2015,126459139006569),(2016,140754468757724),(2017,17249050744),(2018,2039904),(2019,983136),(2020,172882718169330300498908718328622868496393),(2021,391830761445163027),(2024,423386199231766535),(2026,14905541204448148553760),(2031,77380587606836832525336736),(2032,981896879624298639),(2033,3763563672035219521540),(2034,14905261979071758606377),(2039,136354475475031),(2041,83571004678231),(2043,571992889958408224)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2728312 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3bf42ac811914c1 0xe245668a410cfe 0x3bc6b9418d8eee 0x4aa0c6cacd031a) (w 0x3d4217fc1ad0d36 0x14dc4df850f1dfa 0x30d42598348861f 0xb0411281530c06)) (q (w 0x1efc3688e431db6 0x11fc18781190a62 0x9443b582590c52 0x10042f786f3048a) (w 0x3bc36042518816 0x274128800108be 0x62f786f3048a 0xd2c368852f02b5))) (q (q (w 0x1d845c9872d068a 0x116422b882707a6 0x129204ec5ef0de6 0x3c742f5850301d6) (w 0x16cc2d7809d0392 0x1624383818d0b36 0x63a380010f46 0x1c247858ef51465)) (q (w 0x252448a838f172a 0x362c4a489150876 0x42c487a31272 0xbfc68f824504f2) (w 0x20c0d680470256 0x14ea000cfbf12da 0x3642023c12308fe 0x2c8c799409d8a1e)))) (q (q (q (w 0x20c09887a30b12 0x334c61640018002 0x2c643b7853a8107 0x25ba075c12517c6) (w 0x17046ff412b8002 0x6b60e5815e831b 0x9163198aef0c69 0x9460148d3f0255)) (q (w 0x11a212cc4071451 0x162465f831101ee 0x28a41fd89590f46 0x1e8c5d1812b05fe) (w 0x4c406e81690b12 0x1e8c6c5836b04a2 0x3de12881310b12 0x3dc0b7c18b02dd))) (q (q (w 0x16243d18d8b0e0e 0x23f207bc2510262 0x4f20c5c8e303be 0x3742c4872706d2) (w 0x112c12881310f46 0x3dca160c0f7027b 0x1c843d185890e0e 0xc5e3d18760861f)) (q (w 0x1b942948607189d 0x1c9c383830f062e 0x112c4a4812b1b16 0x3743d180f70582) (w 0x3de12881310b12 0x1d1c0b38157125d 0x4c43d185890052 0x5bc17f82ed12b2))))) (q (q (q (q (w 0x362c06e870702d2 0x4c42c482510f46 0xa607b80e3027a 0x1cf4337826f0949) (w 0x2e8c3b087631f82 0x252439087a3001e 0x3dc07f81110052 0x9442c4812b0e0e)) (q (w 0x9c40e740298262 0x3de1558ba281bb 0x1c2209ec7a30f1d 0x4f436d86e3134a) (w 0x362c07b8ab70ca2 0x4c409587a30b12 0x2342014c02904a2 0x11dc30940f78196))) (q (q (w 0x3374014412b847e 0x25c2014c1310b12 0x356c70b4131952a 0xa44eb413d979e) (w 0x25bc5a2896c82af 0x5a6014897082cf 0x25b44958faf1271 0x2e8447e416f92de)) (q (w 0x59c471865f1c8a 0xa4098815712d6 0x3d145d441679272 0x25241cc871706ae) (w 0x1c1c4b8896b12b2 0x24e40b380290262 0x15ac52e85e28263 0xd0452984a3019e)))) (q (q (q (w 0x25ac45e87071346 0x59e098815702d2 0x25d40b7872d1c25 0x4c4383816712d6) (w 0x20fa0b3c0291f86 0x14ac4d18ebb144e 0x31b4182416f8e22 0x44c2798652839f)) (q (w 0x36c448a844102be 0x39c07787bf1db6 0x7b432182210e0e 0xb2c56488fd0b2a) (w 0x23f42ca8f9b1472 0x94632187071592 0x2f40a081471571 0x11040fa80a90aca))) (q (q (w 0xc4c76d8db1122a 0x1efc2ca8f9b0596 0x1c1c07680e711fa 0x3f52137c97512d6) (w 0xbd417d87bf1db6 0x359c1378fc91eee 0x14ac128805900c2 0x238c0f686fb0442)) (q (w 0x5bc45f896b12ea 0x238c0f6802912e2 0x25bc0b3894912d6 0x4c40ab896d1256) (w 0x24e401489710f3a 0x55e2a589708263 0x4c609881678052 0x57a0b7c5251745)))))) (q (q (q (q (q (w 0x5bc526425183c2 0x31ca0b7c70716ce 0x2f6c2f28da71e4a 0x5bc089825100c6) (w 0x163c4a483930e2e 0x943ee89750b4a 0x2fec47e81e11256 0xa44b8854f11c6)) (q (w 0x1e744b7813112d6 0x960b3802912e2 0x2c4c4718acb1291 0x94327854f0f16) (w 0x4c60b4896b0f3a 0x4c44b587dd12e9 0x5a43ce854f0f16 0xa44b8854b004a))) (q (q (w 0x1cdc2088774804b 0x5be0888b648263 0x3052128c68b16f9 0x54142426f8f3a) (w 0xbfe1248e2e8583 0x29c426786cb0a69 0xc4e3d68e3a861f 0x1a2c29e8b2f0921)) (q (w 0xc5e31a8639070e 0x39c07782ff1839 0x9545b543418656 0x1b6c3708b4c868b) (w 0xd5e08e815a8693 0x127408a811b0f85 0xe262a1896886d7 0x115a212c3951465)))) (q (q (q (w 0x1541c5443f880e 0x11462dc8eb08887 0x1ae20b3c1670711 0xb0c681445f89d2) (w 0x359c495448b8c1a 0x742262c1610967 0x1afc3ab41d180c6 0x160c0dc44df8eaa)) (q (w 0x125629e84948373 0x139634a848719f9 0x56a279c3ef19a9 0x37e2009c15f0026) (w 0x205a23fc25708fe 0x312297c0d9193a 0x10c44fa45318426 0x3a8c02a8de28a67))) (q (q (w 0x155e1f68f928a7b 0x295a2b2c1e510a9 0x2d7c573456f834e 0x15b424e4585847e) (w 0xe401d86288b13 0x11622acc55902be 0xe453045999946 0xddc009815f0662)) (q (w 0x17a65e9859906e6 0x36c2301c7ab1abd 0xcf442d460587c6 0x2c3a30dc46b0c0f) (w 0x80c189461d83d2 0x18b63788cca8627 0x3d2a329c65b146d 0x217c40b466f8caa))))) (q (q (q (q (w 0x19a438246838902 0x1a4e25a8dce8d1b 0x368234bc3e908ad 0x13c46994699880e) (w 0x13c60e2871b09d6 0x1a3c34dc4930a81 0x1c6c3c187850dca 0x1a9e27084928d4b)) (q (w 0x2a0a0aac41102a9 0x52c67646af87f6 0x14342d78fd08d7f 0x3b407385790f7e) (w 0x2a82360c88301de 0x28b423647058296 0x1b247cb470988ce 0x143471985348e4b))) (q (q (w 0x1d5608e8aa28e73 0xe345b98051169d 0x39c3da476b866e 0x189c41384528edb) (w 0x37645f644538bde 0x189c4ef476f97a2 0x2bcc70b46278bde 0x1e460f78b0e8f1f)) (q (w 0x19ba128c48704a1 0x1e7e38b83990f56 0x19543d0c66b0c15 0x1e9e37c8cca8f47) (w 0x12923deca791d29 0x116a3e4c5930b06 0xd323e8c2bb056a 0x1d9a3e9c0ed07de)))) (q (q (q (w 0x158c0be47dd94be 0x158e3d6846882fb 0x39c07783db05fd 0xdd45068a670aae) (w 0x31b23efc32b0de2 0x18b23f3c30507fa 0x3ba418247f18656 0x204c3df88210246)) (q (w 0x116c22b82cf1036 0xfa40f1845a8fe7 0x1fde2e38a3c83c7 0x10fa019c4770065) (w 0x75c646443f87d2 0x1fee180828883af 0x20663888b5b0519 0x6fa415c33105fd))) (q (q (w 0x181c232482f8b9e 0x20c60fb8b388c0f 0x197241fc6ff1831 0x942423c6bd0d12) (w 0x19ac75b42518e3e 0x1c8c2a0484f947a 0x14f424848538296 0x1e6463048719d46)) (q (w 0x21e6203877290ef 0x17c05c801902c1 0x4744de87748033 0x1ebc51740b98832) (w 0x16b420687768833 0x220e3d28f6c8f5f 0x22162d681d50bc9 0x320a05cc5ad0171))))))) (q (q (q (q (q (q (w 0xc9c5e148898e36 0x1a3c2e588889123 0x94632482509113 0x1c12254c4a90ee9) (w 0x344695470583ea 0x5141c3455b8ab6 0x32aa44ec723067e 0xf9c20e48a18b5a)) (q (w 0x223416e8ea10fea 0x2194424872f0eea 0x15a62c185689093 0x3d22457c407152d) (w 0x13ac4e748c58b06 0xcf419f84930946 0x10c4426853304ce 0xacc22c44a399f2))) (q (q (w 0x7b420385e9115e 0x128e1ca84a28a67 0x221a426c6f11c21 0x2fd246ac70b08ee) (w 0x19ac26448d78f32 0x1e3445e48db947a 0x23765078dd6917b 0x17bc413855914c1)) (q (w 0x1db6077876c904f 0x2832187c4cd061d 0x23a655a80ef002a 0x5d41c580b30379) (w 0x12cc0ae48eb867a 0x45408d8f428967 0x45408d8a9891eb 0x10241ff87ba91ef)))) (q (q (q (w 0x147628e8744921b 0xcdc1b0837d0f89 0x2cd4177838a86fb 0x1242177c72104da) (w 0x18d41c584e9028a 0x1bbc1e5800d1442 0x1c842f983370a2e 0x3fc1be44e98e1a)) (q (w 0x1c8428b83cd09d2 0xab21bec70d0be6 0x1c342f9826d179a 0xd6476343cd86fa) (w 0x36c1778387055a 0xf341be870d066e 0xd92177c7210be6 0x3d54274c70d047a))) (q (q (w 0x1c841be83cd05de 0x2f32177c3370be6 0x1e84252437d8e1a 0xf2c3778515147a) (w 0x18c424880530716 0xdf4156870d066e 0x1a2c39085f307ee 0xf36573800e8797)) (q (w 0xf361e6823f001d 0xf2c31c851784e2 0xf2e39085f305de 0xbbc2f985170c69) (w 0xf321e5c3cb0e42 0x3a3a177c5f305de 0xbbc1e6c721091a 0xbbe32485f30796))))) (q (q (q (q (w 0x3721e5c1df0d2d 0x8f433b40dd8e42 0xa44b445178e1a 0x19de0a68b608c73) (w 0x1d163858a3d0c15 0xb4c26d855314a9 0x12d422a87750ee6 0xf8c4e3872f168e)) (q (w 0xcf451647a18de2 0x78e18081e28f8b 0x1fd2487c70f12c9 0x115c3ab82cf095a) (w 0x249606c8c9d08b6 0x2b92493c3bd1841 0x3c12494c03b0072 0x34e22bdc4830af6))) (q (q (w 0x4e462a492d81da 0x2dbc67089d4925f 0x24d61058c569263 0xddc00980450edd) (w 0x1dbe0928be313f2 0x24de1b98f0506e9 0x24ee6ea8c09154d 0xf9c22a82b50ea1)) (q (w 0x269c16e888c88ab 0x70e0ba81c2927b 0x2b6237ec6fd0eb5 0x193433a475b8f32) (w 0x630b80008c9b 0x284224ac0530929 0x10bc21246758e1e 0x10be38789ae884b)))) (q (q (q (w 0x4aa100c201097d 0x4442c2412b8e1a 0x11463a08450897f 0x194a2c2c6f91c71) (w 0x1bfc3d14653875a 0x1d2639187488f47 0x131a2b4c5150ad1 0x1e9478144c78f1a)) (q (w 0x13c62e884f0927f 0xca2abc6f90aad 0x1142bd4033821a 0x250e0fa8aa08af7) (w 0x2ce24a2c7a50d85 0x39c7bb494f8f5a 0x258e3d28fde92af 0x1e3a2ccc4030b31))) (q (q (w 0x544259478f8dee 0xc5e39083168967 0x1562262c1510989 0x190441345598c82) (w 0x1e5c3a08cd0904f 0x259e1f385e892cb 0x366a4c6ca351a85 0xbbc49c499387ce)) (q (w 0x12a24d5c9491347 0x3a6c458849d0b5e 0x213415c8a66935f 0x1d4a4dec6f107da) (w 0x13222a9c7310aa6 0x18024e6c0930ce6 0x51434d49cf8562 0xa1234dc723001a)))))) (q (q (q (q (q (w 0xfbc4e545fb8bf6 0xef41b949cb8df2 0x41475243bd877e 0x15f42c384a4820b) (w 0x15f61cc8a7c877f 0x2d224edc4d51ccd 0x22320c1c183030a 0xab2268c4d1099e)) (q (w 0x53466f49df9d92 0x1bac19e89de93c3 0x13fc3d2808293bf 0xc8c7df863f0cd2) (w 0x448440839aca 0x17240f98fa28003 0x191412789b089ff 0x278e3118d229363))) (q (q (w 0x3ae09280eb0b4a 0x21f218bc267062d 0xebc59c44918922 0x1a2440c43af8f56) (w 0x17243c1487d8f26 0xdc49445c98e82 0x299c6ad8a0c9253 0x1e6465d49e58dea)) (q (w 0x24be0fd892e93cf 0x290a437c6d510dd 0x45c0ad49f5866e 0x2edc1bf87bf180e) (w 0x17c18249f783be 0x301c40f89fd82c2 0x30244a087bb0f7e 0xf94090811710fe)))) (q (q (q (w 0x7b4457853307aa 0x28064748f8887cb 0x14cc09089f707c9 0x20444588dd487cb) (w 0x38a43f5881184b6 0xf0e5f483c31b0a 0x2dfc1eb87eb1275 0xf0c15984070e5e)) (q (w 0x14cc0908a010566 0x101c5e9887f1812 0xf0e1f281ed115e 0x32f2299c5950869) (w 0x582457c6f30c82 0x116a49dc15b18ea 0x21324fbc2fb07ce 0x24f2500c6631c0e))) (q (q (w 0x38ac4584a058b4a 0x2c6c21983b49163 0x2ba41b94a0788d2 0x2de18f80b6941f) (w 0x3362508c6f71cdd 0x1f444264a15880e 0x37cc49387529433 0x2be2493c72f0de2)) (q (w 0x1b644ef4a1d8116 0x35541fd89a693bf 0x3e843c44a1f8b4a 0x289e2ba8c3a9443) (w 0x18c62a086310f11 0x179a516c6d90ec9 0x91c5104925924a 0x1c7431286290cf6))))) (q (q (q (q (w 0x28be0098a5e9443 0x15c42f084ad0e9d 0x47c04e8a2e9463 0x28be2d381d50ece) (w 0x109621289df0709 0x1192519c11f0a75 0x10cc75887431416 0x28de20187ba9417)) (q (w 0x5e00b801f0515 0x33ca00fc9db14a9 0x259a075c0f901d6 0x3e665a811d03a6) (w 0x7a4b3c04904ed 0x37b46cb401f8a1a 0x13ac70c4a41824a 0x119e3d584669487))) (q (q (w 0x3922017c6c3005d 0x305c6d385e50566 0x2c5c3d78c411476 0x1ebe20681db08b2) (w 0x2f1a124c2490bf5 0x386a2fdc9390746 0x16fc78d4a45881e 0x295e1f78ac28b7f)) (q (w 0x296e3838d4719c9 0x25ca258c4b11555 0x13ac7b14a5d8052 0x298e08b8a5894c3) (w 0x35c2538c0d717d9 0x19241be401d803a 0x14941714a738be6 0xfe2171c70f06ce)))) (q (q (q (w 0x1fb40798bd10806 0x6c11588051006 0xfe65a0856e86cf 0x57a2b7c5831611) (w 0x32a4061458383da 0x201631c89708187 0x24e253cc4151e71 0xccc4154a95972e)) (q (w 0x2a8643084809057 0xb8c4b589b312e5 0x24545e389750a96 0x1eac5c3846713a6) (w 0x24e43018949074a 0x15f63d5857c88cf 0x252428f85a51b2d 0x377c4b446038afa))) (q (q (w 0x3daa554c545154f 0xfec1b78469064e 0xafa554c7ab1552 0x2aa430142bf8d42) (w 0x180e495857d1292 0x6ca350c9cb11f9 0x2f440380990b36 0x22c4b781d5023a)) (q (w 0x10e42168de5122a 0x164234832707f6 0x11a204cc7ab064e 0x7545f941b38f56) (w 0x2640d98439122a 0x20e40df4099864e 0x1d546bf891512d2 0x26446341b392ea)))))))) (q (q (q (q (q (q (q (w 0x1a844ba87110366 0x2524195892b0c06 0x2a9a04cc4670afa 0x1cac4ba83fb0e2a) (w 0xc8c32d89b708d6 0x1c043d58099075a 0x1eac1d682da8133 0x16042c88aae8367)) (q (w 0x19544a288830cd2 0xb6e28f87ab004a 0x304c04c89730366 0x6ce1a582828133) (w 0x1f4a04cc0991f89 0x360a141c92b0442 0xfbc64f89490e02 0x9da233c0ed0f56))) (q (q (w 0xa54232804905ce 0xcac1a982190ca6 0x25cc43986fd1292 0xc8c1d687ab08ce) (w 0x9de37d80ed0cb6 0x25cc5bb8669171d 0x1b6c36e832b1396 0x25b47a386591292)) (q (w 0x1eac1d6865b04ee 0x338c36d8ce484ef 0x26a44ba44678f56 0x360c4db8d991292) (w 0x119c4b987010a8a 0x8340fb896b122a 0xeb432d827711fa 0x47c55142778f56)))) (q (q (q (w 0x7dc1048915118e 0x119c14188fc88cf 0x2d0c4a4879f12da 0x2f5c4b5896912de) (w 0x1eac380854b0a8a 0xa0e04c82771256 0x119e195820d0d41 0x147a2bec32b1395)) (q (w 0x23f410488c71afe 0x2524233896b0afa 0x9dc49582830732 0x9dc16d42838132) (w 0x238c14189730132 0x19ec33c42778a9e 0xbc32d8c508507 0xe943d58a930ad6))) (q (q (w 0x7dc176891485b7 0x119c56788fc88cf 0x16940e482db12e6 0x25ca16dc54b12d6) (w 0x360c47e802510aa 0xb6c4a485df0f3e 0x7242a5896b0b4a 0xb6e47187ab0e06)) (q (w 0x1dac0a780ff06c1 0x25220a7c33716e6 0x24542d3814f1bd2 0x25ac4958bd712de) (w 0x238c4ba89b70a96 0x153c04c82db0a56 0x24e41d287ab0e06 0x10e4232414f84ee))))) (q (q (q (q (w 0x1e547b3814f08cf 0x1eac16d89750e22 0x26413b8939074a 0x340204cc51f0a9e) (w 0x26f437a89a71462 0x2af416f414f8e5e 0x105c16b867f04aa 0xb6e4748bb084ef)) (q (w 0x19fc12a8c0905bd 0x1f7a16bc41705ae 0x276c29d42df8442 0xef416a8f5c8afb) (w 0x1e221dec37506e6 0xb547a646038c7a 0x18f619589c106ea 0xab42168a8707a1))) (q (q (w 0x1c920c9c19307a3 0x194e4e583ef0aea 0x133401d8a2f1b45 0x30943b385e51b4e) (w 0x754009815f0b4e 0x1a862e688528cb3 0x13be0e084ef0379 0x22fc2f180cb16b9)) (q (w 0x7ac55188511a4a 0x1ec425a889a8df7 0x3744756884d0442 0x3b41f787d31cae) (w 0x37ea37ec6f11272 0x181c54e4703865e 0x272c19786fc8c0f 0x1f4c10f86fd9272)))) (q (q (q (w 0x1c9621089388e2b 0x23aa298c3270a61 0x359c0af472b8692 0x310a3b3c8e31256) (w 0xcdc3878e311d26 0x1d9e3b38eed1272 0x84c47188fd023e 0x1eb40e48211041a)) (q (w 0x231c1938a068ed7 0x28fc08f892b03a2 0x17ac2a685d711c6 0x25a43d6876b1abe) (w 0x161c28184a1093e 0x23ac79144a1922a 0x23f457e800f028e 0x10c44638d67125a))) (q (q (w 0x1c844718d5f1272 0x1dae3d687b68baf 0x1aec35c866b0cb9 0x1974395885a8cbb) (w 0x23f457e800f028e 0x231c6b385d7125a 0x25d4446867b0ed6 0x24e42cd85c311c6)) (q (w 0x24ac6af85eb0a9a 0x128418984310406 0x127c0b389730f5a 0x6da2ebc5870a06) (w 0x1bf447e810d0122 0x15342e188e312ea 0x80c4958d5f0bd6 0x25cc3d684a10626)))))) (q (q (q (q (q (w 0x161c281896902ce 0x128604c85d70022 0x238c08f87ad0ecd 0x80c10988fd122a) (w 0x25a40e48211041a 0x10c477689148a07 0x161c30d8cfa8b0f 0x357c49c8f1f11fa)) (q (w 0x2d4448a45878f5a 0x5742c581d101c6 0xe2c496811311fa 0x216c4638d67067a) (w 0x24e4471832708ba 0x3b3c49587211abe 0x238c2c385630f5a 0x1e1c4ba445d92d2))) (q (q (w 0xfec2188433122a 0x155c4ed829e8b0f 0x367c49e89bf0a76 0x175e08f85b5182e) (w 0x3c42d810d16a1 0x1eb42c58afd08d2 0x197638a88fc8c37 0x25d42eb89150c36)) (q (w 0x9c4767892b0c2e 0x24e4471858708ba 0x25cc4b487ad1abe 0x129222ec50302ce) (w 0x11463d6845118ca 0x38c294802d0335 0x44c0a384b3001e 0x15a40bb86d50382)))) (q (q (q (w 0x359c49688fd15fa 0x24ac2f58509118e 0x357c49c83130b76 0x12ce28a88e30f5a) (w 0x31bc40b8e370511 0x2e2c49581d10aae 0x14ec47e86190c46 0x24f404e89bf008e)) (q (w 0x16d47768c171b3e 0x25cc3d6844b023e 0x13f40c6451582ce 0x1eb42c584b3094a) (w 0x2454189892b0cba 0x25d422e896f0a2a 0x25cc471858708a2 0x357c49c896902ce))) (q (q (w 0x27ac3d684a10a06 0x231a0c6c5430bb2 0x118a189c8e31bce 0x10c409d8f83063a) (w 0x161c4b44451872e 0x68c228817c88bb 0x5f6154808f0332 0x14ec518801f0a6d)) (q (w 0x25a46cc8a051a6a 0x1aa4089813f0276 0x185c52588fd02fa 0x1cbc0c6896b0de2) (w 0xe5c5e2897312ea 0x151c22e401f820e 0xe5c19f8137070a 0x151c50f8968820f))))) (q (q (q (q (w 0x5f61cb800f04e2 0x7c0ccc90f1271 0x25cc083897502fa 0x25ac3908397178a) (w 0xe5c53e8799031a 0x41e2a38804803f 0x24540838bab12e5 0x41e10388fd03fa)) (q (w 0x235c4b9859b0ac9 0x41c4ba84331a52 0x83c463820711fa 0x6344b58099003e) (w 0x41e2d38b0c803f 0x151c402897312d2 0x23f40fe891512d6 0xcdc217417d840e))) (q (q (w 0x143c52f44519272 0x25a46cc853b0a6e 0x22dc09f813b0022 0x88413f413f8226) (w 0x91c14482870562 0x4fc0b5838100b2 0x24ac5a485710ada 0x11443978e23109a)) (q (w 0x25cc4ba896f1aca 0x26400f817d178a 0x4fe0c6896b072e 0x29dc38180171759) (w 0x25a44b685ef1ac6 0x1b4c36e87231a06 0xc7459d86b10d56 0x118c1ed83ed05e6)))) (q (q (q (w 0x1cbc4958343027e 0x25d452588fd0206 0x1bc42288a7d0f32 0x2f144b9896f1aca) (w 0xe5c04c801f02fa 0x245200bc18d12d6 0xfec21889a70b5a 0x1e644ba8017003f)) (q (w 0x2f144b9896b14fa 0x63404c817d072e 0x25d400f8462802f 0x2640be8bc512e6) (w 0x216c0c6896b072e 0x11aa09fc017067a 0x216c09f84330f32 0x5f41cb8017067a))) (q (q (w 0x118a00bc099031a 0x1dd209fc3970646 0xfec21889150b5a 0x28fc4ba872f027e) (w 0x5f45e28973002e 0x6344b58099072e 0x4fe2ef8938802f 0x7e219801f12e9)) (q (w 0x1e9433888410ec5 0x7542d6801f12e6 0x10c4219891512ea 0x1edc463401f9d26) (w 0x1e940ea81eb122a 0x11460a584a282fb 0x3b422887b70989 0x24fc28988fd10a6))))))) (q (q (q (q (q (q (w 0x2f5449c88e30f4a 0x24542cd85a512d2 0x7c0be88a10bc6 0x27ea0bec96b11c6) (w 0x88461a865f0e0e 0x2d541c6896d1272 0x1cec4b786071256 0x25d438e8d290a5a)) (q (w 0x1e944b5801f02fa 0x35144b6417d91c6 0x1e9449586c30ec6 0x11761ca84dc88a3) (w 0x114600f87a508a2 0x1e941c680b5005d 0xb4005841e805f 0x1cfc39e866913da))) (q (q (w 0x33945d08a5b12c6 0x38c07688fd0e0e 0x15ac017893908a2 0x238c00f87a502fa) (w 0x3d6c20f400b92d6 0x1b942b383cf0a52 0xbda017c1a10daa 0x2a8c14582fd11ee)) (q (w 0x24ac7d68d670442 0x25b446388e30de2 0x21a42d58f84816b 0x231c6b3815f11ee) (w 0x7240fb8209122a 0x23f42b6857111c6 0x221a0bec92b0aea 0x154405a828b8e16)))) (q (q (q (w 0x216c4d68175122a 0x68c0ce8327063a 0x38c077817d08d2 0x25cc2ba88fd0ad6) (w 0x238c00f845d0016 0xc4c49540b592d6 0x224469288c685ef 0x7c22e892b016a)) (q (w 0x25cc2ba88fd11c6 0x3b8205ac96b0016 0xbc2053c26b014e 0x2d2052c26b014a) (w 0x2d60c68099002e 0xd44332832d096d 0x1072189c6f1109a 0x1fbc3f5884303aa))) (q (q (w 0xc4c1ed87f51026 0x1a0444643138e5e 0x28c5ac438d8b52 0x31cc44289151092) (w 0x10921e7c8c70412 0xf3c692892b072a 0x5341c6827f0ea2 0xc4c50289690e46)) (q (w 0x1bc400f83690896 0x15d447e856d0ae2 0x2d43cc89750e5e 0x6344b5800b12e6) (w 0xf3e2fb801711c6 0x213415cc2b90699 0xe34434442587da 0xcbc11388b31532))))) (q (q (q (q (w 0x11463788351069a 0xe54191826517b1 0x11443a688991256 0x7c01a83cf12da) (w 0x25ac212856d0ae2 0x238c05a879912ea 0x63400b800b12e6 0x231c02f836a879f)) (q (w 0x5840ad87ef122a 0xdae0e481f70412 0xc8c4638d251255 0x221448a445d864e) (w 0xe340078c7315fa 0x226446383131566 0x118c1ca892b1a4a 0x7c1b4844b0e9a))) (q (q (w 0xdac1e784250ad6 0x15b42ba88fd0e5e 0x1e644ba845d0ae2 0x238c0058973016a) (w 0xdae0c6896b002e 0x1094189838d04fd 0x2cc42ee87708627 0xe54784896f0ab2)) (q (w 0xc4c22882211256 0xd3419486cd065a 0x10941b5884d06a2 0x1bc400f83690896) (w 0x25d4397856d0ae2 0x2c4b980b50f32 0x5c471818d12d6 0xe540e484628627)))) (q (q (q (w 0x231c08d8ee886d7 0x118c7868209122a 0xdac3f7849d0f86 0x15ac00f83950646) (w 0x15d447e856d0ae2 0x2d43cc89750e5e 0x6344b5800b12e6 0xc4c07380ef01c6)) (q (w 0x3162104c01711c6 0x3c46a896d1f5a 0x46c020891515fa 0x17445f815f12d2) (w 0x1fbc24e87c3006a 0x331c0db436b9256 0x2940de81c502ea 0x2acc00781470146))) (q (q (w 0x223457e83270cf6 0x7ac2ee8915118e 0x8240be836b03aa 0xc4c07180ef01ce) (w 0x2d43cc89750e5e 0x15c42ba856d11fa 0x2c4b9801f0ad6 0x5c471818d12d6)) (q (w 0x2f2c0458f6a814b 0x206c1658a05055a 0x1cbc7cb83db07da 0x674656817512ea) (w 0x1efc48a81f70346 0x2d601a892b06d2 0x5f60fb8b5110b5 0x1734058814b0389)))))) (q (q (q (q (q (w 0x5d415684a50aa2 0x6742b7808f0122 0x2d4007808f8346 0x238c00f80e715fa) (w 0x7dc005897312d6 0x1292048c91502fa 0x22c04682ad014e 0x349404788c7001e)) (q (w 0x6740ba817702e6 0x7dc0be80910346 0x25ac04c801f122a 0x29400b88e3031a) (w 0x168424e408f9256 0x1f0c27b84f90bc6 0x39c0af811b0bce 0x224446382f71ace))) (q (q (w 0x754495801f0f32 0x22844ba809191c6 0x238c0c6896b011e 0x2242047c0a5002e) (w 0x228417b89750f32 0x1292053c8e3003e 0x2344a185510b9a 0x51c69288c70116)) (q (w 0x6740bb8173001e 0x29c48a81f70346 0x264047801101de 0x5c471818d12d6) (w 0x30a047c92b014a 0x6f40e281950b36 0x231c00780a3028e 0x11746928afd021a)))) (q (q (q (w 0x38c053891503ee 0x238c0c6896b003e 0x2c649580a5002e 0x65c03c814709dd) (w 0x2ac0c480c51582 0x164c25280b58a02 0x117469288c70ade 0x30e0fb892b11c6)) (q (w 0x1b4413f85f9050d 0x2f2c2ad859f0082 0x2a8c37d88510bc6 0x238c4638d6703d6) (w 0xc9c05a41778e5e 0x164c25284cb02ee 0x39c1a583470ade 0xfb46f980c301de))) (q (q (w 0x7c1b4872f1f2e 0x25ac00589730de2 0x29400b88e3031a 0x7dc058808f1256) (w 0x164c77d40b5922a 0x2d44ba871d037e 0x23e058808f122a 0x29c4ba80ef0121)) (q (w 0x6344b5808f1142 0x23e052801711c6 0x28fc50581c915a9 0x2452048c3950f32) (w 0x2444ba88a115d6 0x23f404783950646 0x238c00f80a50ca6 0x25ac00b800b12e6))))) (q (q (q (q (w 0x2b54210401f831a 0x2b3c2d28968811f 0x15d4450891517aa 0x7842ba808f12ea) (w 0x7c49c85df11fa 0x5c471800b12e6 0x1992005c18d12d6 0x5e25684fb1afa)) (q (w 0x19640ad80d10a6d 0x41200fc11f03aa 0x2ecc4d3408f8476 0x296014897a8123) (w 0x29e61a8d6f1db9 0x1072058c5711c29 0x1ab205ac8131086 0xc5a061cff71db6))) (q (q (w 0x192c1fb839d13be 0xca43d341778be6 0x65e10c82ef1272 0x2bfa0dbc7131dc9) (w 0x37c6cc8dc70a46 0x36e0a280db0282 0x3c06d86af0709 0x25d43028197036e)) (q (w 0x2a6c306848b0062 0x1bfc389869d0e52 0x17cc14681771a82 0xc617789390c96) (w 0x149c2908a9f160d 0x12e430280db094a 0x1af42458975090a 0x1a2c6a087130c1a)))) (q (q (q (w 0xbbc0bb82bf1272 0x1bfc32585f3051a 0x37e28e84a481b7 0xab406f8477001d) (w 0x1c4c06d866d0cd6 0xa3434583f70dfe 0x10a206dc64b0be6 0x36c1388c0500a6)) (q (w 0x24e40f683e30e26 0x2d1a06dc03105de 0x2ff432f89750e5e 0x24e42f98d4101b6) (w 0x7d448b40db85de 0x181452880bd11fe 0xf345ab804f1a6a 0x8644ba84b90a16))) (q (q (w 0x183435e848b090a 0xab4590866d1536 0xca419f833d06f2 0x1c4c018883f01b6) (w 0xfdc6a0867b0bb2 0xa340bb82bf0d16 0x24e437f864b0be6 0x34d4478403185de)) (q (w 0x19ec01888e50a9e 0x17cc6a0864b051a 0x25644a4826f12e6 0x2d1a018c9490f3e) (w 0xc47e240db8d92 0x37e1f3881c8063 0x20620a2c0db06a1 0x8449c417786f6))))))))) (q (q (q (q (q (q (q (q (w 0x65e2188ebe8043 0x230436b86d9062d 0x6de3278949073a 0x6fe4b9878b12d1) (w 0xe7c3278b130a8a 0x8264a4870117ae 0x3f14327844510f9 0x1fbc14f42879292)) (q (w 0x88469a8a1105fa 0x1be439781ed1fee 0x25644b6828d9272 0x147c60980310c2e) (w 0x1c045eb83990412 0x193c7e289491626 0xafc0db892a857f 0xa1c48a41b792ea))) (q (q (w 0x314c0bb41b7836e 0x2f5c4a4864f0d12 0x147c08f85a70e02 0x25d47e28c13036e) (w 0x47c3028958823f 0x2f5c1cc8209036e 0x193c58989390e02 0x1f208fc9491f8a)) (q (w 0x267a03ec68b090e 0x135c14f4177866e 0x82657d811e836f 0x47c143c79d12e5) (w 0x25244d08fc4857f 0xa3449542ef8a3e 0xd0c4b68c1305de 0x8247e280310c2e)))) (q (q (q (w 0x5da018c2bf0a3e 0x371c47e89490726 0x147c7e285a50412 0x25d40188939057e) (w 0x932018c11f0f26 0xe40af411f8b3a 0x376420183751b52 0x39c19581ed024a)) (q (w 0xc413c895901de 0x6d40d041778c2e 0x6862c980930346 0x3132104c3e3193d) (w 0x2564018812502ee 0x24e41d48a8882ef 0xa361fe8ee2849b 0x5de4ba81770499))) (q (q (w 0x25d40bb83ad1511 0x93678380f282ef 0xafe1b9882b06ed 0x3942177c69518c5) (w 0xc4e1f182f78656 0xcac1248c0b0279 0xbb4489413d8442 0xd1e20f81a2862f)) (q (w 0xdae37b8a69168d 0x25641bccc9912e5 0x25cc64c896886f7 0x25d47e280310a8a) (w 0x1c4c1d48a891af6 0x9bc012438d9272 0x21f475a8806804b 0x25a4012837b12ea))))) (q (q (q (q (w 0x304c7e280310a8a 0x2644ac838d0c9e 0xd0c0c0851e804b 0x6066098151004a) (w 0x17cc004864d0921 0x9be04c89588013 0x25ca1bdcfe30a6d 0x2ec44e041818302)) (q (w 0xe661238cfe871b 0x9ba1cfc0e702b5 0xc40c0851f1932 0xfb478c87508303) (w 0xd0440b43ad8df2 0xf3e1958557193e 0x6064ba81811f89 0x2a241d881771f89))) (q (q (w 0x147c0c087690132 0x304c0a880250686 0x24e2012c03106d2 0x6141a840318752) (w 0x1be4195843f138e 0x101c540417787d2 0x6161fe8a368303 0x24e205bc0b71581)) (q (w 0x10ac5a643a5874a 0x198443443a98672 0x3c468a8a991b7e 0x137c363873101d2) (w 0xfbc6898f971586 0x2c421d8c6f10656 0xfbc1d88f97099a 0x1ae43968aba87ef)))) (q (q (q (w 0x5cc277441f8efe 0x10a644089388843 0x206a140c5d10501 0x1b546a3442b980e) (w 0x11460fb856e887f 0x2bc405e804b0d4d 0x1eba025ca430116 0x286472140bd8b5a)) (q (w 0x11d446284a488bb 0x7d43e48089110e 0x7e2d3801e8917 0x24e207cc40501f1) (w 0x173c414410f821e 0x128637c8af48923 0x58219dc33b1271 0x15b42f144a383da))) (q (q (w 0x12de36783ac8967 0x31ea262c6610ead 0x1b545c444cd8f26 0x13ee385884e89bb) (w 0x362a281c4450b91 0xe8c49c45158f4a 0x77c0768ce68747 0x2d1c1588ed88a3b)) (q (w 0xf7c37a87d108b6 0x8ee11d89388a43 0x24e2117c22f1271 0xd8c49c435f86be) (w 0xd861b0893886c7 0x24e21c9c3931271 0xd7449c436586ca 0x42e085893886bb)))))) (q (q (q (q (q (w 0x24e207dc0fb1271 0x44449c40ff81fe 0xd661ac89388223 0x24e2291c70f1271) (w 0xe8449c452d8e1a 0xe9e1d389388743 0x24e211ac2351271 0xe4449c438f871e)) (q (w 0xcde19b89388723 0x24e219cc3391271 0x8f449c4237846e 0x8fe11f8938847b) (w 0xed21dcc3430771 0xd0c1d943b58686 0x9061a182408767 0x24e22adcab11271))) (q (q (w 0x2c4c49c4567958e 0x38607089388ad3 0x24e22c3cb2d1271 0x10d449c44138826) (w 0x16865f08938886b 0x24e22e8cc311271 0x267c49c45d79902 0x17ae50989388bbf)) (q (w 0x24e22fccbb91271 0x347449c46058f72 0x186667489388c0f 0x24e230dccf51271) (w 0x2da449c416382c6 0x25e04b89388c97 0x24e2326ca4d1271 0x2ef449c464f9daa)))) (q (q (q (w 0x197650489388cb3 0x24e2080c1011271 0x131c49c46098c12 0x10be2178938898f) (w 0x24e2095c12b1271 0x3a9449c44bf897e 0x19d633a89388d03 0x24e228bc5171271)) (q (w 0x13a449c437d86fa 0x5be0b7893889d3 0x24e2345c9f51271 0x14cc49c46a990de) (w 0x41608289388a67 0x24e2171c2e31271 0xd0c0df408f811e 0xd0e5398938837f))) (q (q (w 0x5721d4c3a91271 0x60c0af46ab9762 0xdd456f8e1e8307 0x3bc7d246ad8656) (w 0x29bc20886ac8d77 0xec2356c21f0436 0xfdc2f043b18aea 0xec62ba83b10b46)) (q (w 0xfde3a183390ddd 0x134a36bc33906c9 0xf5c06f44d38e36 0x16e42bf893481bf) (w 0x2a646038fca8aff 0x10047218817117e 0x33642278ff7176e 0x1be40a2444f83ce))))) (q (q (q (q (w 0x16e60fc8c6a828b 0x1bbe1278a411b91 0x1bee1b886cd1805 0x1e2237ec2b5139d) (w 0x17ea230c77f08c2 0x17143bf420f841e 0x213237fc71b0e82 0x86c1f68285056a)) (q (w 0x2a646d388688437 0x25fa386c0ef02a6 0x25aa387c9890a86 0x1c3e387871382ce) (w 0xd8a38ac9a30041 0x2142369c6d30dc2 0x93c37d41e583ca 0xfec76f862a8dc3))) (q (q (w 0x13e400c462b8dc2 0x199200cc3050142 0x1d4c5a380a1896a 0x1fd227cc3e30df2) (w 0xc4423246fb8fde 0x1e9459c43118f32 0x1cae19483628e53 0x3bca2a4c54912f9)) (q (w 0xb745374731830a 0x295c47f473b85b2 0x15262a480e30206 0x28239ec33b14c9) (w 0xa8417e85850442 0xf641f58e1e8143 0xfae101894e8543 0x1d4239fc5751f2d)))) (q (q (q (w 0x15d425047538d92 0x38c0b044a187de 0x14e02984428ec7 0x110e336823d0c1d) (w 0x365c54789e30b2d 0x165e07785a5024a 0x1bbe09286450ddd 0x225a257c6dd095d)) (q (w 0xf8c0a246dd8f32 0x117622e8456828b 0x10723b3c79718c9 0x14344258537024a) (w 0xd9220eca55135e 0x2240c4423b8476 0x13dc182476b8c36 0x2434167881f0fea))) (q (q (w 0x115c6d384b3078a 0x13de5ee85211516 0x15b415a83c10df5 0x7b46c3845b0ae2) (w 0x1cbc1f189c7168e 0x167c25942b58de2 0x1dd62d68c168df7 0x32823c3c5931125)) (q (w 0xf4c511478b8dea 0x49e28481268f2b 0x1e7e044810b0345 0x391a3d3c2b114cd) (w 0x29ba3d5cc3f059a 0x2702129c41704a6 0x344a3d7ca6f0082 0xeac49547b78d92))))))) (q (q (q (q (q (q (w 0x1ee647486148757 0x270440484030399 0xcac00280cb126e 0x32e20789c2800b) (w 0x73620b8f3714dd 0x329c3e8c7bf0185 0x122e086848a8fbf 0x134433e85b309b1)) (q (w 0x19f620387a089b3 0x1e2e19580ed0f15 0x1ec608b81210f61 0x7cc27780b31405) (w 0x13be03081608167 0x19a402cd750fbd 0xfca001c1330006 0x127422e80df187e))) (q (q (w 0x7bc42886fb10ca 0x151c4b443f38e5e 0xa7614e892a88bb 0x211a11bc2371255) (w 0xd7420f823d058a 0xb8a20fc799063a 0x8fc08242e38f4a 0x186c5e48658820b)) (q (w 0x7f43944807963e 0x176c23148198746 0x7f4217833910b6 0x1cbc22e85a50746) (w 0x176e4ce88191336 0x11744ba8ddf13d5 0xe8c0fe846307f6 0x11745f7802912e6)))) (q (q (q (w 0xce442d48198d02 0x14b411e83611a6e 0x58c34083a31032 0x148c2c3885a9033) (w 0x206404781051a6e 0x261a047c1630746 0x17ea047c08f0bb6 0x1192082c08f03fa)) (q (w 0x58e21682ad05ca 0x19ec344863b1329 0x1754271850a85cb 0xb94230c4610d72) (w 0xb14117898f1256 0x1e6442d8163047a 0x4144a985fb041e 0x2a5432e845d0a56))) (q (q (w 0xce434080970746 0x41604c842f066e 0xb964a6863b1309 0x260c48181071235) (w 0x179c27a841e820f 0x1df439386f10392 0x58c117885b08ca 0x17ec54a83390f32)) (q (w 0x17e44b98105085e 0x41634083a30cba 0x15d447c88b911e5 0x11941fd8329020a) (w 0x7f419c879910b6 0x17e44b985fb040e 0x10bc19b83a30cba 0x19ec34482e508ba))))) (q (q (q (q (w 0x8f4117892b020e 0x2a5419c879902c6 0x25cc2fd820703fa 0xcdc1d1865d0bf2) (w 0x11743408097085e 0x7f40b182c508c2 0x17ec107879910b6 0x2a5432e845d0a56)) (q (w 0xce434080970746 0xebc0474097885e 0x14ac6ee408f812e 0x216c23183fb13a2) (w 0x10bc4ba85d70672 0xb8c4b9808f0a46 0x23e04b83a308ba 0x3664082cb2b0bc5))) (q (q (w 0x724295897513a2 0x25c04781fd040e 0x261a083c33708ba 0x1d842b580291526) (w 0x41c4b987a512ea 0x7241d18a950db2 0x181c22e8097011e 0x10ba047c0990746)) (q (w 0x8443d687090672 0xd541d18681011e 0x1b6036892a811f 0x25e1f7857509bd) (w 0x2a42083c2991255 0x3a8c3448871174a 0x21da0b1c6490f32 0x12942e584e50dc6)))) (q (q (q (w 0x83e2a388e683fb 0x37da108cccf0949 0x18cc31a847b048e 0x11ec1cc4299824a) (w 0xfec5f1837705c7 0x1a240928299095e 0x8841b542998e32 0xdae2f5836485cb)) (q (w 0x7140e080a31e75 0x1e6421684688383 0xe8e26d829e8733 0x1b2456683af90f2) (w 0x147416788b2883f 0x56c22d803708ae 0x3b41f086f502c2 0x3de00d80f6885f))) (q (q (w 0x136e4e084618f5e 0x1d9c2dc85c90949 0x1c7422285c30f2e 0x24640e988e689bf) (w 0x3df447344e394a6 0x79c47e451d9f52 0xcdc2ef458793d6 0x238c2c3c3910b0e)) (q (w 0x175e48a81d30bab 0x232a024c049017d 0x239a05fc8bb03da 0x231a2edc1e903de) (w 0x12c445745f983d2 0x62a258c6f10cc2 0x1e7c0e0418b8b0e 0x1e7c024800e8b0f)))))) (q (q (q (q (q (w 0x3cd42c38f2f011a 0x142419b838b0402 0x6ec79a819e8093 0x22c18f8a1d0312) (w 0xab2045c5090876 0x28741a4808d1186 0x70405180491e5e 0x14243cf800f1802)) (q (w 0x70c05b40498116 0x3cbc10080ab1802 0x2de284858d1e6a 0x1240b980fb0339) (w 0x7240c5808b016e 0x1242fc85d48093 0x175c2ea81ed12d6 0x44c1238cde8093))) (q (q (w 0x2de014894a8117 0x8207dc4dd0ec9 0x154c25941739ac6 0x1fbc37d855c8313) (w 0x67e2ca8a5a8317 0x2fa0ddc71d0a05 0x1e5c2df40bf8bb6 0x5060a08e528383)) (q (w 0xbf20e1c5090a61 0x127c27d42018df2 0xc4621b831085fb 0x1a6a1a4c4370db9) (w 0x1c6c248438b8a36 0xd1633f8344886f 0x1eaa248c6f31401 0x148c1b542d385a6)))) (q (q (q (w 0x127e320893086d7 0x361a26ec7190c61 0x11f426c44fb8e5e 0x5ce2fb817289b3) (w 0x1562281c21f0d3d 0xbc0d1451b8bde 0x14c632d892a805f 0x24aa18ac3151255)) (q (w 0x8c449543198632 0x8be117892a8463 0x24aa184c3091255 0xc8c49543218642) (w 0x156632b892a8647 0x24aa2aec6511255 0xe54495439d873a 0xe861d0892a872b))) (q (q (w 0x24aa192c3251255 0xc2c495430d861a 0x1d603a892a8617 0x24aa039c0731255) (w 0x1ac495407180e2 0x8d611a892a80d7 0x24aa1cdc39b1255 0x97c495438f871e)) (q (w 0x986130892a84bf 0x24aa131c2631255 0x99c495426984d2 0x8ce119892a84cf) (w 0x24aa11cc2391255 0xa44495428f851e 0x996132892a8523 0x24aa1d3c3a71255))))) (q (q (q (q (w 0xa5449540318062 0xa4e149892a852b 0x24aa14dc29b1255 0x9e41394297852e) (w 0x9d613c827484e7 0x902121c2790485 0x9e403d424184f2 0xede13c83b680f7)) (q (w 0xee203cc27900f1 0x9e41da43b984f2 0x9e613c83b2876b 0x17a21cfc117073d) (w 0xece22c84570566 0x18422c3c56d1775 0x9022c6c52d046e 0xb16308860b058a))) (q (q (w 0x18b22dfc3230535 0x5442a840db81b6 0x175e1d58a468bab 0x34459f857511a1) (w 0x9ce173827281a3 0xe02173c5590b19 0x176e2188267072a 0xd34366874d0c01)) (q (w 0x118a2fcc6f906a6 0x11aa2fdc3950862 0x264c7ea446b872a 0xc8c656460783d2) (w 0x229c3678e728c17 0x109405a4611869e 0x19463888d2e8c63 0x1a9232bc8bf0fbd)))) (q (q (q (w 0x73a32dc43911ae 0xb6420f41cf987e 0xcc61b983770662 0x179c26785531249) (w 0x4c426b841c883f 0x281469a8a8f1462 0x1cbc2d28c991bbe 0x2844198455385da)) (q (w 0xcc6397840710f2 0x3bc0ae801506a5 0x99c2ae829682bb 0x8cc14b465d864a) (w 0x227400746818632 0x16fa013c0270522 0x148c1b245bf872a 0xf84042842e8d37))) (q (q (w 0x994007408581da 0x3edc1c08b07085f 0x1a7e380839d0e2e 0x8ea042c1df0109) (w 0x8ee37386d50216 0xab2352c3a108c9 0x14a2364c319061a 0x11d62898475021a)) (q (w 0x14a633584730c1d 0x1324161802b0481 0x43c1ae402b8c26 0x30cc310862e8483) (w 0x238a309c6cb024a 0x1bac59e462195ee 0x44c1c0838707f6 0x1b363908267144a)))))))) (q (q (q (q (q (q (q (w 0x8041a8801b0455 0x200440983db065a 0x11ae219846a8dab 0x2b9a36ec39714f9) (w 0xe4432646fb8472 0xa7479f81068723 0xe1c3e2829a8e13 0x97c156474d8702)) (q (w 0x1e7e18c829c8efb 0x184230cc2370c31 0x157414d46118442 0x191c53b47ab84ce) (w 0x327c1ed85028f8b 0xf6c5114801941a 0x14e426a85369033 0x20a664d834e89ab))) (q (q (w 0x1e02415c71d1319 0x1d42351c6a30d62 0x14c467146b18d8a 0x1e0603589dc8d8b) (w 0x1942083c74d020d 0x19fc5bf46518a62 0x894300483f8816 0x11a300c6f90cc6)) (q (w 0x138422f46f98b4a 0x1386276854088bf 0x1ed2276c71b105d 0x22a40e480130136) (w 0xfec2db868708d2 0x19ec26b82dd0666 0x26c4406837506ee 0x14413a4333849e)))) (q (q (q (w 0x216c18e882b0f7a 0x10cc23283110646 0x8bc2164311872a 0x5ec02781c6863b) (w 0x17240a4874309a6 0xcd462f843909da 0x13e38d800d1242 0xcd651e85930515)) (q (w 0x44c4908c5f0cb5 0x16de117829489a7 0xe84352831d06b9 0x196e37a8a66863b) (w 0xb64f6802d005d 0xd7c37385250ec1 0xbe38383a106ba 0x2692270c45f09c1))) (q (q (w 0x1d7a343c55d04c6 0x7541ab47438e0e 0x19b418c86bc86af 0x8dc30743198ab2) (w 0x28f4335860f8ab2 0x2754458849e8d7b 0x84c58d449f96de 0x1d8610684688ebf)) (q (w 0xc8c4f384bd0211 0x42634489650aba 0x1a942d0822f1d25 0x8cc30645a18646) (w 0x1b4039800e8c1b 0x1d34118842e80db 0x10be19f806c8463 0xe3c132814d0d15))))) (q (q (q (q (w 0x1a2e4f887f4829b 0x27a2080c22f0201 0x4741d9474d8096 0x200c44f47bd880a) (w 0x339c531482b8456 0x27a434e8c3c905f 0x183c22186e3086e 0x10de2ac85cf0b1a)) (q (w 0x18f2221c5551cc9 0xff476087311c4a 0x1fc41f1852108ae 0x183e0e987bc8b1b) (w 0x196227cc82b09f1 0x2362080c3a70202 0x237a31ec8ef17d6 0xa4a188c7990622))) (q (q (w 0xb6c0ad469d848e 0x5408d806685b7 0x560b0834d02b6 0x8ac6c6803b1051) (w 0x1efc47b882702be 0x202c00a80e701de 0x388440d87cb1006 0x5616786f507fe)) (q (w 0xee40c8f410289 0x3d04401822b01b5 0x36e29083c51c42 0x109c39984f90401) (w 0x214401d80ef01b6 0xb3c36a8821060a 0x148437a8d5708ae 0x129201dc3e303da)))) (q (q (q (w 0x36e0fd84ff0502 0x51629085dd1a25 0xc120fdc6611dad 0x5141fc422b903e) (w 0x1fc400d832b06ce 0x120468341458412 0x1e7a140c5ef0a36 0x2a8424f4367845e)) (q (w 0x2a5c6cd83fd1d82 0xfe437e87e687f3 0x98405682f087f3 0x27a40078691061a) (w 0x120611782350cb2 0x189c6ab83f908ad 0x7b42f789f10a36 0x37c3eb849e87f3))) (q (q (w 0xfe61fc83e707ae 0xd5a24fc5711249 0x13fe1958c1f148a 0x10f403686c90f55) (w 0xe6c6db8cfb026e 0x1a242ae82671372 0x1e6437f81fc8bbb 0x1c6441141fd8d12)) (q (w 0x1a1c371877a8dab 0x98c14d46ff8e32 0x7f2131c55d061a 0x1e64344855d097a) (w 0x52474f41fd8646 0x9a6246826900d6 0x3cc26d81850fc9 0x1600280f38036)))))) (q (q (q (q (q (w 0x39c53c4185844a 0x474069801302be 0xcac0ea83571912 0x1b543648a7e81a7) (w 0x1c642e18a49170a 0x1e5c4b2855d0d12 0x28d436485b6844b 0xe3c1338cfb087a)) (q (w 0x2fb214dc55d066e 0x3f9422b430d813a 0xba413a443d88b2 0x16de13e8a0c85d3) (w 0x13764f786ed09b9 0x1efc6738e210879 0x45408d80611532 0x4560ea815b02c2))) (q (q (w 0x20f40a586e709b9 0x13761fb82ac887b 0x42e0858b6d06c9 0xafc2078415102d) (w 0x103e19c8aa4857f 0x279236ac05d1531 0xa22124c32b0492 0x134174406580ca)) (q (w 0xba621987da809b 0xdbc09482c10511 0x7a40318bc08253 0x378c29e827283d3) (w 0xa26195855684e7 0xaee7cb82bb0e9d 0x205a160c3db1871 0x1b540af453d8d56)))) (q (q (q (w 0x23d2355c8f51c42 0x1b560b0815b00c2 0xa14007824713c1 0x3d4116823f0192) (w 0xcdc2968e9706ca 0x27c2116c0e30bee 0xa163fa8f410d62 0x11341428497093d)) (q (w 0x1f943ff86d5045a 0x14ac01085f7121a 0x10240f6858707fe 0x56c03088f6845b) (w 0x16ac04f428582c2 0x23dc0d780cd0356 0x22c009409f81ea 0x8646ba809f01ae))) (q (q (w 0x14b414280e306ca 0x22e19b852b0042 0x27e65380e70d55 0x27dc1fd822d0daa) (w 0xf3a066c6f103b6 0x3d620183fd07c6 0x84206dc13b01b5 0x3e12037c76b00de)) (q (w 0x4a408f88650b46 0xf5c2018ec1102e 0xc043c88e5510a2 0x23d2094c1ef13ee) (w 0x75c7c381d11d2e 0x136c3f841ab8602 0x286c4178c4c835f 0x12220ebc1ed0656))))) (q (q (q (q (w 0x6bc10442118292 0x8b62f5864c835f 0x22f44448e990fb1 0x1c479d819a850b) (w 0x333c2c9808d00d6 0x151c471419b864a 0x371c2ba841e86cb 0x2343c043ff87d2)) (q (w 0x107e24584a5001e 0x23a456183d303ad 0x16344b741d783da 0x252410488e901ce) (w 0x2a1a226c1ed12e6 0x2ac1788789143a 0xfec123868f0a02 0x66c4e0862f094a))) (q (q (w 0x72405f8153064a 0x39c07781b90b1a 0x82448c890101c6 0x25344c4860f0f16) (w 0x1c6c142844d130a 0x10da178c36502a2 0xa144b9443788ee 0x383c0288540889b)) (q (w 0x8dc2ac829680a3 0x252430789148913 0x107e0fa841e893f 0x193a26dc143001d) (w 0x26d4164869b036a 0x130c26086c90ba2 0x17d421a83f70902 0x1c6c25286bd0b26)))) (q (q (q (w 0x6e408785230a26 0x146c1fc41b581c2 0x10dc7df896d0c4e 0x6d42658211001e) (w 0x14ac3b488fd01c2 0x127c4a485130e36 0x25bc0f686f107fe 0x25ac1788365089a)) (q (w 0xb264358e78836b 0xbc64848c4b0c79 0xfde4ac878b11f9 0x180a1fcc1e707fd) (w 0x270431783fb048e 0x1a5424385410226 0x24621ffc5130e36 0x25ca21bc94d0c1e))) (q (q (w 0x3e64a4891501f2 0xfe20dac1b512b1 0x105427f44818dea 0x238c0ea8c8911d2) (w 0x151c243c96f122a 0x1c6c2af82af1292 0x13c26982f0893f 0x1cfa027c7990ed2)) (q (w 0x340bd42f187de 0x290c24a8493038e 0x13c17888fc801b 0x10e427687830e5a) (w 0xa1424f81a50a8e 0x6d44b5871b0f32 0x245406988e2809f 0x25ac30b89490a8e))))))) (q (q (q (q (q (w 0x1410440d3809e 0x1647087f10902 0x6e456986af11f5 0xfec21f83068927) (w 0x2a0c2c984b901c6 0x25641fb86b70412 0x194c24984a50ce6 0x11344a483ff000a)) (q (w 0x151c0fe855d0c2e 0x292415682af0d92 0x34c37f86890e36 0x2ec43174005809e) (w 0x16002896a809f 0x1ac34780510525 0x444373800f0efe 0xc74120835f042a))) (q (q (w 0xe841178b870cea 0x6d419187990abe 0x151c29185130e36 0xe842334051800a) (w 0x1440da83230f32 0x1ef44ac4051800a 0x25241b2891503aa 0x34e4b5805103fa)) (q (w 0xc1c27281a10949 0x3c34d823b0dd6 0x144c64980e10372 0xfe42f588fd0e36) (w 0xd0c5cd85131926 0x1c6c52482ad045e 0xa142ae86ff0d12 0x7f4069897312b2)))) (q (q (q (w 0x25ac142800500a2 0x194c56288fc800b 0x1a3c2a3850b11c6 0x8cc18c86b50a52) (w 0x25cc31f8fbf0cda 0x1e64191896b050a 0x2c92028c71b0abe 0x23742578fa10df6)) (q (w 0x1564155869104be 0x6d608688d481a7 0x19ec3bc85ed0c49 0x2a1c1568789067a) (w 0x1c6c51a8ecb01a6 0x238a069c70b0a26 0x8563b485f70076 0xf142f788510d15))) (q (q (w 0x2454471896d002a 0x14840c4821512de 0xf8c22d8457059e 0x151c37a836909c6) (w 0x238200ac005089a 0x11920c4c3690622 0xc8c3cc8433072a 0x25ac002801512b2)) (q (w 0x34c336860c802b 0x17bc4c8870b0ab2 0xa144cb8a210bda 0x52c429847b088a) (w 0x28844b740d38a26 0x161400d84f90bfa 0x109c10088190e66 0x116c22b82cf0a42))))) (q (q (q (q (w 0x1bd41b4876907c6 0x8560e48445034a 0x194c4ac84ed11f9 0x151c38d82150312) (w 0x214c52181c508f6 0x34c0a584450a26 0x56002801512d6 0x2562069c79908d5)) (q (w 0x25cc471896b1506 0x99c31a84af07f6 0x1a242ae818983fa 0x151c142871b002a) (w 0xec4ac4015800a 0x25ac5f2805111c6 0x151c142876912e6 0x14600a800506d2))) (q (q (w 0x18fc02886890311 0x151c142871b002a 0x148c1164015800a 0x1400a838f029a) (w 0x3d418940058a86 0x1bd4002894912b2 0xc6c3aa88c6802b 0x252447e84ed122a)) (q (w 0x543cc855f0552 0xd940a88653076a 0x1438d8727089a 0x12e0258852802b) (w 0x231c48a870503ea 0x2a5c1798301019a 0x144c5a9896f1aae 0x14647e854711c6)))) (q (q (q (w 0x2a5c08a82fb013d 0x245204fc1ed1aae 0x2a5c04f83fb087a 0x256432983e300a2) (w 0x151c39383b911c6 0x1462268005002a 0xaa442984ed0019 0x3ac43a0871b0abe)) (q (w 0x10cc3c2868f11ae 0x359c3b1400d8f32 0x164c0498891068e 0x245432981d511fa) (w 0x12941c5800d11c6 0x235c3c287410d1e 0x157c2198eb10552 0x1c6c22680510f32))) (w 0x542a380050a26 0xd92d6 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,5755942663878540451868),(1,46196027622603199355924068726632161286),(2,1148539965199556648),(3,220453289377796),(4,609136625549371947772552855685),(5,12953510009),(6,9408848405968622395445),(9,17593863946245),(11,4021840612566875078672),(12,227504470769102659421339790593436498524647688377516037),(14,405366852517666837),(15,563003285573984281),(16,8412152194057900466201),(17,62871669679760696973426833),(18,2040039),(19,64986515060305552884154408),(20,16979533911),(21,40546241087151246336802813209815195689),(22,621517536988779262622387380372),(23,9445872482558893522984),(24,136901613223976),(25,8449347462419258081413),(29,20937876534424597688551460826585038873),(30,9335174033409505534136),(35,463922444504342535),(36,100609676443681),(37,313096668005384472718237000841203834658961),(38,126455045546025),(39,14646962521644497838084),(41,9076694405056833142919),(50,2109489453416436832292743151665156),(53,79723788034088),(54,84122438541352),(55,42373564366741046240971477182202290228),(56,79723788017704),(57,84121834528808),(58,84122371432488),(60,684622468900487209),(61,83572548509737),(62,1044962121573064870),(65,1139537162514931817),(66,544971292596740121),(69,1338000906731663499819230795176609823828328051340377564424286547157008),(71,12953264180),(72,58337459990946486665846878),(74,15033171992),(75,563009333559205917),(76,2040001),(77,247720521641435143),(78,51682885181459),(79,29318849472629457180418073),(80,110016861793418370311692329),(82,1139537163924217958),(83,802221719743082816760656986121),(87,67103020796430335752716423),(88,314474553005990655443782287404),(89,470467693448185180483509993616),(90,19345137664825822487609374),(91,1139528365683712054),(92,572010482681241625),(94,69825498456095),(95,1008889889078911009),(97,14905541204447678767136),(101,391845606865674271),(102,19640968939980963658910587788827972760176911679513),(103,140204713083100),(104,309514329334900468891244347396),(105,9408708772937080242216),(106,123159664853113),(107,468396903785209861),(108,4612208486566060204064),(109,631411082262931280449613537425),(110,8523251546600273862791),(111,1842040971433844782),(112,968361341596360756),(117,314467903397433403022699077654),(121,1318492813661570559407714228936722),(123,1365185175439756402694),(124,1135007172259225625),(125,76473561164708686467727524),(127,10000425012),(128,77075441183528923494252584),(130,702630267856863264),(131,609136623815170812868958421032),(132,9445881510652963987496),(133,73752592365613516999139380),(135,10537312308),(136,10000310324),(143,53332421566486),(147,9445746397716004724881),(148,309516445471715248288376889361),(149,1062975421308510260),(152,69825297080375),(158,31435797944126655579889693),(159,106115154288692),(160,7748456757111532191891),(162,1393961288191071237026515198284697143901126680),(166,968374534258720808),(167,2576175541247168623990706113273909),(170,69826370822199),(171,1843320),(172,4575283473772683313201),(174,4279883343370335207429),(177,1148544913942167745),(179,2072801),(180,16980574295),(183,1031425481684066356),(185,31133566534276037996781593),(187,4686035980413466746909),(188,2576081440877856162699231914672132),(190,8117436684477735870612),(192,4686035980413466746912),(193,314474553374592230958364270600),(194,16949705630576475990890531720144289813),(195,711622073277489207),(197,21104030036372685446239567487525290016),(198,123708011634809),(199,1040449725315408017),(201,631407757274164957200801570965),(203,7121271975399778410631),(204,12282175540),(205,61963351929511994608197672),(207,1153060605982384276),(208,7564025352868171325588),(211,232759023551496071958751133700),(212,17114833125),(213,31434469584890866457321489),(214,139627533044989960),(215,309521582225744394256581361688),(216,19647295278696244109811718),(217,18438074320190232779202568),(218,1031445275376590981),(219,4095636590562067726380),(220,140202430685341),(221,1153061707037728927),(223,1040449171868319797),(224,1148541614803247264),(225,1013416028762390664),(230,572024226576769071),(231,38387896039554180803002384),(232,184664628830322705),(235,299612622925878217742395580436),(241,562985690300915729),(242,563003284902879249),(244,257511175540465312561046429713),(253,4612140932572455116853),(254,1148544913002471464),(256,68723436593188),(260,562985691240636436),(263,123159731503128),(264,74357129229057803783757959),(269,314474553374930016325123514406),(274,1148544913673281576),(276,5922750837791199965689772211765252),(277,14314894102872073764880),(278,1098979476430176308),(279,95118829191208),(280,40878466845031459475914359228731555880),(281,125905692565544),(282,90718635196456),(283,125905154768936),(284,125905155432488),(286,125905692565556),(287,125905155432500),(288,101166076895284),(289,1026915284114505769),(290,74357719601440902302318798),(292,299612923607752568314836262918),(294,48854727042712330370368120658547875844),(296,127008962699471),(297,571987392802971655),(300,70126220505415531740192793),(302,572010484829118496),(304,96218475716648),(305,1040432680737505320),(306,100616522227752),(307,127005875298344),(308,8523364123394603802664),(311,2039872),(313,9408879935012694573097),(314,1035923583015108649),(315,4685941425712012869679),(316,9150449853405432553513),(319,4021840617514677665836),(320,3635421659530673657595164001299092140122701849),(321,77380550659309886483300463),(323,17249017980),(324,562980193548214313),(325,1031445275376910484),(326,562985691509088288),(327,101716033871912),(328,101715899654184),(330,8560118009300832780328),(331,8560081975006121230376),(332,77077581330136376671658009),(333,1148544910853832744),(334,8560118009300698333224),(335,4095636594410358423596),(336,151045309478398148029513392132),(338,220455974060076),(346,38388007003771789273112601),(348,490925348289355796),(349,4612235524110165966893),(351,119685685481877322019815428),(352,563013731270221877),(354,604184865318429929678664278057),(355,391842306787057683),(356,66463874530453079755141772745992626194),(360,563007134804353069),(361,572014334193311791),(363,572013781216280623),(365,119990351956544902012280852),(367,309521583553878441265960525846),(369,1148545463831027751),(370,37782916828106973918961705),(371,1031448572635545640),(372,77380661164109204261380241),(373,1843224),(374,69824827285535),(375,9445881510652964102334),(376,4612235524108890578973),(379,35061247124809994245414953),(380,1967616585244835444633674426081297),(382,127008962724045),(383,17531453724441157293981700),(387,1148555359436914878),(388,106114751782952),(389,97318524297256),(390,232759023440815608066249637892),(391,468430991934496847),(393,37783211800350326656507945),(394,106114751766568),(395,7084261362870419718199),(398,77380661164105354090807336),(400,106114751537192),(401,12953460776),(402,11879456808),(408,38388006918205595376345110),(409,2854842514303854806786436188528299739101470742),(410,69219046921740840957354132),(411,12282388532),(412,12550823988),(413,12013690932),(416,982941922646356913473246666773),(417,127008962355252),(418,4685941425715099918383),(420,1148555360443310255),(422,32988905898004),(426,10268876852),(427,436879402505281556),(428,101715899752500),(429,3837377657284981891077),(430,101166076821556),(432,1098979476094746676),(433,9002839868169239298100),(434,1761304),(435,8560118007649551155240),(437,97867541823540),(438,292760367212527647),(444,9297731023634443018295),(445,252566065176379990021716885508),(446,1044961022799355956),(447,14905261975772418277405),(448,855785096552431766),(452,1843286),(454,14646994047942407692292),(455,101717106917416),(456,1098978924661211188),(457,136901614297140),(458,106115288719400),(460,1148524019664126112),(461,101717107744808),(462,136901614297128),(463,247727118711201811),(464,106115287646248),(465,4095636603756207259692),(466,136902151184436),(467,101715093651496),(468,9224241334397867106356),(469,106115288473640),(470,563017027187785773),(471,2576168107864461350941290377101356),(472,309521583406448604964677025821),(473,2398355982997856133142),(474,9150418326556760252457),(475,9150449853405433364521),(476,9150449853403419287593),(477,9334845229950213267601),(478,307028474806638644704122732566),(479,15101305038),(480,572025876515348512),(481,314473343748102608295335100441),(482,562985691508899871),(483,1819489987478298665),(485,562985691710201881),(486,8560329705974398378119),(487,309503145848709327832360493081),(488,9408708770188167053466),(498,4685909879623900176409),(501,123708011643039),(505,38388007003771790145626129),(508,563013731605815325),(519,74357940935341591244529716),(521,140204712501300),(524,3837386691972967055367),(526,11601907076523386260282246582388973902051986882585),(527,40545875969110013254112280056427585576),(528,62568921648468431511666835),(530,4686036011199658041364),(531,38083487868852574695555102),(532,1098979476094623796),(533,17531121683041232512786438),(534,140200686117036),(535,824257148368265256),(538,990910128676118580),(539,8264961087021922131993),(541,105015642783903),(543,138003474841748),(545,522471439086608434),(548,1144019320927789214),(550,17114521724),(551,314466089639638480371205775385),(552,986394431937814676),(553,31435871794158843229233184),(554,4612235521357964099629),(558,1253462),(559,1153051260872089776),(560,153521189556928375632842383381),(570,9003002018099541287045),(572,69825095983126),(575,463918594066161671),(576,4612231007312976191517),(578,108312969494662),(579,569500176249504891598618927148),(580,8449401510561984184360),(581,73752408024273019714281605),(584,38388007003775639980097581),(588,42207532655818064186526380050776989832),(590,224306412503116),(592,563003283292266516),(593,436884899660726280),(596,13503588686185123004494),(600,4612235524109293625421),(601,563003286044237856),(603,563017029201076269),(606,1153052362061488304),(607,1044961019980455988),(610,4612208491515674730556),(611,1148557008301383732),(614,1148554808070226079),(616,69827377635407),(618,47834259382294),(620,572025879065714767),(621,968361341193601156),(622,631423777976479276839243972660),(623,1148541612319826077),(624,5192905996368712438710847963267222),(625,1008893188150665249),(628,1031422182813761588),(631,184665178586120197),(632,77076954032733892203765910),(633,4612230984222426505241),(635,170161290001531969162397580005119432589343),(637,572025876515356719),(641,215419098289421144135301373970),(642,124809335308436),(648,1751949738842415122),(650,139102986444973),(651,8449626711987856973876),(653,4464575992126815543303),(654,1008892088639037473),(655,2039894),(656,4612230989719984775200),(657,2007092),(660,127558718431396),(662,16443547700),(663,119688268350334854356123680),(664,16712015912),(665,1139528916379344948),(670,143617668984422439949571260420),(676,64683176724174285696327733),(681,314474553190453592580847755289),(683,562979093835259945),(684,15638241320),(685,1098979476430422068),(686,15638257704),(687,1148553159809441964),(688,140204713124023),(689,1013416031782568096),(690,563003286043729937),(691,136901479923764),(692,1153058409375260724),(695,986376289995956372),(701,3763487110844574400551),(702,4686035996358533046294),(703,1148541614735728785),(705,436884899660742664),(706,68726724976693),(707,563003285842427935),(708,15053106167432971141196),(711,4685909891719199383577),(715,314466089639593440526574231573),(716,292764215503224854),(720,9445831950163522256936),(728,50033617788953),(731,36572035423903963441954825),(732,9445746397714998091933),(735,8560158545545769582632),(740,9445881518898898518175),(744,8412706204989036666932),(745,5152286701149998147341654684778638),(746,136354475982873),(747,9445602257234933522472),(749,8523265057397880832040),(750,1148544910854660136),(751,101167016419380),(756,19647332212725034982252566),(757,10000318516),(760,216060880781411),(764,37782769240639186508480532),(765,7121267467951457689640),(768,4612154448320548741165),(770,1121500773101920308),(771,122106193817057960447385617),(772,139100570230836),(773,1148524018523152424),(776,287233524912152361977518661673),(777,3800475183379724541977),(778,21103522817663573781386730943262277636),(780,8449437548705657290792),(781,9408636702147627589684),(782,292766963879583761),(784,86871619854359),(787,3837386693622905561120),(789,633902377325937933076073472041),(790,4612230989719984816164),(791,30240126844950),(792,172884214037600916159510796999939458318356),(795,140204444524728),(796,16980295801),(797,495452590638030889),(805,76473819184913245789143092),(806,1098979476430290996),(808,1148554810553204776),(809,4612231007312170688537),(811,314463066513378650913555816466),(812,9408623198495705374772),(813,544968543952085028),(814,8523220010955307024424),(819,572017632124198943),(823,1153058410315161784),(826,12349235252),(827,8523364137141049639047),(828,77380550686333686760472748),(830,38388007003774538052198453),(832,8560320669634796781608),(833,25994783133577488414113798),(834,17114833053),(835,1108012517094187048),(838,139103724937380),(841,4021822604766240948252),(843,562985691710226461),(844,572017630178107414),(845,97867541938228),(846,6789194542828612812839),(847,75567051060247575357587496),(848,7933045821429597528223),(849,9408965512754282086577),(850,9445602264932789157928),(851,126457864577158),(852,1130504672546816052),(854,38385424153325907137044505),(857,77380661366798127675728055),(861,4279883343371408973829),(863,9408807852129016660127),(864,8214690355266556165292223898001429),(865,140754468774108),(866,1139547611432681512),(868,12483698728),(870,69822255308792517060386856),(873,1112490274037334068),(875,1098981124422664244),(878,1153027619761160345),(879,1112523263144657044),(880,3837386676580274069545),(884,391848903789715464),(887,38387859348748908074704921),(892,4685936918815997894663),(894,4280113054993776779309),(897,4501528025423814238227),(898,67103315912816914783772817),(900,574473698252265853157117050920),(902,16118796218247631296296920847959080966),(903,8322285654),(905,2072672),(906,69822218027972258880102425),(914,1148539963723669556),(916,1139516820946157727),(917,9002839860471583375411),(924,4612208495363898400838),(925,61026586763311),(926,5866771763054439981108),(929,140754468946156),(930,8707908163813708087502),(932,7932955736241568268447),(933,34088820334614),(934,5172583961500354207818467184451729),(937,563013732343971891),(941,140201625657503),(942,1842001386330562566),(943,9445881507352281546897),(944,9445746381771072995485),(947,140202833731774),(949,631411987850383259507547480116),(950,1769943792292634630),(951,3210012722241076428825),(954,69825498406943),(958,837770147548946472),(960,53198639737299335484858408),(963,923325895078477969),(967,4612140932571314167849),(968,436884902009708561),(970,522453294862737428),(976,38388007003774538052255797),(977,1121522216464916676),(979,4279914871318385139757),(981,8523224525002375233576),(983,34088551882759),(984,1751930493294796804),(985,571987391796207641),(986,216055242866692),(987,563017579560869933),(988,11602018577521137802950402254271736206653722345478),(989,213858904293420),(991,222652312633348),(992,3318039),(993,224851335888900),(994,4464566958540355608614),(996,14832746653),(997,3252489),(998,3318025),(999,3350793),(1000,314456416978594864539795243012),(1001,562979092895604761),(1002,3285261),(1004,17114833116),(1006,2089328376747784434528494993686532),(1007,314456416978594864540265103366),(1008,3318031),(1009,3350799),(1012,3252501),(1013,572024229395554366),(1014,3318037),(1015,572024229395554336),(1016,4612230989720119058468),(1017,14456672959355533238530143528209760260),(1018,3320765255823988736044),(1019,8449613206687204286623),(1021,3837215523849904463880),(1022,3350817),(1024,2535600808242131822202296369053714),(1025,3252517),(1026,21103604058719614348968641140684431378),(1027,631412290081838163164841181236),(1029,3252519),(1030,4058752127205888040982),(1032,274853519207667371243443904518),(1033,216057927548972),(1034,14646976032994075500562),(1035,217707194990636),(1036,563013729055580180),(1037,222105241501740),(1038,224854020571180),(1042,3285297),(1046,4612235521360111607837),(1048,1153027619828261021),(1049,220458121805900),(1051,1783495277937418316),(1052,122609975935006),(1055,572025879065534511),(1062,572025880273846332),(1064,563003284902903825),(1065,8191322758108935544991),(1066,563003286043754525),(1067,3318085),(1069,12953534641),(1070,819741999438700567),(1071,3252551),(1072,3318087),(1074,222657145061452),(1075,1824007332880343058),(1076,217709342736460),(1077,1801492083522560018),(1078,1837518131762454546),(1080,1148544913942167758),(1082,9076798001593969074199),(1084,572024230267854903),(1085,1153027619827204112),(1087,571992890495336480),(1089,139103590424753),(1090,572010484358963225),(1091,1098999269787467924),(1094,69827377872990),(1096,1153027620230897809),(1098,8523251547150365327510),(1104,572010485164269593),(1107,31435797894589808457883654),(1110,125352446599209),(1113,287220224957064504800886964228),(1114,287220224957064504802296365062),(1118,17114833101),(1119,391835709717291015),(1122,8080394567646874599564),(1129,9445881521099733590175),(1130,1031445275376517253),(1131,1148544913472233662),(1133,69219120722229034256801932),(1140,4464359792956422692869),(1158,1751935993403244575),(1171,2576175541246984021427135044763676),(1172,47832446869511),(1175,6789117975588439728263),(1177,436899747228819487),(1181,15089828488004130512916),(1182,69827377741871),(1183,139101174227101),(1184,1819489987679600669),(1185,67102135271649454511538321),(1195,522446696249237523),(1201,9335151500565344141472),(1203,1035927981531652233),(1221,51682885427219),(1225,562985690569318417),(1233,127008962437172),(1235,69827377741886),(1237,127008961380404),(1241,572025878662799391),(1244,1071984270166614182),(1245,391848905400533023),(1246,4686036011199792324653),(1247,51682885394454),(1248,34088551882774),(1249,391847256133115935),(1250,8117351106189076889745),(1251,572025879938170940),(1252,87421443301508),(1254,8117504253867792375965),(1257,106115691282591),(1259,1253496),(1260,983064),(1261,69827377619015),(1266,36572035423906712019771398),(1269,1253472),(1272,3837386691975785865248),(1273,833201119059836952),(1275,562985690569449504),(1276,391843406298685460),(1278,6165973851538228195355205413535749),(1279,869283249036443676),(1282,572025878663061551),(1286,544965795038658580),(1287,391851654649405462),(1288,563017030409134125),(1290,4685909879624235933725),(1291,9408708773486836048025),(1293,463906499438460975),(1294,7674624745370176069774),(1299,563003285104205849),(1300,70126220505415531538866201),(1301,123614657439076978249580550),(1302,1139548160517701811),(1304,4612235521360111845453),(1305,423386198426509337),(1306,140200551833772),(1308,633901772789241148365995319316),(1309,69825498669118),(1310,125908712800453),(1312,4685972942113311342617),(1313,15436669071),(1317,572025878662783005),(1319,571992890495352870),(1322,4095636601008770613294),(1323,4612230984222426505236),(1324,2089231806845254059076751080964100),(1326,8322490455),(1327,31133160660864922755940356),(1328,14362927247),(1329,2089231806845254059076751081005060),(1331,522450545815232548),(1333,572010484829143110),(1334,1139531116677685405),(1335,34088551882790),(1336,257507245719818253582884552710),(1338,299612320325443395514253123604),(1341,571992890495377446),(1344,562985691710398496),(1345,4612122903329531928601),(1346,1153058410315186360),(1347,140204578291884),(1350,423386198426705945),(1351,4685909891719534927897),(1353,572010485164728352),(1354,138001058529332),(1356,218254266122244),(1366,74355948497810652302508182),(1369,990879889489010821),(1375,127004800630824),(1377,544968543952085012),(1383,563003286043729945),(1384,990879889623326867),(1387,292766964148076561),(1391,571987392802971689),(1392,38387896237737305700835372),(1398,4685864843627626668057),(1406,100615985537171),(1411,9224480056518695641235),(1418,562985690770677785),(1428,79167588868105),(1432,38387490413869084560539692),(1435,572025877991710751),(1440,423386197420032007),(1441,3800421122591875735577),(1443,563017030878896181),(1444,572025880273715260),(1445,3800421130838347161625),(1449,126451958226985),(1464,572025877991792671),(1471,69827377872958),(1472,9445881518899099844780),(1473,138548934615101),(1480,32946549349750620708782124),(1481,19275915559573569869821912760382242852),(1485,138553766912117),(1486,100066161860671),(1488,140754468831389),(1490,140203236270257),(1491,9445777926760882086064),(1495,9445881522749001416894),(1496,1787959290313760772),(1498,7010591510958125006983),(1499,184665178854596613),(1507,140200686059680),(1513,34088551653395),(1517,572010485097168925),(1518,436896997979987999),(1519,454896551404675113),(1521,391851654649405465),(1523,37479061866046405432672284),(1524,37478951172067865758367772),(1526,1918587496001439842308),(1528,108313439338637),(1532,4464566959640202780692),(1535,824246153117843588),(1536,100615985488004),(1539,1823973793681547270),(1540,69822679752751),(1541,391843407506776071),(1542,1148524019664027807),(1543,463922444504784918),(1545,2039832),(1547,69825297080351),(1549,3578961113414436593686),(1554,563003285842878496),(1555,38083524784860919274766366),(1556,171516769580832406488843954350690505269270),(1557,4280131070491999150116),(1561,391858252256043033),(1567,69827176046639),(1572,238708374383042582),(1573,436878302859436054),(1574,436884899660742676),(1581,4575283472122811891761),(1582,68009715161149554038136982),(1591,2361444477154332344336),(1593,405368501919383568),(1595,1153061706232332447),(1596,9445881514501254660255),(1599,139105000063133),(1607,572025878461554743),(1608,571987392802840601),(1609,74357461301979076927676551),(1611,1139538264443338916),(1612,4686035998007800373303),(1618,7121271971551890374815),(1619,238713322386694149),(1623,571992890830741529),(1633,571992890830938160),(1634,571992890495377430),(1636,4280113054993441464356),(1639,7563957791726800871560),(1643,1153061699789250623),(1647,7932955736241568268438),(1650,140754468946077),(1651,292763115857379348),(1653,30829748465705265861550086),(1664,38386715538020300621275180),(1671,563017029805056045),(1673,563000534513369133),(1674,391858251249369095),(1676,119860794851473),(1679,572004985794191385),(1680,292749920375586836),(1690,572025879535558743),(1693,122406949154115208255578133),(1694,3468379737510098706453),(1701,436900847075991577),(1704,626473226191728011716364329117),(1707,436884902009765913),(1710,544996034964398118),(1713,463926291520200745),(1715,83572547723273),(1721,454892702778163205),(1724,463901001746030614),(1728,47833453633555),(1730,33539064520742),(1732,391843405828882440),(1733,140754468700333),(1738,47832447107091),(1739,423386197419933721),(1740,1144031963700273247),(1741,292766964148019217),(1743,572017631654305817),(1744,572017629976780822),(1746,38386900045993434027507756),(1748,30829305680793252013326340),(1754,75264192389006769999233048),(1757,436884902143983641),(1758,1475820599486753849348),(1763,563003286044024861),(1765,572013781216305199),(1769,1783478785128718412),(1771,9408965508355497320620),(1772,391847256133115929),(1773,572004986935042073),(1775,572025878663061566),(1776,454892702778236933),(1777,140203236565158),(1781,3837138962656239230993),(1783,9445881521099197178046),(1785,572025880273846364),(1796,38387232159441056772317225),(1797,2068961777548874065597864459100166),(1798,463904850170945558),(1803,454896551270432809),(1806,2089231806845364757556692634509333),(1809,572024229798355023),(1818,1842020078028251140),(1822,391843405828792327),(1823,30829748429675369062522886),(1825,1819524072808636460),(1827,554003234286264358),(1829,436896996973273119),(1830,240189082819664412155060797484),(1834,436884902143926289),(1835,391835709247488007),(1836,98531291680769657035685929),(1838,391848903789715476),(1840,123616465476733266517180420),(1841,906210194384828244073138995238),(1844,572025877991931983),(1845,1148541614802854033),(1856,4095641094161963606038),(1859,16980353230),(1862,4280086022948169146423),(1864,9261094287949012394078),(1867,468400752277233669),(1871,59847953106111429574983815),(1873,140203236565190),(1879,1153061709118496958),(1884,98530332310453589293457414),(1888,1819489987813892140),(1893,1153061707239055532),(1902,4280113056093489889316),(1907,53199193144132843315757192),(1908,144128933447737351),(1910,391842306719981593),(1915,391830211957825556),(1917,140202699489439),(1918,454899300049502253),(1940,6382978816356022435886),(1950,3837386691973973352455),(1952,4021840609816753848364),(1959,5922750836580945777829956307550212),(1963,70126220757663846895968406),(1966,37479061866046405432614940),(1967,37479061875055253954797596),(1972,58337386136381010359820311),(1984,67102135271650004401569934),(1985,8523224525002106986646),(1986,436900846203306001),(1987,292756517445337105),(1988,19647295310230786880356356),(1992,71334740861516989099909265),(1994,418872699906048006),(1996,84122438606985),(2000,1130507972356915350),(2015,126459139006569),(2018,2039904),(2019,983136),(2032,981896879624298639),(2039,136354475475031),(2041,83571004678231),(2043,571992889958408224)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2728312 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12942f9851709b9 0x13c452180a9147a 0x144c38d8541038a 0x1dac24540158a46) (w 0x3952028c1f50a46 0x52049c30103d2 0x324c0a485410e9a 0x186c0fa8051001e)) (q (w 0x6e407085130e36 0x2d4c54a8306802b 0x231c72a809307f6 0xfe447e810f002a) (w 0x1c9c1db895901f2 0x238c01086f10e8e 0x113400685470a56 0x18aa00ac0051292))) (q (q (w 0x2d4c4b7833310ea 0x543cc855f0686 0x25242a388e30042 0x144c38d87690a56) (w 0x22a00ac00d000a 0xf1c40b87e10fda 0x6ac0668dbb05ea 0x27dc5a983f9078a)) (q (w 0x1c544b786f10092 0x146295854711c6 0x91c6b387fb118d 0x14448a86bf0e0a) (w 0x23f408784e9146a 0x8419b86f107f2 0x238c295871516a6 0x2562002c547000a)))) (q (q (q (w 0x113400a80050e4a 0x4740d64005801a 0x150c002896a801b 0x5651e828a800b) (w 0x1c32028c205199d 0x5840af80e70236 0x22f44b9408b83aa 0x172c2e284a50127)) (q (w 0x243411540a9800a 0xbe422d84570812 0x161c1f183c50a42 0x2d4c17e88ac819b) (w 0x1794066809281eb 0x171425284a70b36 0x143b488390b96 0xf8c04940cd92b2))) (q (q (w 0x1da441c8959013e 0xd942e585c5094a 0x2e9a04fc0cd000a 0x217c14040cd8ab2) (w 0x21944348487101e 0x25b42f789f10c02 0x25cc4b78587019a 0x22f43cc832303fa)) (q (w 0x166c29585e509ea 0x171425284a70b9e 0x27c1b281510b96 0x45600287691072) (w 0xe6437581930a09 0x23f43a282330976 0x28f43358529019a 0x12f47df86530d22))))) (q (q (q (q (w 0x1e6419181fd12e6 0x129408a863f117a 0xd9400285cb0b8a 0xd241e840cd813e) (w 0x132437186eb032a 0x19ac00a89cd0056 0x129438d870b147a 0xae00285cb0b8a)) (q (w 0x4560b9851b1f29 0x19cc21f842d1bdd 0x1a245d286b90982 0x255c08a80e312de) (w 0xac4b682210bf2 0x1e64054865311fa 0x178c2f2856b09ea 0x1714252859b0a56))) (q (q (w 0xd9437a80050b96 0x129407a80cd013e 0x33400285cb0b8a 0x1da40ea88388057) (w 0xe3c0a6822c813f 0x148c2e7895901f2 0x22f41b2809f0056 0x142e585c5094a)) (q (w 0xd5c071831c8153 0x1e64191800b1292 0xd9404f802b0152 0x2a600287691072) (w 0x10d447e8acf0125 0x12942cd85e30ad6 0x14ac0548021147a 0x17141b2809f0056)))) (q (q (q (w 0x16f44b580050b96 0x3d745614005800a 0xfcc0e7402b941a 0x3f8406240938782) (w 0x224204fc1f5199e 0x346404f40a98f4a 0x1dda04fc325199e 0x274a062c4170e76)) (q (w 0x2a404f82910776 0x2a61908a6d0e52 0x2ca066c00512e9 0xeac23140b382ea) (w 0x17347c04115840e 0x52c28080ab143a 0x154429411b83ea 0xe1c2cd844104ea))) (q (q (w 0x1b943738e91070a 0x199c3fa40558e46 0x1ebc7c4411d9662 0x2b7c37a840705ee) (w 0x155c70b8f4082e7 0xd447af83528313 0xabc19e877c8327 0x27a0d5c3850702)) (q (w 0x1b9c516409f83ea 0xc9408d841e835b 0x15144b841cf95fa 0xfec0d58e4283d3) (w 0x7f621d8aac8357 0x1fda10acd6312d9 0x93c53d422b8b9a 0x171c0258704845b)))))) (q (q (q (q (q (w 0x3a025c1f50a32 0x16e4252423380d6 0x8ee0fc81c10f2e 0x14540fb89d312c5) (w 0xa161858ee684bf 0x2aca145c1f715a1 0x7dc2fd429183ee 0xaa638f8c928527)) (q (w 0x10c40a583151129 0x7f217bc3950526 0xa4c0a583150612 0x205a149c3950e46) (w 0x73a17cc3db07da 0x12920e7c70714da 0x13466f42fb866a 0x13652188530dda))) (q (q (w 0x1e642eb4307838a 0xc1e0a583068613 0x2852185ca871bad 0x259c14e431187c2) (w 0xc7c4a14315852a 0x25aa025c5c70096 0xcac61443198a86 0x1c0c52c431b824a)) (q (w 0xc7e0f58ee8863b 0x8ee2c581b90475 0x1d42190c44118b9 0xcce39789c70d26) (w 0x1efa19ac2671ead 0x190c402433d80be 0x366c72143478442 0x39c1a3434988ae)))) (q (q (q (w 0x297c29d434783da 0xd5e53085d286a7 0xba2184c3230611 0x1b40b542e9864e) (w 0x11dc36f800886bf 0x114451e40098e16 0x17cc3858009058a 0xc9c059885a8013)) (q (w 0x10c409d838108c6 0xb2c54340b3840e 0x132c34a87f50f12 0x1f240be438b8e32) (w 0x1b321cccc0d0eb6 0x10bc08343bb8736 0x1c842ae8267070e 0x2bf41af41078736))) (q (q (w 0x40c1cd813b03e6 0x9c61388e9e8737 0x27121e3c4410931 0x1e345d743d18b2a) (w 0x33e2ca80ce87ef 0xffe3fa87331059 0xb02036c13700d9 0x47c52f41378ada)) (q (w 0xcac0928a8f02ba 0x27a204c5a5013a 0x107e0388089118a 0x1e8a216c1e912d1) (w 0x13342528a3d0a0a 0x10be3c981bb088a 0x25c2075c5a501d5 0x8c40fe443d84de))))) (q (q (q (q (w 0x7f6192829d078e 0x7f4118c0710465 0x10b4576843c83fb 0x2e7477d83f68467) (w 0x25cc45e8dd907f6 0x25c421e89750e22 0x2e02192c233085a 0xf1e2cd85a31e52)) (q (w 0x12942538a5f151a 0x100c5ce84cd0372 0x2a041468c2507f6 0x25ac4b788fd03da) (w 0x82407780ed01ce 0x25c401289750e22 0x8cc192843d085a 0xd4a119c1571292))) (q (q (w 0x2a12192c0ef01ce 0x14c41198717073a 0x6044a4423392e2 0x25c4119879d12e6) (w 0x2bb44a64181887a 0x1ea421e818103da 0x25d44b8842d0466 0x6064b882330f26)) (q (w 0xa1e4b882870465 0x1efc37380110d3d 0x25ba0d5c1ab070a 0xc946264025804a) (w 0x169454985710966 0x46409181aa864b 0xe7438b83250226 0xfec4b88181004a)))) (q (q (q (w 0x10b421e82871506 0x25c411987a912d6 0x3004086841e8357 0x138c05f8afd03fa) (w 0x7a40d581c90a3a 0x1e4c21e853102a2 0xe7438b82330f52 0x1e4c4ba89710302)) (q (w 0x252205fc9710466 0x28f43d141818b1e 0x944b841ab894a 0x25d431b896c83d3) (w 0x10b45a1894883fb 0x2e82119c1e9017e 0xa1e33489710f3a 0x113a1a9c4fb1169))) (q (q (w 0xa1c47e438587c2 0x48c3e8428792da 0x7b41928ca70232 0xd1c2ca8a38864b) (w 0x1e7414388fd0c86 0x10f41c281e912e2 0xc944b9842d017e 0x10f421681e9017e)) (q (w 0x236c25241e99f8e 0x1d9c34786b2850f 0x7a60f48974864b 0x229a1a3c0ed0941) (w 0x10bc4b68643117e 0x1f24253802501c6 0xf8c05f834711fa 0x133425288bd12e6))))))) (q (q (q (q (q (q (w 0x7a43c981bb088a 0x10f40f689710466 0xa1c10a4385885a 0x2164283808d08e2) (w 0xe14251893b1652 0x329c1a388fd0f92 0x129425388bd12e6 0x10b422281bb099a)) (q (w 0x10f40f68025017e 0x25c411981e90f26 0x30942b887dc8377 0x1a144b985e3194e) (w 0x169c60d82c711fa 0x5440dd89150c42 0x7b42168025017e 0x3f1c4b881e9087a))) (q (q (w 0xf601e866e817f 0x29d205fc0bf13b1 0x36120ddc0bf0b2e 0xfd440482a304b6) (w 0x1ec408b88350f6a 0x13a0f4c2b7077a 0x38fa027c8171c7e 0x2ec43fc42158f5e)) (q (w 0xf242cf89c102da 0x2e439b81310822 0x39c0768a670036 0x2fc37a832b06a2) (w 0x8ce0a585da82db 0x265a163c16d079d 0xa447f40a5814a 0x309c1c643479212)))) (q (q (q (w 0x1bd41608d13102e 0x5ca1c2c32b017e 0x5ce05f8cc5022e 0x241447c823311e5) (w 0x1bd440c853c8467 0x59c4bf438d817e 0x1e6c21c8c78873b 0x1bd43a98350877b)) (q (w 0x21405f43c9817e 0xf3e154800e810b 0x2d44d383a316fd 0x12d436088a28747) (w 0x2fc37a85850142 0x67c0168ce48143 0x1a343d285951742 0xf343758676805b))) (q (q (w 0xe542df8295004e 0x9e133855d0646 0x31fc25281a11f41 0x12920cfc14b14da) (w 0xa2c00741a185fa 0x134416e8a548517 0x28c444689a70ada 0x1cbc2d688a1110a)) (q (w 0x213216ec0bf0dea 0xbf605f83ed0cc6 0xe5645588370951 0xb1411582a90515) (w 0x192438587c9036a 0xb1628982510be6 0xb021f0c7ad1061 0x2fc37a85850d26))))) (q (q (q (q (w 0x245c002892287ef 0x8c6118865c883f 0x3c25281430841 0xa5c03580710ade) (w 0xf6c0b6406b83ee 0x50e1958e1c80e3 0xa5e33f841b16fd 0xb4e169840b1b75)) (q (w 0x102e1958a1b14c5 0x255220dc0cd017d 0xae41e440b7816e 0xf3400742b987da) (w 0x67c63f810d0dc6 0x1bd43ca419f95fa 0x1e9c66143c9817e 0xf361ef80bf0dea))) (q (q (w 0x1044100846106e5 0x118453343738656 0x101c66281770412 0x5de1f180bf0dea) (w 0x108639784b714d5 0x1f1416c82d516fd 0x10b639780bf187e 0x354400784411769)) (q (w 0x10be57e8595036a 0x13f4177832504e5 0x9ce3cb88710c92 0x203c2f888671d19) (w 0x29bc3d7825b1012 0x10440b6859f17a6 0x5b605f86f50262 0x312c6f082a11585)))) (q (q (q (w 0x96e19580bf01da 0x35cc0c987af03d1 0x2fc37a8a0d1586 0x1ebc6d441938656) (w 0xf641a842a194de 0xbbe05f86f5065a 0x312401bc03702c1 0xdc0ad432581da)) (q (w 0xcb61ce8976806f 0x2fc0b088e91b79 0x58401b8002873b 0x85453d400382b6) (w 0x74c1b64215880e 0x23a41cf861486db 0x78412d82ef064a 0xe7e05f8a0d0656))) (q (q (w 0xe7c0c9816d0055 0x2040c8402b817e 0x1fe441b81710ae6 0x32440f082db073a) (w 0x2a44664081817e 0x257c48d89791206 0x23a411381c903d6 0x1cd45e9808103d2)) (q (w 0x734062841704a6 0x864346802b0546 0x32441958a0d1586 0xb447e402b817e) (w 0xb632d821912b2 0x2fc150841117ce 0x39c07680ef01c6 0xb2040c96f0056)))))) (q (q (q (q (q (w 0x94c003883b07ea 0x3b407380810546 0x2fc01580e301de 0x9c4a4400792de) (w 0x2c4a5402792b2 0x2fc003802712b6 0x1e387897312de 0x1c013c0cd12d1)) (q (w 0x19c40cf4007817e 0x245403e814b066a 0x25cc4a48abf11fa 0x2f44b789690aba) (w 0xae05f80850786 0xac016c31912d1 0x106c4b44007800e 0x292003c0070057))) (q (q (w 0x1c295807d837e 0xadc5614007817e 0x2452040c0bf141a 0x1c1c2ca895904be) (w 0x3b447e83cd1922 0x2fc00289750102 0x31600589588153 0x5b605f80cd9292)) (q (w 0xcfc2c88475001d 0x173466f84a50db2 0x1c140a5843b14da 0x23f4463891504d2) (w 0xf7c0428d9b195e 0x144ba82af02da 0x2a455f8949017e 0x23ea003c00712de)))) (q (q (q (w 0x10ec3a440a98466 0x1f4003897282db 0x8643464007817e 0x2fc5fc8a0d12da) (w 0x3b449f88fc82e3 0x25ac05c891502e2 0x144ba895902ce 0x59e003896f017e)) (q (w 0x2fc37a86bb02e5 0x144ba81670656 0x2fa0b3c007017e 0x5c60b389490016) (w 0x2acc007848d04e1 0x44c02c8afd03ea 0x2f40ad8161122a 0x21447e859503da))) (q (q (w 0x6ca0b9cf87118e 0x57c3c883010082 0xf443ef8b29118e 0xa9c0b980e301ce) (w 0x2f448a814b1f06 0x23f44a4831903da 0x5c41dc8959010a 0x2fc0b380070e4e)) (q (w 0x2fc002897512de 0x16dc6c4400792e6 0x10605f81250c5e 0x16940f6809d0cad) (w 0x2fc003807c82cf 0x20408b87b8800f 0x78419282ef13ca 0x23f4076825b1896))))) (q (q (q (q (w 0x324413b8915127e 0x185c4ac80830656 0x2c4a4407d817e 0x2564002897500fa) (w 0xa400380bf12d2 0xf4c205407d817e 0x101c66283cd08ae 0x140f688e912ea)) (q (w 0x27c41404081817e 0x17c1978f4f0bde 0x200c40580030266 0x205c3e687c110c2) (w 0x56c0b080371036 0x2fc37a83c919ce 0x844007400383da 0x144c51e88d50456))) (q (q (w 0x1efc1a583488107 0x20c4b6851b1dba 0x29b444388c708de 0x1c8c2ca8141039e) (w 0x1bd44a488fd122a 0x2fc04285130e0e 0xc07380ef01c6 0x20429581ed05a6)) (q (w 0x6b40b64003817a 0x6d400782650d02 0x3efc2ca8afd0cd2 0x2fc4a488fd122a) (w 0x45e0b080590c7e 0x45c0718083110d 0x1c8c2ca8a6d15fa 0x252447e89151f7e)))) (q (q (q (w 0x185c04280bd0006 0x1c1c04081ed017e 0x144ba800700fa 0x18e405f4003817e) (w 0xf4c0a140038006 0x2061958a1b07be 0x299c15883fd0285 0x75c040845b08ae)) (q (w 0xcac50d81ed0dea 0x33c4c04081817e 0x2140148707068e 0x1bd44ab8804819f) (w 0x10ba08bc0bf0c8a 0x25b448a814b00aa 0x88430b894911fa 0xee404280bd022e))) (q (q (w 0x8b40f687270896 0x2fc001807d000e 0x1c0b38968800f 0x33a001c00300fa) (w 0x1f400180bf0836 0x1e014832c8007 0x58401b81190679 0xc389403782b6)) (q (w 0x92c72387708007 0xc4b940558cfe 0x2acc568800e8007 0x231c134818f0f92) (w 0xbe40fb82db03d6 0xbdc4a481cd1586 0x1cbc4ac865311fa 0x25a44b78915017e)))))))) (q (q (q (q (q (q (q (w 0x2a605488fe80fb 0xa2a03ec07d0005 0x231c0c787c90522 0x13c01a8121063e) (w 0x25bc4ac88fd122a 0x1c44de865312d2 0xc05f872f039a 0x252201ac07d01de)) (q (w 0x25a44ac89150526 0x194c01a80a900fb 0xc16e8003017e 0x1bd440c8630806b) (w 0x34f412e40a9817e 0x1072067c5a513b6 0x2a40678a55026e 0x281469a89a71462))) (q (q (w 0xd400f81bb0b4a 0x2fc001872f0dea 0xd605f8003056a 0x45e485800511fd) (w 0x13e61387af009d 0x2fa01ac0350055 0xe3201ac0351fe6 0x17bc6b9841900ce)) (q (w 0xb6c0f5855912da 0x1f1c40b81430c7e 0x1c419582d70f76 0x2fa099c0bf137a) (w 0x6540de413785b6 0x3c0a487810146 0x1aa051c0fd021a 0x15bc0cd809f051e)))) (q (q (q (w 0xc8c0fb84630146 0x2f4c1648a6e80d7 0x1ac1fd8b7f134e 0x4cc09b81eb118e) (w 0x205c1528a0d0432 0x256447e89150286 0x1cbc32986f512d2 0x26f419582d71366)) (q (w 0x2fc01380bf00e2 0x109402d875c80d7 0x474045849d18e6 0x22143ba85870ae2) (w 0x1f40ea88a10b5a 0x388c035865311fa 0xc01a872f017e 0x2fa02dc0bf004e))) (q (q (w 0xc02d8027056a 0x15b45a4405b817e 0x1d7454c849d05f2 0x28c420480a901de) (w 0xad400f809d134e 0x1be47118a050b4a 0x1ae05f86f50e5e 0x179203ec5710b11)) (q (w 0x245204fc5a3061e 0x194c4ac88fd0c16 0x28e0358975017e 0x38d43658f3d02bd) (w 0x1f452f875d1cc2 0x39c07785710ada 0x1edc687409f813e 0x16c051800281fb))))) (q (q (q (q (w 0xc02d801f006a 0x27c320803a8147 0xb0405f808103da 0x20416784271032) (w 0x2a0c6ab8521003e 0x1ac05183e303da 0x2fc37a803500b6 0xee01680358006)) (q (w 0x2a6202dc3230ac5 0x6344a440818232 0x28e4b5809f92b2 0x2562086c0bf14ea) (w 0x57c0e4896b00b6 0xfec3178e3f0072 0x4944de8411082e 0x7c202dc0bf1bb2))) (q (q (w 0x1ff404383030176 0x222c44787d5104a 0xfdc25a84cf0af2 0xeb418d804f0ea2) (w 0x57c2aa86c70a76 0xfc1c28d15008a 0x18bc16a8da90072 0xcac6ec812500b6)) (q (w 0x3bc07680e70146 0xd400186f5021a 0xc7201cc0bf0076 0x372c4de841102ba) (w 0xcac6ec81250c26 0xfe39780bf0dea 0xfc022c0a3017d 0xae418d8ac2807f)))) (q (q (q (w 0x125c1fb404f817e 0x210c44784230af2 0x110c027876d0eba 0x18bc12b8255070a) (w 0x49430984f302ba 0x2fc37a832b1bb2 0xec01c803f008a 0x1d8201cc0350006)) (q (w 0x25643d688fd0646 0x1144b58dd907f6 0xd401c803b1dda 0x14d409184828073) (w 0x126c2d7850d08f2 0x25b411c8bfe807f 0xabc17e8231066a 0x2bf43038e43118e))) (q (q (w 0x25242ae87a10d82 0x2dc44b7891511fa 0x2d2442684b515da 0x15e2022c0bf07c6) (w 0x2074431888f007e 0x13ec02283c90572 0xf8c5a4884d096a 0x1fca022c085017e)) (q (w 0xf8c0e983c50a42 0x13e07380ef017e 0x25bc4ba82251229 0x16a043c04f00b7) (w 0x1144b580871cba 0x11600180350072 0x269c0a985211c85 0xccc36085af08f2)))))) (q (q (q (q (q (w 0x12d426c86f501da 0x2fc1f18b49109a 0x16bc02388b2810f 0x89c3fa80bf0dea) (w 0xf2415c834d1e82 0x213425a84d9107e 0x21c05f83e31692 0x21e2e1823a808f)) (q (w 0x13c4ba891511fa 0x137c4a4404f81da 0x2144ba891511fa 0x25ac02782091cba) (w 0xe401a8045008e 0xbe201ac03b0006 0x9f435640398682 0x1c401c403b871a))) (q (q (w 0xec5064039858e 0xcac35d89bd15be 0x22a01dc0bf0dea 0x2e42022cc7300c6) (w 0x388c6b18c2b1476 0xbf410083a3016a 0x1cbc37a8221085a 0x13440224047817e)) (q (w 0x16b444285710ada 0x38c05440459142 0x269c02a87c9002a 0xc1c2cd85cd0b8e) (w 0x25b4162896f16a6 0x10c40fb80bf008e 0x25a448a89591292 0x25ac15a865311fa)))) (q (q (q (w 0xe401d4047817e 0xe605f8adf137a 0x25ac01c8045008d 0xee01a80030712) (w 0x2fc37a83e306a5 0xcca023ce570572 0x54c36784791cd2 0x27a027c0c30312)) (q (w 0x10605f8041008e 0x28425a86c1009d 0xf8c4e38b4709f6 0x3b405f872f0dea) (w 0x6341da83e0808f 0x3b447e804712b2 0x2fc2ec87270082 0x245400180350076))) (q (q (w 0x347c17680a28083 0x2fc01d85d90082 0x295442f803e8083 0x1ac0678a31072a) (w 0x1bd45028d350b4a 0x269c05480bf0e5e 0x16940b38039008a 0xec020896b140a)) (q (w 0x9c01cc0350006 0x12d4308403b817e 0xf8c01fc2e50f1e 0x21c31082df013e) (w 0x88432387d311fa 0xec4ba80bf0dea 0x10600180350072 0x704252808d050d))))) (q (q (q (q (w 0x1424105857f0b16 0x187404288c711fa 0x25bc5a1809f07c6 0x25d4020896d04e6) (w 0xec29580350006 0xfa001c0bf0072 0xf8c05f86f50c8e 0x1e3c6648610806b)) (q (w 0x2fc32382210dea 0x14ac06a80be8073 0xe471803b0006 0x17744ba403b93d6) (w 0x1174001403f8006 0xfe01f89488083 0xfc2d283bb1291 0x116020803b0006))) (q (q (w 0x11e0ed85a709ed 0xc0a883b10289 0x8240c280bf1c96 0xc0a887f10762) (w 0x25cc027c0bf0076 0x11405f86170052 0xd4202ac0bf004e 0x2fc37a834f01ee)) (q (w 0xf42031c00302a2 0x2fc1a388c90206 0x151c4bf8d990006 0xb6422c877703de) (w 0xf4c10a82cb059a 0xf3452787af00c6 0xec00189c10622 0x101c3b4832b0c2e)))) (q (q (q (w 0x185c3d08055008a 0x11402a8407017e 0x1ac014837880d7 0x11405f803b00aa) (w 0x2fc52e802a808b 0x1fa4405824c80ab 0xcac097806280d7 0x5445a081a680c7)) (q (w 0xd441a7801b0006 0x1c605f86f50656 0x374c21185710581 0x18bc16a80710b4e) (w 0x1ac42280631382 0x1bd41a783510036 0xec4195800302a2 0x18ba00dc03b017e))) (q (q (w 0x1ae09689c31c16 0x25d2042c04512b1 0x22e191846d0f32 0xcac2d38b4100d5) (w 0x27fc045406b8076 0xfb401d83b100d6 0xac05f801b07b6 0xeac02a8617008a)) (q (w 0x6e01f8003010a 0x27fc1fd832308c5 0xbb42d283b1134e 0xae00183ab017e) (w 0x6c022895912e6 0x6e05f80290076 0x1b43d5403f9292 0x27cc191803f020e))))))) (q (q (q (q (q (q (w 0xc0a880450036 0x6e001845d010a 0x6e00d804f12c1 0x2074432807d03f5) (w 0xff476085a30b3a 0x3bf41f181af00e2 0xc0a88a1b028a 0x256405f83b10656)) (q (w 0x26ec4ac401b8036 0xa44b9832b0036 0x23f200dc03b017e 0xc1d889750612) (w 0x2fc0148973017e 0x9c00189eb0036 0x11c48a401b817e 0x12044a488fd0736))) (q (q (w 0x25641f180bf0006 0x25cc00189eb0036 0x252201dc0bf0052 0x169c42a401b8036) (w 0x72447e803f922a 0xeac1848a1701a6 0x27ac4ba83230006 0x25cc001803b0036)) (q (w 0x2fc01380bf0052 0xee64c89488037 0xc4f5801b12b2 0x11605f802912e6) (w 0x6c4f5802b1291 0xa44b98003008a 0xe6c47e402b817e 0x256405e83f9122a)))) (q (q (q (w 0x27ac00180bf0dea 0xae001802b0036 0xfec525811511f9 0x27ac00183231bbe) (w 0x25cc001801b0056 0x6e4b480bf0052 0x6c015c5470005 0x11631c89728037)) (q (w 0x256a023c0bf0056 0xac001815102ee 0x15664c8958809f 0x3a027c047009e) (w 0x3cc0648f990066 0x8644978481022e 0x299c20f88c912f2 0x824202879117be))) (q (q (w 0x256c2a4831307c6 0xac00181510dea 0xce00d80bf0512 0x34413d8e590a71) (w 0x21842d18d790c5e 0x3b0403880f7043e 0xf8c104862d0902 0xa2400181510626)) (q (w 0x6c37a832b1816 0x13c0198959017e 0x1c9c023801b04f2 0x28ac03e4033817e) (w 0x26fc5358e690086 0x10040c486cf065e 0x16945a4884d1462 0x2f4502872f1bbe))))) (q (q (q (q (w 0x6c00181510dea 0x2522021c3e3017e 0xce00189eb0066 0x54437a83731031) (w 0x53a027c0bf0006 0xdbc08f853b13b6 0x205c4008a9901ae 0x377c2d2804f1316)) (q (w 0x302c1448adf1496 0x1ae05f801b0656 0x31bc3fa81d91f09 0x1b1c4008e971462) (w 0x47c29b898b05fe 0x32c2d384150c5e 0x1bd414489c3025a 0xe62036c0bf0036))) (q (q (w 0x27fc48a88fd0206 0x1b403589750006 0x192035c44b0082 0x29bc33282cf03ca) (w 0x140c3e182ff114a 0x92407480f10582 0x4f452b8575012e 0xa24001815100d6)) (q (w 0x1bd419580411816 0xc4f580bf0036 0xce4a480470066 0x1962b787870949) (w 0x141c33584731f21 0x231a035c0db0b26 0x27ac02383e30f22 0x25ba036c01b0006)))) (q (q (q (w 0x31cc265830f10e2 0x76c49984ab184a 0xf8c3c8802b17ba 0xcc1b4804312ea) (w 0x1aa038c01b0082 0x25d40388915088a 0x10401983690086 0x287418540438006)) (q (w 0x140413684e709d6 0x1a244388de31d46 0x27ac021804680d7 0x25b2021c00300da) (w 0x10c020801b006a 0x86a01ac8fd008e 0x1fd452a84210c46 0x7643ba858704ba))) (q (q (w 0x16945188d35140a 0x104397801b0dea 0x2cc48a4043817e 0x1b743cc89750086) (w 0x25644638397040e 0x11c01a80030066 0x242021c00313d6 0xc9c3cc89750b4a)) (q (w 0xcc4ac83970dba 0xc102804113d6 0x23f401a80470086 0x1bd41fc8972806b) (w 0x2fc02080350052 0x233c18780168087 0x3abc2cd85650bc2 0x1e6421982e90f06)))))) (q (q (q (q (q (w 0x25d439689590e3a 0x292c178803901fa 0x11c1f78575012e 0xd400d80330006) (w 0x27ac02180bf0082 0xac31c40178006 0x108414f4033817e 0x18cc122847b0996)) (q (w 0x26cc60b89490e42 0x17cc322863f0056 0x19ec50285a516a6 0xcc4b980411a6a) (w 0xd600d80bf002e 0x37cc265856b0011 0x13c4ac8f41053e 0xac4a4867d0512))) (q (q (w 0x34d45a986450c7e 0x1bd42d28a31140a 0xd448a81030e5e 0x25cc0208a4b11fa) (w 0x6c00b86470066 0x18ca004c003017e 0x24390813b06ae 0xfec01a891503e6)) (q (w 0x292c4d3867b11fa 0xac3b485a51a6a 0x25cc02085d90c7e 0xc5a985f30066) (w 0x2600b801b017e 0x1ac4a480630c5d 0x1e4447e88c7040a 0x256412383e30902)))) (q (q (q (w 0x244ba81631bc6 0x25cc020802b16a6 0x6c05f80170066 0x2fc00b88ad0006) (w 0xe00189eb0036 0x264eb85470089 0x28f41568003081d 0xd0c128868705ce)) (q (w 0xc296871f0be6 0x46c02582fa802f 0x6e001814b1346 0xae2c5817d08d1) (w 0x238a017c7a5005d 0xbc4ac40338012 0x1b8c63f88fd07ca 0x19a42ac8c9712d6))) (q (q (w 0x9c01982370a86 0xd600189730052 0x18640b780ff001d 0xc19b838f029a) (w 0x18e401a89490073 0x182447e403592e6 0x1c9c22583e5076e 0x1502020c00306d2)) (q (w 0x117c2e6821109b6 0x1b6c3718e870256 0x1e9444187430d86 0x2e448a804112b2) (w 0x150c334897512d6 0x10600180050a26 0x144c23b822b079d 0x2402080328087))))) (q (q (q (q (w 0x85a020c03512e6 0x3841708bf10182 0x1a9c007807904ea 0x214c183804d00a6) (w 0x1c8c28984770456 0xcdc0b6843b0296 0x1d6458340458006 0xb842f6817b09c2)) (q (w 0x9d431481c70556 0x84427a847b1486 0x3a1c2f386a10b9a 0x14cc443856b0b02) (w 0x10ec0b68247008a 0x1c8c289852d09d2 0x52c3348b53066e 0xd6432540458006))) (q (q (w 0x149407d8765047a 0x24540a580450a4e 0x3340058049017a 0xa4013852d0cd2) (w 0x150c4a4896f12d6 0xd402080091356 0x25cc31c800312e6 0xbe001802e8013)) (q (w 0x1514004c00912e1 0x1060708042806b 0x2564021c18112d5 0xf42b483a5008b) (w 0xc2a5879d0caa 0x2401a89690066 0x6a44ba400992e6 0x1cf2004c9730012)))) (q (q (q (w 0x326400440358006 0x238c22e89eb12b2 0x3c05682ac807b 0x274c11f83a9038a) (w 0x1504274869b0db6 0x166c23d81130652 0x269c370837706e2 0x7dc08780090a26)) (q (w 0x11e001824f01c2 0x8ac007853f015d 0x10d40da8083002a 0xfec20b89270ad6) (w 0x15bc070817f0012 0x238a00ac003021e 0xaa025c003011e 0xae00187ad021e))) (q (q (w 0x1362e085bb0341 0xd7201ec04b0079 0xc1aa83a7046e 0x201c0288d18809f) (w 0x272401a800f00d2 0x7cc1aa861b00de 0x1ce2028c0030372 0x3bec7a0838b08f6)) (q (w 0x214443883431d46 0xf9c1eb83fb0806 0x39540f78b5301ea 0x14446381290f22) (w 0xfe447e81b90a56 0x256472589150de2 0xc2fb8009011e 0xf4027802712ea))))))))) (q (q (q (q (q (q (q (q (w 0xf6471897113d6 0x1dc27a81ff0045 0xa7447e8261144e 0x90425f8295062a) (w 0x54400483a10646 0xc11b85590a52 0x7b422a80928047 0x8c4ac84071b76)) (q (w 0x26cc4b789151c46 0x9c4b580170e5e 0x24378836912d2 0xcec07f8362802f) (w 0x14e1d08240809f 0x11543f580931b75 0x1cbc378840703da 0x14e001805280c7))) (q (q (w 0x154a00bc0170079 0x25ac09286f101d6 0x1b5c36440698012 0xc11b852d0912) (w 0x38f45f68d95048e 0x57c00980e300b2 0x1bc40f683f9189a 0xf400b81250012)) (q (w 0x2452035c9590006 0x25d40b1801f0046 0x14ac004836900d6 0x5e01e801700d2) (w 0x36241ba80e30e55 0xa7414a8059048e 0x8dc29685590646 0x8e00183a1024a)))) (q (q (q (w 0xdf200bc01712d5 0xe2400b40698dd6 0xddc311896e80d7 0x101c43c8259141e) (w 0x36f2036c1250e5e 0x38f43df881b1326 0x4c146859901ca 0x23f40ef8d2102be)) (q (w 0x3e40368975010e 0x1d1c2ac802312b2 0x8e004812506d2 0x1be0e984050edd) (w 0x5c01e802300d5 0x27e4071835c802f 0x1d7c47e88c703ba 0x25643cd83a100a6))) (q (q (w 0x13a011c00312ea 0x5c4b8404f8006 0xf044ed8682802f 0x9c4b78e091fee) (w 0x1ae04d89f716a6 0x3fdc1e083af191d 0x185c4fb80270e5e 0xb2035c00900d6)) (q (w 0xf400b806b03da 0x360426a8eb880d7 0x217c54c850f1b2a 0x27dc40b8071824a) (w 0x16641468013117e 0x25ba03bc009024a 0x25d4377806d0c92 0x25ac48a88fd010e))))) (q (q (q (q (w 0x77c0e981ed0012 0x5c01e806b00ee 0x7dc00a804680d7 0xaec256827e802b) (w 0x15d45138bdb1be6 0x1fbc00a88fd008f 0x1ecc2a1891512d6 0x17dc5a9896f049e)) (q (w 0x2439789590de2 0x2454020843480db 0xb447e80b90f92 0x106001802712d2) (w 0x1cbc37887ef008d 0x1b412880410632 0x244b480270bee 0x540f088fc808f))) (q (q (w 0x1ecc2a1891512d6 0x25645a9896f049e 0x1040f08318802b 0x9c023801504a2) (w 0x1ac00b803d12d2 0x1060c18d88802b 0x2ac1df4047824a 0x16459481c3024e)) (q (w 0xac47e80410f5a 0x25ac4e98203009a 0x25bc48a85530686 0x2409286f112b2) (w 0x10600182ed0dde 0x5a026c5771be5 0xf400a806b0082 0x203466b8d968083)))) (q (q (q (w 0x2d4c4b7824f1c1a 0x25d44ac81630f32 0x1ac00b81250a56 0x56020803d002a) (w 0x25c200bc00314e1 0xd541c84015802a 0xc296894911c6 0x1060018198807b)) (q (w 0x252201ec0150079 0x1044714015802a 0x25641fd83ca80d7 0x24540a381970702) (w 0x38c4b488fd1dee 0xe41328619021e 0x14b4027800f0012 0x8dc19b838f02de))) (q (q (w 0xfcc46340398006 0x2f448a801b1c46 0x9c01689590e5e 0x268c004896912de) (w 0x54001810f027e 0x25641fc802c8037 0x24378800b11fa 0x1752005c0150036)) (q (w 0x176401e800b0a56 0x19403d80568037 0xc8413580ad091e 0x43c0ce8175055a) (w 0xc0a381f90b16 0x2bf40fc810b001e 0x5442968d1f122a 0xcdc274852b1346)))))) (q (q (q (q (q (w 0xb6001858b021e 0x166c72e80130619 0x1e5c76589150c42 0x25ac016897509be) (w 0xcdc274817f02a2 0xc02488bf021e 0xf400a80390036 0x5409f89590016)) (q (w 0xfe447e401b8006 0x13e004802d8de2 0x15e72e83c50855 0x1d9c1df8e6b122a) (w 0xbd4463817912ea 0x2c540f18bb707f6 0x23f45c1896b0796 0x13c4fb88bf0e8e))) (q (q (w 0xc01c80490012 0xf400a801b018a 0x43c274400b8016 0x2c4b840158006) (w 0x6e4b485450017 0x2c32a80690029 0x1b8c0d540158006 0x5432c8c7711a6)) (q (w 0xc00587930372 0xe6609800a802b 0x2c01885f703f9 0xe400d80430006) (w 0x383201ec00b0a96 0x152c021404f824a 0x19600d800b0072 0x93c0928b9d06ed)))) (q (q (q (w 0x129c1e38d4a80d3 0x15d426685c9094a 0x13c47e83fb0806 0x30941468069002a) (w 0x1c440048fc503da 0x19401c89750f26 0x94005801b007a 0x2a00ac9490016)) (q (w 0x193200ac01504de 0x16940828003021e 0x25a402485f703fa 0x2c00a83930a8a) (w 0x9bc001852d0012 0x3f1400540098016 0x1cc38440098012 0x79c34b400b801e))) (q (q (w 0xc0fa8806802b 0xe600183628037 0x43a01ec00306c1 0xc088404f8006) (w 0x1b6001852280cb 0xce203bc003066d 0xc2ad40798006 0x20e001856680f7)) (q (w 0x2a52042c00301c1 0xc40a408b8006 0x2460018412811b 0x2fa2049c0030ba1) (w 0xc5f640978006 0x8600180208143 0x1812054c0030bbd 0xc21440ab8006))))) (q (q (q (q (w 0x2be001861a815b 0x19d2059c003098d 0xc32640b58006 0x2fe00182288177) (w 0x1aa2060c0030bd5 0xc29940c38006 0x3260018392818b 0x1b4a065c00306a9)) (q (w 0xc01840cd8006 0x23e001808e8063 0xe82067c003074d 0xc1b540d18006) (w 0x356001823481a7 0xe3a024c0030091 0xc11740d78006 0x38600186a481b7))) (q (q (w 0xd9a073c0030201 0xc34d40e98006 0x3b600185a081d7 0x42a077c0030299) (w 0xc14d40f18006 0x3ce06883ea8007 0x25ca03cc0790559 0x2f446c40f58e26)) (q (w 0x245a07bc54711c2 0x3de07b895b017a 0x3de07b820f12ed 0x244a05ec0bd1229) (w 0x3dc05e89470172 0x2f421b895c817b 0xd944b440bd81ee 0x84031897281ef)))) (q (q (q (w 0x244b640fb8012 0x56462d85e681fb 0x187c07e86f30bfe 0x34a07fc1ed0786) (w 0x3efc4dc82a9090a 0x166c33d80ff0c7e 0x4c40aa87eb048e 0xacc04b87371b0a)) (q (w 0x21fc22b8c091476 0x101c28981ed0042 0x214062800908de 0x27f2042c74702fe) (w 0x4845d8881f0362 0xf542f488170f76 0x21fc22b8c090566 0x21447e80c5880e))) (q (q (w 0x240f6802101f6 0x2f407b89711292 0x1f0c00c8832810b 0x21b4435881f0fc6) (w 0x240f680210a22 0x3a342f788108033 0x55409887ef0032 0xacc04b87371b0a)) (q (w 0x2f4c6048a3b0242 0x36ec06283b308ae 0x25e420386f300c6 0x7b4042894b12fa) (w 0x2f407b81a50042 0x664b589590012 0x1b405a80ad001d 0x3bc06080ba80c7))))))) (q (q (q (q (q (q (w 0x1b4035802101ae 0x35401c406b8012 0x6201cc06d00ca 0x664b5896900d6) (w 0x382035c1f71949 0x274a042c3230f4a 0xbe017808501b6 0x34403b80ef00c5)) (q (w 0x252405c8914810b 0xc8c0354097810a 0xbc4b9406b81b6 0xbe00c804b012e) (w 0x23f4068806b00a5 0x15744b74053812e 0x1dcc33d867f0d6e 0x12b468087f50646))) (q (q (w 0xf7432f8a2709ea 0x37cc2cf85a907e2 0x78439785e31692 0x21402989490aea) (w 0x25ac00c804b005e 0x64010804a805f 0x25a44b5802f0012 0x5a400cc51f12e2)) (q (w 0x1e4054402f92e6 0x14e2ae826301d2 0x15601780550031 0x6452e89d711d9) (w 0x1e603b80a880d7 0x25e06780859292 0x32c04b80bb11f1 0x33c2d28dc700da)))) (q (q (q (w 0x64035895911c6 0x3fbc00c405580aa 0x304c02ac05502a2 0x641b4804480d7) (w 0x153c6da404580d6 0x10a035c0310a62 0x25cc36289590e2e 0x11403580190062)) (q (w 0xc4042406b80aa 0x25e6e388fc810b 0x644ac85a5010a 0x116022806b00aa) (w 0x28c450289f70315 0x1562d286f10e5e 0x6402a80490075 0xbc022895913b2))) (q (q (w 0x15602a801880d7 0x2162d280b10bc5 0x22fc29d80110101 0x2b8406e84d7001e) (w 0x284469a8085132a 0x32644a9807703da 0x247c39785a5131e 0x247c40b8afd0012)) (q (w 0x377c1fd840d0802 0x241c64c89531422 0x1cbc2d2898f1b8e 0x7b402a893d0012) (w 0x1ac4ac80190b4a 0x304c008c02f008a 0x641b48042805f 0x1dc380803c8087))))) (q (q (q (q (w 0x90c04140558192 0x15403285251b16 0x25cc004879d1292 0x44022802f0086) (w 0x169404b402f92b2 0xec03b80c90152 0x256401780110032 0x640478fee8023)) (q (w 0xb0c07540198022 0x4404c8018805f 0x283c74083308023 0x6609284070d32) (w 0xd6c368850d1725 0xee3df808d0446 0x143c6c084d50905 0x13ba021c8bf0232))) (q (q (w 0x444b54017802e 0x26c00980708023 0x11240704045824a 0x1962a1801080ab) (w 0x1ae4ac80f31229 0xba032c06512d1 0x68c04989d30dda 0x80c2c5804f0056)) (q (w 0xbcc3d5402b8012 0x1240af845900b2 0xe0c1fd83870226 0x1dc06b872104ce) (w 0x2062a68010805f 0x14ac4888b71016d 0x20604088e28107 0x2904198862317c5)))) (q (q (q (w 0x3f40418699080e 0x251a041c06510ba 0xa44904085862e 0x1940428d1f0106) (w 0x2942ae82588107 0x36841bb8be30c46 0x14ac05b8125080e 0x3f400c8064810b)) (q (w 0x21404bc9490033 0x3444ac80d700ca 0x864053409b8102 0x1ec42b81610153) (w 0x12437989410362 0xdc18240ad8c82 0x204c40d8821180e 0x115c22d84010dfa))) (q (q (w 0x2b407e86f300ca 0x124313851b0bde 0x201bc0fd0c82 0xbc052803700f2) (w 0x194295806d010a 0x27404686d08003 0x1fd46d288170a1a 0x17bc258883f09b2)) (q (w 0xf043978a110032 0x25bc07e86f300ca 0x404b8049005e 0x176400389728003) (w 0x34043a540078a56 0xde07e83450fea 0x16d414b8c170fe9 0x136424880371222)))))) (q (q (q (q (q (w 0x11e439785ef0962 0x119201bc06501fa 0x1574514808587f6 0x443d682ed123a) (w 0x1574141408d8646 0x23448889511b3e 0x19442e8747006e 0xc8c00887ad00aa)) (q (w 0x23600487690106 0x19e433d808516fd 0xc8c02a808d0c7e 0x443b480830f5a) (w 0x47202ac0090e8e 0x20e2da85b1182e 0x44041818d1225 0x12c426c849100ca))) (q (q (w 0x19407e872f0bde 0x305c49e81b68107 0x1942da8d9f1466 0x244c3d680ec810b) (w 0x2143658490811b 0x20c04680859bb6 0x20e07e80650022 0x6342da86cd12c1)) (q (w 0x1540418641011a 0x407e80650022 0x20e04f801080ab 0x1b402a83eb12b1) (w 0x26c00380010022 0x25c404080650022 0x1e52e80648003 0x13646d2809d0075)))) (q (q (q (w 0x1bcc32385ef0962 0x205c032872f01fa 0x2edc0bc403b9036 0x2a6202ac8bf07d2) (w 0x33ac4318043002e 0x5e45f881d102e 0x3fdc1e080550076 0x1cbc5088049117e)) (q (w 0x6403280fd0c8e 0x1c04080191292 0xac4ac40198002 0x238c04789588077) (w 0x136330804c8087 0x90a021c0190085 0x15607880eb0586 0x2442040cb371229))) (q (q (w 0x217401b8081010a 0xde03280fd0c8e 0xdc008803b11f5 0xec01588fc8077) (w 0x15f2015c0370022 0x18403888690b66 0xac023804d00ba 0x19407e812508f2)) (q (w 0xae00885d90146 0xae01583690105 0x13c03680550345 0xac02140378012) (w 0x25c40008019000e 0x24c37680368003 0x1e004820d0b16 0x6008854b0001))))) (q (q (q (q (w 0x32403b80ab00c5 0x47318d5c8023 0xae00080268033 0x24463b8e870fb1) (w 0x297401540378f1a 0xac4b8403b92e2 0x1fd406f8ad68087 0x3932023c56d00fa)) (q (w 0x214402385e301b2 0x17bc146862713e2 0x11e0f786410dee 0xa140b580891391) (w 0x39c02388c700ea 0x254725891503e6 0x238c4ba80cf0a9a 0x10c07e804f0076))) (q (q (w 0xbac04a404d8002 0xec026802d009f 0x153404a404d9292 0x1f2c03e852e80ab) (w 0x4c02380670f9e 0x7b44f8862702be 0x11fc09286f70bde 0x21c4b540478c82)) (q (w 0x1bc023891512ea 0x10aa023c00102fe 0x3484229828d0dfa 0x17bc1f481df162a) (w 0x11c47e86410dee 0x1344a4812508fe 0xee02180fd0076 0x7cc081803506bd)))) (q (q (q (w 0x10e2d18c0e806b 0x1bdc1ff86630ead 0x1bdc262857507d2 0xee01d8970808f) (w 0x304007808b160d 0x238c06580ba801f 0xec026c0d700da 0x56c071803c80bb)) (q (w 0x44ba403d8226 0x1c74036800e80c3 0x99401e8386801f 0xe4030871d001e) (w 0x1dc30b85f500da 0x17401d804901ae 0x36c03d403b8012 0x3c1328383146a))) (q (q (w 0x35c03b806d0072 0x1a741ba400f8e3a 0x30c06683290d46 0x1cc06a80390016) (w 0x4e409a84470226 0x247407380351392 0x2452005c0cb019e 0x33c0298165006a)) (q (w 0xac725803b0016 0x238c02a88fd00c2 0xfe4027400b9292 0xa44b9800b1736) (w 0x15ea005c0090056 0x143c6c08d9509aa 0x4c3b789290142 0x4940f68c4d02be)))))))) (q (q (q (q (q (w 0x1b3c1bd8c32806b 0x3944948da906ea 0x34840af85990026 0xb8c29d403983be) (w 0x157414c859b1b2e 0x402d403d824a 0xec01a896b00de 0x49401c800b0056)) (q (w 0x2524005802b0076 0x3c4cc400b92e2 0xbc00480010bea 0x2e005803b009a) (w 0x1c04018865100c1 0x200c05f400b8016 0x27e40098869003a 0x4940f588510086))) (q (q (w 0x2c4ac401d8bde 0x3efc00e896e8057 0x7c612803d10f6 0x724025896d1292) (w 0x3443cc8bc712e6 0x25a40148b9b0056 0x25c40048061000a 0x8c42c80a8803b)) (q (w 0x17c49480e50f86 0x25bc47e88c71dee 0x3da4035815f1f7e 0x4240e4820d0426) (w 0x12c4b5896d1292 0xac0688799178e 0x25a40148b9b003a 0x40058061000a)))) (q (q (q (w 0x3a005c9710012 0x18400580030bea 0xe01580990012 0x2e4b4800512e1) (w 0x3e001812912b1 0x231c72580511229 0xc323800f12b2 0x238c07e800b13b2)) (q (w 0x3e01689588017 0x276200ac4030029 0xcc0058095001e 0x2524025809500c2) (w 0xbac47180411826 0xc1808dea8017 0xb4403f82bc801f 0x31c331821d07e2))) (q (q (w 0xdfc69d8d20803b 0x191c3138018803f 0x9f405340198006 0x216400186470032) (w 0x189c409881d1152 0xbd41b640198de6 0x1ba41e28019002e 0x5e001800b13ee)) (q (w 0x54439380050aa1 0x61a00cc0610016 0x240018021006e 0x6c6678d188047) (w 0x160a00dc1f5015e 0x240018021024a 0x6e0dc801a8053 0x2e0c2ba8015008d))))) (q (q (q (q (w 0xa402c801b11fa 0x8c4b98c2500d2 0x2d2c007847d118e 0x25b43218949049e) (w 0x2c137802103da 0x644b8802512d6 0x3e004800300c2 0xfa00ac0c900f1)) (q (w 0x5400888fd088a 0x84007856112e6 0x644b8826f03da 0xc030800b12d6) (w 0x191c00b400f8012 0x2448180118006 0x2c5417a8056802b 0x2c4fb88bf002a))) (q (q (w 0x5fc00840158006 0x77c00f4011802a 0x3e4092808711fa 0x25240028639004e) (w 0x2c0ab80010006 0x72002c00f00c2 0x16415f8509064e 0x340228013118e)) (q (w 0x4944b681cb03a2 0x25ba006c0090006 0x10e446b867b0c76 0xc4b685c3077a) (w 0x84c46340138012 0x4c48a81d1001a 0x9c45688fd024a 0x256407a8971000e)))) (q (q (w 0x2c4a4800504de 0xc00785d900c2 0x231a002c0010012 0x1d9c0f183bf1cd6) (w 0x245426f844511fa 0x9c05180490022 0x152c059897112e6 0x17644b6800506d2)) (w 0x240018061001e 0x2 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h36 h42 h56 h59 h64 h81 h94 h100 h108 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u106 := (R (R (R Z4103 u36 36) u42 42) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u120 := (R (R (R Z4110 u36 36) u56 56) u100 100)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2728312 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3489,(R u1 Z3 1),(R u1 Z3 1)⟩,Z812,Z1557,(R Z2563 u178 178)⟩,⟨⟨Z262,Z3704,Z262,Z262⟩,Z1001,(R (R Z1787 u33 33) u36 36),Z2826⟩,⟨⟨Z497,Z3952,Z497,Z497⟩,Z1199,(R u120 Z2047 120),(R u121 (R u106 Z2975 106) 121)⟩,⟨⟨Z681,Z4132,Z681,Z681⟩,Z1388,(R u106 Z2361 106),Z3259⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3546,(R Z61 u130 130),(R Z61 u130 130)⟩,Z898,Z1576,Z2610⟩,⟨⟨(R Z326 u5 5),Z3814,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u21 Z1046 21),(R u101 Z1891 101),(R u120 Z2889 120)⟩,⟨⟨Z520,Z3979,Z520,Z520⟩,Z1225,(R u108 (R u106 Z2145 106) 108),(R u121 Z3040 121)⟩,⟨(R Z722 u94 94),Z1431,Z2386,Z3303⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3606,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z930 u81 81),Z1596,Z2649⟩,⟨⟨Z402,Z3900,Z402,Z402⟩,(R u85 Z1106 85),(R u101 Z1937 101),(R u57 Z2917 57)⟩,⟨⟨Z550,Z4047,Z550,Z550⟩,(R Z1282 u81 81),Z2222,(R u121 Z3143 121)⟩,⟨Z773,(R u21 Z1455 21),Z2417,Z3326⟩⟩,⟨⟨⟨Z155,Z3649,Z155,Z155⟩,Z968,Z1642,Z2770⟩,⟨⟨Z455,Z3925,Z455,Z455⟩,(R u85 Z1156 85),(R u101 Z1985 101),(R u121 Z2938 121)⟩,⟨⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z4072,(R (R (R Z591 u28 28) u44 44) u140 140),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,(R Z1337 u94 94),(R u101 Z2304 101),(R Z3207 u94 94)⟩,⟨Z790,Z1512,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3500,(R u65 Z19 65),(R u65 Z19 65)⟩,Z817,Z1561,Z2586⟩,⟨⟨Z284,Z3745,Z284,Z284⟩,(R (R Z1014 u28 28) u148 148),Z1809,(R u120 Z2837 120)⟩,⟨⟨(R u106 Z501 106),Z3959,(R u106 Z501 106),(R u106 Z501 106)⟩,Z1213,(R u120 Z2057 120),(R u121 Z2979 121)⟩,⟨⟨Z688,Z4139,Z688,Z688⟩,Z1392,(R u106 Z2367 106),Z3263⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3551,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z904 u17 17),Z1580,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z334,Z3820,Z334,Z334⟩,(R u85 Z1062 85),(R u37 Z1906 37),(R u120 Z2898 120)⟩,⟨⟨Z528,Z4019,Z528,Z528⟩,Z1235,(R u106 Z2168 106),(R u108 Z3097 108)⟩,⟨Z743,Z1435,Z2390,(R u120 Z3307 120)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3611,(R u65 Z117 65),(R u65 Z117 65)⟩,Z941,Z1605,(R u120 Z2674 120)⟩,⟨⟨Z406,Z3908,Z406,Z406⟩,(R Z1128 u94 94),Z1957,(R u57 Z2925 57)⟩,⟨⟨Z556,(R (R Z4053 u36 36) u100 100),Z556,Z556⟩,Z1296,(R u108 Z2259 108),Z3166⟩,⟨Z777,(R Z1470 u157 157),Z2424,Z3352⟩⟩,⟨⟨⟨Z172,Z3665,Z172,Z172⟩,Z972,(R Z1656 u94 94),(R u120 Z2790 120)⟩,⟨⟨Z465,Z3932,Z465,Z465⟩,(R u85 Z1167 85),(R u101 Z1996 101),(R u121 Z2942 121)⟩,⟨⟨(R u108 Z610 108),(R (R Z4104 u36 36) u100 100),(R u108 Z610 108),(R u108 Z610 108)⟩,Z1341,Z2325,Z3211⟩,⟨Z794,Z1516,(R u108 Z2479 108),Z3415⟩⟩⟩,⟨⟨⟨⟨Z35,Z3506,Z35,Z35⟩,Z822,Z1566,Z2591⟩,⟨⟨Z291,Z3750,Z291,Z291⟩,Z1029,(R (R Z1813 u97 97) u100 100),(R u120 Z2841 120)⟩,⟨⟨(R u106 Z505 106),Z3965,(R u106 Z505 106),(R u106 Z505 106)⟩,(R u120 Z1217 120),(R (R Z2086 u33 33) u42 42),(R u121 Z3026 121)⟩,⟨⟨(R Z693 u142 142),Z4146,(R Z693 u142 142),(R Z693 u142 142)⟩,Z1423,(R u106 Z2372 106),Z3294⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3559,(R u65 Z71 65),(R u65 Z71 65)⟩,Z921,Z1585,Z2639⟩,⟨⟨Z346,Z3825,Z346,Z346⟩,(R u21 Z1077 21),(R u37 Z1910 37),(R u120 Z2903 120)⟩,⟨⟨Z533,Z4027,Z533,Z533⟩,(R u57 Z1248 57),Z2185,(R u57 Z3111 57)⟩,⟨(R Z748 u143 143),Z1441,Z2395,Z3317⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3633,(R u65 Z128 65),(R u65 Z128 65)⟩,Z946,Z1614,(R u120 Z2680 120)⟩,⟨⟨(R u1 Z415 1),Z3915,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u21 Z1132 21),(R u37 Z1961 37),(R (R (R u57 Z2929 57) u59 59) u185 185)⟩,⟨⟨Z565,Z4058,Z565,Z565⟩,(R (R Z1311 u28 28) u154 154),(R u108 (R Z2274 u100 100) 108),(R (R Z3180 u64 64) u190 190)⟩,⟨Z782,(R Z1496 u94 94),Z2428,Z3372⟩⟩,⟨⟨⟨Z179,Z3689,Z179,Z179⟩,Z982,(R (R (R Z1734 u33 33) u36 36) u42 42),(R u120 Z2794 120)⟩,⟨⟨Z476,Z3939,Z476,Z476⟩,Z1180,(R u101 Z2000 101),(R u57 Z2947 57)⟩,⟨⟨(R Z644 u5 5),(R (R Z4111 u36 36) u100 100),(R Z644 u5 5),(R Z644 u5 5)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2343,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z801,Z1520,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3424⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3522,(R u1 Z40 1),(R u1 Z40 1)⟩,Z883,Z1572,Z2600⟩,⟨⟨Z300,Z3767,Z300,Z300⟩,Z1039,(R u37 Z1875 37),Z2851⟩,⟨⟨Z516,Z3972,Z516,Z516⟩,(R u120 Z1221 120),(R u121 Z2102 121),(R u121 Z3036 121)⟩,⟨⟨(R Z718 u94 94),Z4153,(R Z718 u94 94),(R Z718 u94 94)⟩,Z1427,Z2379,(R u120 Z3299 120)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3601,(R u1 Z91 1),(R u1 Z91 1)⟩,Z925,Z1589,Z2644⟩,⟨⟨(R Z375 u136 136),Z3871,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u21 Z1083 21),(R u101 Z1932 101),(R u120 Z2909 120)⟩,⟨⟨Z543,(R (R Z4038 u36 36) u100 100),Z543,Z543⟩,(R u121 Z1268 121),(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z3129 u53 53)⟩,⟨Z761,Z1446,Z2411,Z3322⟩⟩,⟨⟨⟨Z141,Z3641,Z141,Z141⟩,(R Z957 u17 17),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2688⟩,⟨⟨(R Z429 u137 137),Z3919,(R Z429 u137 137),(R Z429 u137 137)⟩,(R u21 Z1142 21),(R u37 Z1971 37),(R u121 Z2934 121)⟩,⟨⟨Z576,(R (R Z4067 u36 36) u100 100),Z576,Z576⟩,Z1328,(R u37 Z2285 37),Z3187⟩,⟨Z786,Z1506,Z2435,Z3382⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3694,(R Z191 u100 100),(R Z191 u100 100)⟩,Z989,(R (R Z1761 u97 97) u100 100),(R Z2804 u117 117)⟩,⟨⟨(R u106 Z489 106),Z3945,(R u106 Z489 106),(R u106 Z489 106)⟩,Z1190,Z2026,(R u57 Z2953 57)⟩,⟨⟨Z660,Z4125,Z660,Z660⟩,Z1369,(R Z2351 u42 42),Z3239⟩,⟨Z807,Z1526,Z2542,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3491,(R u1 Z5 1),(R u1 Z5 1)⟩,Z813,Z1558,(R Z2565 u178 178)⟩,⟨⟨(R Z270 u5 5),Z3706,(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R Z1010 u28 28) u148 148),(R (R Z1788 u33 33) u36 36),(R (R Z2827 u53 53) u56 56)⟩,⟨⟨(R u106 Z498 106),Z3953,(R u106 Z498 106),(R u106 Z498 106)⟩,(R Z1204 u56 56),(R u120 Z2051 120),(R u121 Z2976 121)⟩,⟨⟨Z683,Z4133,Z683,Z683⟩,Z1389,(R u106 Z2362 106),Z3260⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3547,(R u65 Z62 65),(R u65 Z62 65)⟩,Z899,Z1577,Z2613⟩,⟨⟨Z331,Z3816,Z331,Z331⟩,(R u21 Z1050 21),(R u101 Z1895 101),(R u120 Z2892 120)⟩,⟨⟨Z521,Z3980,Z521,Z521⟩,(R u120 Z1226 120),(R u108 (R u106 Z2154 106) 108),(R u121 Z3041 121)⟩,⟨(R Z723 u94 94),Z1432,Z2387,(R u120 Z3304 120)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3608,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z932 u81 81),Z1597,Z2651⟩,⟨⟨Z403,Z3902,Z403,Z403⟩,(R u85 Z1108 85),(R u101 Z1938 101),(R u57 Z2918 57)⟩,⟨⟨Z551,Z4048,Z551,Z551⟩,Z1288,(R u108 (R u106 Z2250 106) 108),(R u121 Z3144 121)⟩,⟨Z774,(R u21 Z1456 21),Z2418,Z3327⟩⟩,⟨⟨⟨Z158,Z3651,Z158,Z158⟩,Z969,(R Z1653 u94 94),Z2771⟩,⟨⟨Z459,(R (R Z3928 u36 36) u100 100),Z459,Z459⟩,(R u85 Z1157 85),(R u101 Z1986 101),(R u121 Z2939 121)⟩,⟨⟨(R u108 Z598 108),Z4076,(R u108 Z598 108),(R u108 Z598 108)⟩,Z1338,(R u101 Z2311 101),(R Z3208 u94 94)⟩,⟨Z791,Z1513,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3501,(R u65 Z21 65),(R u65 Z21 65)⟩,Z818,Z1562,Z2588⟩,⟨⟨Z287,Z3746,Z287,Z287⟩,(R (R Z1015 u28 28) u148 148),Z1810,(R u120 Z2838 120)⟩,⟨⟨Z502,Z3960,Z502,Z502⟩,Z1214,(R Z2059 u100 100),(R u121 (R u106 Z2980 106) 121)⟩,⟨⟨Z689,Z4140,Z689,Z689⟩,Z1393,(R u106 Z2368 106),Z3291⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3553,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z906 u17 17),Z1582,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z335,Z3821,Z335,Z335⟩,(R u85 Z1066 85),(R u37 Z1907 37),(R u120 Z2900 120)⟩,⟨⟨Z530,(R (R Z4022 u36 36) u100 100),Z530,Z530⟩,(R u57 Z1239 57),Z2170,Z3100⟩,⟨(R Z745 u143 143),Z1437,Z2391,(R u120 Z3308 120)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3612,(R u65 Z118 65),(R u65 Z118 65)⟩,Z943,Z1606,Z2675⟩,⟨⟨(R u1 Z408 1),Z3909,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1129,Z1958,(R u57 Z2926 57)⟩,⟨⟨Z557,Z4055,Z557,Z557⟩,Z1305,(R u108 (R u106 Z2261 106) 108),Z3168⟩,⟨Z778,(R u85 Z1488 85),Z2425,Z3353⟩⟩,⟨⟨⟨Z173,Z3666,Z173,Z173⟩,Z979,Z1657,(R u120 Z2791 120)⟩,⟨⟨Z470,Z3933,Z470,Z470⟩,(R u85 Z1168 85),(R u101 Z1997 101),(R u121 Z2943 121)⟩,⟨⟨Z612,(R (R Z4105 u36 36) u100 100),Z612,Z612⟩,Z1353,Z2329,Z3226⟩,⟨Z795,Z1517,Z2485,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3517,(R u1 Z37 1),(R u1 Z37 1)⟩,Z823,Z1569,Z2592⟩,⟨⟨Z293,Z3752,Z293,Z293⟩,Z1036,(R (R Z1814 u97 97) u100 100),(R u120 Z2842 120)⟩,⟨⟨Z512,Z3966,Z512,Z512⟩,(R u120 Z1218 120),(R u121 (R u106 Z2093 106) 121),(R u121 Z3027 121)⟩,⟨⟨Z698,Z4147,Z698,Z698⟩,Z1424,(R u106 Z2373 106),(R u120 Z3295 120)⟩⟩,⟨⟨⟨Z87,Z3560,Z87,Z87⟩,Z922,Z1586,Z2641⟩,⟨⟨(R Z349 u69 69),Z3854,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1078 21),(R u37 Z1911 37),(R u120 Z2906 120)⟩,⟨⟨Z538,Z4033,Z538,Z538⟩,(R u57 Z1251 57),Z2188,(R u57 Z3112 57)⟩,⟨(R Z749 u143 143),Z1442,Z2399,Z3318⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3635,(R u65 Z129 65),(R u65 Z129 65)⟩,Z953,(R (R Z1627 u28 28) u160 160),Z2682⟩,⟨⟨(R u1 Z417 1),Z3916,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u21 Z1133 21),(R u37 Z1962 37),(R u121 Z2930 121)⟩,⟨⟨Z566,Z4062,Z566,Z566⟩,(R (R Z1312 u28 28) u154 154),(R u37 Z2278 37),(R (R Z3181 u64 64) u190 190)⟩,⟨Z783,Z1501,Z2429,Z3373⟩⟩,⟨⟨⟨Z181,Z3690,Z181,Z181⟩,(R Z983 u81 81),(R u106 Z1755 106),(R u120 Z2795 120)⟩,⟨⟨(R Z481 u42 42),Z3940,(R Z481 u42 42),(R Z481 u42 42)⟩,Z1182,Z2009,(R u57 Z2948 57)⟩,⟨⟨Z645,(R (R Z4112 u36 36) u100 100),Z645,Z645⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2344,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z804,Z1521,(R u121 Z2516 121),Z3427⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3524,(R u1 Z43 1),(R u1 Z43 1)⟩,Z894,Z1573,Z2604⟩,⟨⟨Z309,Z3810,Z309,Z309⟩,Z1040,(R u37 Z1879 37),(R u120 Z2886 120)⟩,⟨⟨Z517,Z3973,Z517,Z517⟩,Z1222,(R u121 Z2106 121),(R u121 Z3037 121)⟩,⟨⟨Z719,Z4165,Z719,Z719⟩,Z1428,Z2382,Z3300⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3602,(R u1 Z92 1),(R u1 Z92 1)⟩,Z926,Z1591,Z2645⟩,⟨⟨(R Z376 u136 136),Z3895,(R Z376 u136 136),(R Z376 u136 136)⟩,(R u21 Z1085 21),(R u101 Z1933 101),(R u120 Z2910 120)⟩,⟨⟨Z544,Z4041,Z544,Z544⟩,(R u121 Z1271 121),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z3132 121)⟩,⟨Z764,Z1447,Z2412,Z3323⟩⟩,⟨⟨⟨Z146,Z3642,Z146,Z146⟩,(R Z959 u17 17),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u120 Z2691 120)⟩,⟨⟨(R u65 Z434 65),Z3922,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1143 21),(R u37 Z1972 37),(R u121 Z2935 121)⟩,⟨⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z4069,(R (R (R Z588 u28 28) u44 44) u140 140),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,Z1329,(R u37 Z2287 37),Z3198⟩,⟨Z787,Z1507,Z2437,Z3384⟩⟩,⟨⟨⟨(R Z192 u100 100),Z3696,(R Z192 u100 100),(R Z192 u100 100)⟩,Z990,Z1765,Z2806⟩,⟨⟨Z491,Z3946,Z491,Z491⟩,Z1193,(R (R Z2034 u36 36) u56 56),(R u57 Z2955 57)⟩,⟨⟨(R Z669 u69 69),Z4126,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1372,(R Z2354 u42 42),Z3242⟩,⟨Z808,Z1553,Z2547,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3495,(R u1 Z9 1),(R u1 Z9 1)⟩,Z814,Z1559,(R Z2567 u178 178)⟩,⟨⟨(R Z271 u5 5),Z3742,(R Z271 u5 5),(R Z271 u5 5)⟩,(R (R Z1011 u28 28) u148 148),(R (R Z1789 u33 33) u36 36),(R (R Z2829 u53 53) u56 56)⟩,⟨⟨Z499,Z3954,Z499,Z499⟩,(R Z1205 u56 56),Z2052,(R u121 Z2977 121)⟩,⟨⟨Z684,Z4134,Z684,Z684⟩,Z1390,Z2365,Z3261⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3548,(R u65 Z63 65),(R u65 Z63 65)⟩,Z901,Z1578,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z332,Z3817,Z332,Z332⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u120 Z2896 120)⟩,⟨⟨Z522,Z4017,Z522,Z522⟩,(R u120 Z1227 120),(R u108 (R u106 Z2156 106) 108),Z3050⟩,⟨Z724,Z1433,Z2388,(R u120 Z3305 120)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3609,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z934 u81 81),Z1598,Z2656⟩,⟨⟨Z404,Z3903,Z404,Z404⟩,(R u85 Z1109 85),(R u101 Z1939 101),(R u57 Z2923 57)⟩,⟨⟨Z554,Z4049,Z554,Z554⟩,Z1293,(R u108 (R u106 Z2252 106) 108),(R u121 Z3150 121)⟩,⟨Z775,(R u21 Z1458 21),Z2420,Z3328⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3661,(R Z163 u36 36),(R Z163 u36 36)⟩,Z970,(R Z1654 u94 94),(R (R Z2776 u53 53) u56 56)⟩,⟨⟨Z460,Z3930,Z460,Z460⟩,(R u85 Z1159 85),(R u101 Z1987 101),(R u121 Z2940 121)⟩,⟨⟨(R u108 Z600 108),Z4077,(R u108 Z600 108),(R u108 Z600 108)⟩,(R Z1339 u94 94),(R u101 Z2317 101),(R Z3209 u94 94)⟩,⟨Z792,Z1514,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3503,(R u65 Z25 65),(R u65 Z25 65)⟩,Z819,Z1563,Z2589⟩,⟨⟨Z288,Z3747,Z288,Z288⟩,Z1020,Z1811,(R u120 Z2839 120)⟩,⟨⟨(R u106 Z503 106),Z3963,(R u106 Z503 106),(R u106 Z503 106)⟩,(R u120 Z1215 120),(R u57 Z2076 57),(R u121 Z2981 121)⟩,⟨⟨Z690,Z4141,Z690,Z690⟩,Z1421,Z2370,(R u120 Z3292 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3555,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z908 u17 17),Z1583,Z2630⟩,⟨⟨Z343,Z3823,Z343,Z343⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1908 37),(R u120 Z2901 120)⟩,⟨⟨Z531,Z4025,Z531,Z531⟩,(R u57 Z1242 57),Z2181,Z3105⟩,⟨(R Z746 u143 143),Z1438,Z2392,(R u120 Z3310 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3613,(R u65 Z126 65),(R u65 Z126 65)⟩,Z944,Z1608,Z2677⟩,⟨⟨(R u1 Z411 1),Z3910,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u21 Z1130 21),(R u37 Z1959 37),(R u57 Z2927 57)⟩,⟨⟨Z558,Z4056,Z558,Z558⟩,(R (R Z1309 u28 28) u154 154),(R u108 (R u106 Z2262 106) 108),Z3178⟩,⟨Z780,(R u85 Z1490 85),Z2426,Z3357⟩⟩,⟨⟨⟨Z175,Z3668,Z175,Z175⟩,Z980,(R Z1658 u94 94),(R u120 Z2792 120)⟩,⟨⟨Z471,Z3937,Z471,Z471⟩,(R u85 Z1169 85),(R u101 Z1998 101),(R u121 Z2944 121)⟩,⟨⟨(R Z640 u5 5),(R (R Z4106 u36 36) u100 100),(R Z640 u5 5),(R Z640 u5 5)⟩,Z1355,Z2332,Z3227⟩,⟨Z796,Z1518,Z2488,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3519,(R u1 Z38 1),(R u1 Z38 1)⟩,Z825,Z1570,Z2593⟩,⟨⟨(R Z296 u69 69),Z3755,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1037,(R (R Z1815 u97 97) u100 100),Z2849⟩,⟨⟨Z513,(R (R Z3969 u36 36) u100 100),Z513,Z513⟩,Z1219,(R u121 (R u106 Z2096 106) 121),(R u121 Z3028 121)⟩,⟨⟨Z702,Z4151,Z702,Z702⟩,Z1425,(R u106 Z2374 106),Z3297⟩⟩,⟨⟨⟨Z88,Z3598,Z88,Z88⟩,Z923,Z1587,Z2642⟩,⟨⟨Z372,Z3866,Z372,Z372⟩,(R u21 Z1080 21),(R u37 Z1913 37),(R u120 Z2907 120)⟩,⟨⟨Z539,Z4034,Z539,Z539⟩,(R Z1256 u17 17),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u57 Z3117 57)⟩,⟨Z753,Z1444,Z2401,Z3319⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3637,(R u65 Z130 65),(R u65 Z130 65)⟩,Z954,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u120 Z2684 120)⟩,⟨⟨(R u1 Z420 1),Z3917,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u21 Z1140 21),(R u37 Z1969 37),(R u121 Z2931 121)⟩,⟨⟨Z567,Z4063,Z567,Z567⟩,(R (R Z1314 u28 28) u154 154),(R u37 Z2281 37),(R (R Z3182 u64 64) u190 190)⟩,⟨Z784,Z1503,Z2430,Z3376⟩⟩,⟨⟨⟨Z184,Z3691,Z184,Z184⟩,(R Z985 u81 81),(R u106 Z1756 106),Z2797⟩,⟨⟨(R Z484 u42 42),Z3943,(R Z484 u42 42),(R Z484 u42 42)⟩,Z1187,Z2011,(R u57 Z2950 57)⟩,⟨⟨Z647,(R (R Z4113 u36 36) u100 100),Z647,Z647⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2345,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z805,Z1524,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3428⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3525,(R u1 Z44 1),(R u1 Z44 1)⟩,Z896,Z1574,Z2606⟩,⟨⟨(R Z322 u5 5),Z3811,(R Z322 u5 5),(R Z322 u5 5)⟩,Z1041,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u120 Z2887 120)⟩,⟨⟨Z518,Z3974,Z518,Z518⟩,(R u120 Z1223 120),(R u121 Z2109 121),(R u121 Z3038 121)⟩,⟨⟨(R Z720 u94 94),Z4166,(R Z720 u94 94),(R Z720 u94 94)⟩,Z1429,Z2383,(R u120 Z3301 120)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3603,(R u1 Z99 1),(R u1 Z99 1)⟩,Z927,Z1592,Z2646⟩,⟨⟨Z400,Z3896,Z400,Z400⟩,(R Z1102 u150 150),(R u101 Z1934 101),(R u120 Z2911 120)⟩,⟨⟨Z546,Z4042,Z546,Z546⟩,(R u121 Z1274 121),(R u108 Z2205 108),(R u121 Z3137 121)⟩,⟨Z771,(R u21 Z1449 21),Z2414,Z3324⟩⟩,⟨⟨⟨Z149,Z3644,Z149,Z149⟩,(R Z962 u17 17),Z1637,(R Z2697 u100 100)⟩,⟨⟨(R u65 Z440 65),Z3923,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u21 Z1144 21),(R u37 Z1974 37),(R u121 Z2936 121)⟩,⟨⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z4070,(R (R (R Z589 u28 28) u44 44) u140 140),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,(R Z1335 u94 94),(R u37 Z2290 37),Z3205⟩,⟨Z788,Z1510,Z2439,Z3385⟩⟩,⟨⟨⟨(R Z193 u100 100),Z3697,(R Z193 u100 100),(R Z193 u100 100)⟩,Z992,Z1782,Z2823⟩,⟨⟨(R u106 Z492 106),(R (R Z3949 u36 36) u100 100),(R u106 Z492 106),(R u106 Z492 106)⟩,Z1194,(R u120 Z2045 120),(R u121 Z2973 121)⟩,⟨⟨(R Z670 u69 69),Z4130,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1375,(R u106 Z2356 106),Z3257⟩,⟨Z809,Z1554,Z2548,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3498,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z815,Z1560,Z2583⟩,⟨⟨(R Z272 u5 5),Z3743,(R Z272 u5 5),(R Z272 u5 5)⟩,(R (R Z1013 u28 28) u148 148),Z1808,(R (R Z2830 u53 53) u56 56)⟩,⟨⟨(R u106 Z500 106),Z3958,(R u106 Z500 106),(R u106 Z500 106)⟩,(R Z1206 u56 56),(R u120 Z2053 120),(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨Z687,Z4138,Z687,Z687⟩,Z1391,(R u106 Z2366 106),Z3262⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3550,(R u65 Z64 65),(R u65 Z64 65)⟩,Z903,Z1579,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z333,Z3818,Z333,Z333⟩,(R u85 Z1060 85),Z1905,(R u120 Z2897 120)⟩,⟨⟨Z525,Z4018,Z525,Z525⟩,(R u120 Z1228 120),(R u108 (R u106 Z2158 106) 108),Z3052⟩,⟨Z730,Z1434,Z2389,Z3306⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3610,(R u65 Z116 65),(R u65 Z116 65)⟩,Z936,Z1599,Z2662⟩,⟨⟨Z405,(R (R Z3906 u36 36) u100 100),Z405,Z405⟩,(R u85 Z1112 85),(R u101 Z1940 101),(R u57 Z2924 57)⟩,⟨⟨Z555,Z4050,Z555,Z555⟩,Z1294,(R u108 (R u106 Z2253 106) 108),Z3158⟩,⟨Z776,(R u21 Z1461 21),Z2421,Z3351⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3663,(R Z164 u36 36),(R Z164 u36 36)⟩,Z971,(R Z1655 u94 94),(R (R Z2777 u53 53) u56 56)⟩,⟨⟨Z462,Z3931,Z462,Z462⟩,(R u85 Z1166 85),(R u101 Z1995 101),(R u121 Z2941 121)⟩,⟨⟨(R u108 Z609 108),Z4078,(R u108 Z609 108),(R u108 Z609 108)⟩,(R Z1340 u94 94),(R u101 Z2322 101),(R Z3210 u94 94)⟩,⟨Z793,Z1515,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3413⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3505,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z820,Z1565,Z2590⟩,⟨⟨Z290,Z3749,Z290,Z290⟩,Z1023,(R (R Z1812 u97 97) u100 100),(R u120 Z2840 120)⟩,⟨⟨(R u106 Z504 106),Z3964,(R u106 Z504 106),(R u106 Z504 106)⟩,Z1216,(R u57 Z2080 57),(R u121 (R u106 Z2982 106) 121)⟩,⟨⟨Z691,Z4145,Z691,Z691⟩,Z1422,Z2371,Z3293⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3557,(R u65 Z69 65),(R u65 Z69 65)⟩,Z920,Z1584,Z2636⟩,⟨⟨Z344,Z3824,Z344,Z344⟩,Z1076,(R u37 Z1909 37),(R u120 Z2902 120)⟩,⟨⟨Z532,Z4026,Z532,Z532⟩,(R u57 Z1245 57),Z2183,(R u57 Z3106 57)⟩,⟨(R Z747 u143 143),Z1439,Z2394,Z3313⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3632,(R u65 Z127 65),(R u65 Z127 65)⟩,Z945,Z1609,(R u120 Z2678 120)⟩,⟨⟨(R u1 Z414 1),Z3911,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u21 Z1131 21),(R u37 Z1960 37),(R u57 Z2928 57)⟩,⟨⟨Z560,Z4057,Z560,Z560⟩,(R (R Z1310 u28 28) u154 154),(R u108 (R u106 Z2265 106) 108),(R (R Z3179 u64 64) u190 190)⟩,⟨Z781,(R u85 Z1493 85),Z2427,Z3359⟩⟩,⟨⟨⟨Z178,Z3670,Z178,Z178⟩,Z981,Z1712,(R u120 Z2793 120)⟩,⟨⟨Z473,Z3938,Z473,Z473⟩,(R u85 Z1170 85),(R u101 Z1999 101),(R u121 Z2945 121)⟩,⟨⟨(R Z643 u5 5),(R (R Z4107 u36 36) u100 100),(R Z643 u5 5),(R Z643 u5 5)⟩,Z1358,Z2333,Z3231⟩,⟨Z797,Z1519,(R u57 Z2490 57),Z3422⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3521,(R u1 Z39 1),(R u1 Z39 1)⟩,Z829,Z1571,Z2594⟩,⟨⟨(R Z298 u69 69),Z3756,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1038,(R u37 Z1873 37),Z2850⟩,⟨⟨Z515,Z3971,Z515,Z515⟩,Z1220,(R u121 (R u106 Z2100 106) 121),(R u121 Z3029 121)⟩,⟨⟨Z706,Z4152,Z706,Z706⟩,Z1426,Z2375,(R u120 Z3298 120)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3599,(R u1 Z90 1),(R u1 Z90 1)⟩,Z924,Z1588,Z2643⟩,⟨⟨(R Z374 u136 136),Z3868,(R Z374 u136 136),(R Z374 u136 136)⟩,(R u21 Z1081 21),(R u37 Z1914 37),(R u120 Z2908 120)⟩,⟨⟨Z541,Z4035,Z541,Z541⟩,(R u121 Z1265 121),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u57 Z3118 57)⟩,⟨Z754,Z1445,Z2408,Z3321⟩⟩,⟨⟨⟨Z139,Z3639,Z139,Z139⟩,Z956,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u120 Z2686 120)⟩,⟨⟨(R u1 Z421 1),Z3918,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u21 Z1141 21),(R u37 Z1970 37),(R u121 Z2932 121)⟩,⟨⟨Z570,Z4064,Z570,Z570⟩,Z1317,(R u37 Z2284 37),(R (R Z3184 u64 64) u190 190)⟩,⟨Z785,Z1504,Z2434,Z3380⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3692,(R Z189 u100 100),(R Z189 u100 100)⟩,(R Z988 u81 81),(R u106 Z1758 106),Z2798⟩,⟨⟨Z488,Z3944,Z488,Z488⟩,Z1188,Z2020,(R u57 Z2951 57)⟩,⟨⟨Z648,Z4124,Z648,Z648⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2349,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z806,Z1525,Z2541,Z3430⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3545,(R u1 Z45 1),(R u1 Z45 1)⟩,Z897,Z1575,Z2607⟩,⟨⟨(R Z323 u5 5),Z3813,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1044 21),(R u101 Z1889 101),(R u120 Z2888 120)⟩,⟨⟨Z519,Z3978,Z519,Z519⟩,(R u120 Z1224 120),(R u108 (R u106 Z2144 106) 108),(R u121 Z3039 121)⟩,⟨⟨(R Z721 u94 94),Z4167,(R Z721 u94 94),(R Z721 u94 94)⟩,Z1430,Z2385,Z3302⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3604,(R u1 Z100 1),(R u1 Z100 1)⟩,Z929,Z1595,Z2647⟩,⟨⟨Z401,Z3897,Z401,Z401⟩,(R u85 Z1103 85),(R u101 Z1936 101),(R u57 Z2915 57)⟩,⟨⟨Z548,Z4043,Z548,Z548⟩,(R u121 Z1277 121),(R u108 Z2206 108),(R u121 Z3138 121)⟩,⟨Z772,(R u21 Z1452 21),Z2416,Z3325⟩⟩,⟨⟨⟨Z152,Z3645,Z152,Z152⟩,Z967,Z1640,Z2753⟩,⟨⟨(R u65 Z443 65),Z3924,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1154 u151 151),(R Z1983 u167 167),(R u121 Z2937 121)⟩,⟨⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z4071,(R (R (R Z590 u28 28) u44 44) u140 140),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,(R Z1336 u94 94),(R u37 Z2291 37),(R Z3206 u94 94)⟩,⟨Z789,Z1511,Z2450,Z3386⟩⟩,⟨⟨⟨Z247,Z3703,Z247,Z247⟩,Z995,Z1785,Z2824⟩,⟨⟨(R u106 Z495 106),Z3951,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1196,Z2046,(R u121 Z2974 121)⟩,⟨⟨Z671,Z4131,Z671,Z671⟩,Z1384,Z2359,Z3258⟩,⟨Z811,Z1556,(R Z2562 u178 178),Z3488⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
