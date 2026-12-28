import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2570404 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 9298010295745849426076) (lf 68727060930637) (lf 141838207991812)) (node (lf 12147990677) (lf 15906611405) (lf 2072701) (lf 12147990677)) (node (lf 1026915284316102788) (lf 123709622509769) (lf 3506533) (lf 1026915284316102788)) (node (lf 11879686313) (lf 141302345474265) (lf 131956831289446) (lf 11879686313))) (node (node (lf 13355786375) (lf 1613893) (lf 62129722499121) (lf 13355786375)) (node (lf 14429642887) (lf 123709085573321) (lf 70926889525345) (lf 14429642887)) (node (lf 819750800968704134) (lf 14967087323) (lf 3539325) (lf 819750800968704134)) (node (lf 1387141674337476628) (lf 9003074085041039229092) (lf 1387141674337476628) (lf 1387141674337476628))) (node (node (lf 110512261111941) (lf 127008023060679) (lf 2056371) (lf 110512261111941)) (node (lf 102815008792731) (lf 14698602707) (lf 3547567) (lf 102815008792731)) (node (lf 1044931881915957384) (lf 139103053766869) (lf 1277980) (lf 1044931881915957384)) (node (lf 100617260679318) (lf 66528037642341) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 936845489248239752) (lf 8560262142083443769540) (lf 991319) (lf 936845489248239752)) (node (lf 53328528793629) (lf 9002984002601856041108) (lf 3375445) (lf 53328528793629)) (node (lf 11879702695) (lf 9298167940976408625308) (lf 136352864600136) (lf 11879702695)) (node (lf 68723570810925) (lf 136904835915945) (lf 68723570810925) (lf 68723570810925)))) (node (node (node (lf 9798992004) (lf 12819292319) (lf 132507057627309) (lf 9798992004)) (node (lf 14295670933) (lf 16040730831) (lf 1711436585126035516) (lf 14295670933)) (node (lf 30239724216359) (lf 14564384969) (lf 3457393) (lf 30239724216359)) (node (lf 11879653521) (lf 1153045214564909264) (lf 1966192) (lf 11879653521))) (node (node (lf 13356032135) (lf 125908377215173) (lf 9445818464107210014928) (lf 13356032135)) (node (lf 118209782210711) (lf 123709085556937) (lf 141304224686305) (lf 118209782210711)) (node (lf 31339370061861) (lf 14967070875) (lf 117657408552976) (lf 31339370061861)) (node (lf 103915996995749) (lf 9003074085041038983332) (lf 103915996995749) (lf 103915996995749))) (node (node (lf 7379454313395251101828) (lf 127008023044231) (lf 1126034062429536434) (lf 7379454313395251101828)) (node (lf 981886983952629915) (lf 186923151433796) (lf 3244331) (lf 981886983952629915)) (node (lf 1532077) (lf 139103322218709) (lf 1294366) (lf 1532077)) (node (lf 66524279136297) (lf 66527500738601) (lf 66524279136297) (lf 66524279136297))) (node (node (lf 14161240211) (lf 8560262142083443753096) (lf 712759) (lf 14161240211)) (node (lf 29140078370853) (lf 1540282755446259734) (lf 3490133) (lf 29140078370853)) (node (lf 11745419407) (lf 53332689936415) (lf 138552693194836) (lf 11745419407)) (node (lf 16980091067) (lf 136904835899593) (lf 16980091067) (lf 16980091067)))) (node (node (node (lf 11074117765) (lf 17248542909) (lf 1135039063399170220) (lf 11074117765)) (node (lf 1237015) (lf 13893165199) (lf 9445872513900345131196) (lf 1237015)) (node (lf 96218610196615) (lf 15101272277) (lf 3473785) (lf 96218610196615)) (node (lf 12550840499) (lf 1876069) (lf 12550840499) (lf 12550840499))) (node (node (lf 9731907719) (lf 125908377182341) (lf 9445818464106941382832) (lf 9731907719)) (node (lf 14563860617) (lf 132506252353737) (lf 17249018097) (lf 14563860617)) (node (lf 89464347826477860678565896) (lf 68725987057749) (lf 92369446043676) (lf 89464347826477860678565896)) (node (lf 1098977826827436180) (lf 1071984270166999238) (lf 1098977826827436180) (lf 1098977826827436180))) (node (node (lf 918828892453707908) (lf 1646665) (lf 16712114357) (lf 918828892453707908)) (node (lf 121508719730837) (lf 121510330785989) (lf 3506485) (lf 121508719730837)) (node (lf 12685025453) (lf 139103053717709) (lf 117659958689846) (lf 12685025453)) (node (lf 16845873339) (lf 66527500509225) (lf 16845873339) (lf 16845873339))) (node (node (lf 46732801187861) (lf 1794255) (lf 1153058410180968664) (lf 46732801187861)) (node (lf 99517145063557) (lf 999917878962176150) (lf 3375457) (lf 99517145063557)) (node (lf 1450033) (lf 1008928926708973774) (lf 136353804124246) (lf 1450033)) (node (lf 12685058205) (lf 132506789159081) (lf 12685058205) (lf 12685058205)))) (node (node (node (lf 13221798021) (lf 140750240579760) (lf 131407143362735) (lf 13221798021)) (node (lf 10671546503) (lf 53331750412361) (lf 9445872510601273245884) (lf 10671546503)) (node (lf 127004935774343) (lf 136904298930377) (lf 3416479) (lf 127004935774343)) (node (lf 1482805) (lf 13134568226422339960868) (lf 1482805) (lf 1482805))) (node (node (lf 110512261111943) (lf 1630279) (lf 2007251) (lf 110512261111943)) (node (lf 14496743572) (lf 8855446076609906966672) (lf 3227907) (lf 14496743572)) (node (lf 128104447385737) (lf 68725718556701) (lf 117658213859356) (lf 128104447385737)) (node (lf 100617327796375) (lf 1908841) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 792713258540826760) (lf 12101532530700077006856) (lf 16443547861) (lf 792713258540826760)) (node (lf 990895282651824268) (lf 121510330671253) (lf 3457353) (lf 990895282651824268)) (node (lf 11611185293) (lf 9298167940976811344076) (lf 116561655005256) (lf 11611185293)) (node (lf 16845856923) (lf 136905372803303) (lf 16845856923) (lf 16845856923))) (node (node (lf 14295408787) (lf 15906513101) (lf 140754200363224) (lf 14295408787)) (node (lf 125906229502117) (lf 123709622509781) (lf 3514795) (lf 125906229502117)) (node (lf 11879702697) (lf 12987084341976450695248) (lf 131956697071716) (lf 11879702697)) (node (lf 16980091037) (lf 9150666052579047833768) (lf 16980091037) (lf 16980091037))))) (node (node (node (node (lf 1106053) (lf 12819325111) (lf 68727060930605) (lf 1106053)) (node (lf 14295474325) (lf 8707854109071898083468) (lf 1711438235534458972) (lf 14295474325)) (node (lf 1026919682362613892) (lf 136904298930391) (lf 3539301) (lf 1026919682362613892)) (node (lf 132503030833321) (lf 141302345441489) (lf 1884262) (lf 132503030833321))) (node (node (lf 11208351879) (lf 55531042054213) (lf 111225344864161882050265136) (lf 11208351879)) (node (lf 14429905047) (lf 132505178595529) (lf 70926621089889) (lf 14429905047)) (node (lf 1035923583082487942) (lf 16846135515) (lf 3383707) (lf 1035923583082487942)) (node (lf 1387139475112755220) (lf 8707908163813707907236) (lf 1387139475112755220) (lf 1387139475112755220))) (node (node (lf 11342585993) (lf 118210990497927) (lf 1859795) (lf 11342585993)) (node (lf 120407194820755) (lf 14430134419) (lf 3408169) (lf 120407194820755)) (node (lf 1044931881915941000) (lf 121510733455517) (lf 100066161770526) (lf 1044931881915941000)) (node (lf 104465886920854) (lf 62129454227529) (lf 104465886920854) (lf 104465886920854))) (node (node (lf 10134659219) (lf 7969930299079227113608) (lf 991287) (lf 10134659219)) (node (lf 53328528793617) (lf 9003002017000365523092) (lf 3391829) (lf 53328528793617)) (node (lf 12819243183) (lf 1826911) (lf 138551887888456) (lf 12819243183)) (node (lf 68723570810909) (lf 128108608430249) (lf 68723570810909) (lf 68723570810909)))) (node (node (node (lf 10000343173) (lf 12819226783) (lf 139104127590573) (lf 10000343173)) (node (lf 99516339626117) (lf 14027448463) (lf 14020102025498287898684) (lf 99516339626117)) (node (lf 30239321546759) (lf 16711885015) (lf 3482023) (lf 30239321546759)) (node (lf 16174686377) (lf 1153045214430691536) (lf 138555109113976) (lf 16174686377))) (node (node (lf 1122313) (lf 117111478853765) (lf 9445818464107210014896) (lf 1122313)) (node (lf 118209782145159) (lf 132505178579145) (lf 17249050865) (lf 118209782145159)) (node (lf 31339370061833) (lf 14698569883) (lf 136349106503696) (lf 31339370061833)) (node (lf 846776247694688404) (lf 128108608413863) (lf 846776247694688404) (lf 846776247694688404))) (node (node (lf 86321394720901) (lf 963883583378350214) (lf 16980582645) (lf 86321394720901)) (node (lf 981886983818403986) (lf 186923151433748) (lf 3309867) (lf 981886983818403986)) (node (lf 1532079) (lf 139103322218701) (lf 1376296) (lf 1532079)) (node (lf 66524279119913) (lf 57731139051561) (lf 66524279119913) (lf 66524279119913))) (node (node (lf 7748434236364146507923) (lf 181425459019852) (lf 2039929) (lf 7748434236364146507923)) (node (lf 55528894308389) (lf 119311441649815) (lf 3539285) (lf 55528894308389)) (node (lf 16040452263) (lf 123710025195735) (lf 1736788) (lf 16040452263)) (node (lf 103916399665309) (lf 136904835899561) (lf 103916399665309) (lf 103916399665309)))) (node (node (node (lf 13221601413) (lf 17248542897) (lf 1135037413527748780) (lf 13221601413)) (node (lf 10671546515) (lf 16040845519) (lf 9445872513900345000124) (lf 10671546515)) (node (lf 127005338443943) (lf 136903762026697) (lf 3506553) (lf 127005338443943)) (node (lf 12148170899) (lf 1603340847951945796) (lf 12148170899) (lf 12148170899))) (node (node (lf 92918464454791) (lf 954875284611965060) (lf 9445818463007429755056) (lf 92918464454791)) (node (lf 14563844233) (lf 123709085524113) (lf 17249018081) (lf 14563844233)) (node (lf 92919941079177) (lf 53332555767837) (lf 100066027552796) (lf 92919941079177)) (node (lf 9002857884217955877012) (lf 1071984270166999206) (lf 9002857884217955877012) (lf 9002857884217955877012))) (node (node (lf 87420906365063) (lf 12101532530700077023300) (lf 16980549861) (lf 87420906365063)) (node (lf 846763051944411276) (lf 121510599237829) (lf 3522869) (lf 846763051944411276)) (node (lf 11879686285) (lf 121510330736797) (lf 136351656640566) (lf 11879686285)) (node (lf 12819325083) (lf 132506789404901) (lf 12819325083) (lf 12819325083))) (node (node (lf 46732801122309) (lf 14631420108) (lf 140754200461544) (lf 46732801122309)) (node (lf 125906229469349) (lf 972895731106496662) (lf 3408225) (lf 125906229469349)) (node (lf 62125695688745) (lf 1008928926708908190) (lf 138552827412566) (lf 62125695688745)) (node (lf 16980091061) (lf 136904835670185) (lf 16980091061) (lf 16980091061)))) (node (node (node (lf 9597689991) (lf 17181425852) (lf 131957436039342) (lf 9597689991)) (node (lf 12282224791) (lf 62128917192777) (lf 2105473) (lf 12282224791)) (node (lf 100617059360903) (lf 15101272265) (lf 3441021) (lf 100617059360903)) (node (lf 31339638464533) (lf 130307766132901) (lf 31339638464533) (lf 31339638464533))) (node (node (lf 9731907717) (lf 56630687899719) (lf 2007219) (lf 9731907717)) (node (lf 118757323341960) (lf 14430150867) (lf 3252619) (lf 118757323341960)) (node (lf 792726454291169416) (lf 123709890978005) (lf 126454307012636) (lf 792726454291169416)) (node (lf 105015642742935) (lf 66527500755045) (lf 105015642742935) (lf 105015642742935))) (node (node (lf 936828446616682632) (lf 128107132035271) (lf 16443547829) (lf 936828446616682632)) (node (lf 855771350710796430) (lf 9003002018649834406084) (lf 3490121) (lf 855771350710796430)) (node (lf 15906218149) (lf 9298167940976811344028) (lf 117661166649416) (lf 15906218149)) (node (lf 9224227824150620029082) (lf 132506789404873) (lf 9224227824150620029082) (lf 9224227824150620029082))) (node (node (lf 117108525670547) (lf 14832738501) (lf 16980599003) (lf 117108525670547)) (node (lf 125905692565637) (lf 119311441764553) (lf 3391845) (lf 125905692565637)) (node (lf 132503030849705) (lf 12987084341976450695200) (lf 136354743648356) (lf 132503030849705)) (node (lf 103915996946589) (lf 9150666052578913616040) (lf 103915996946589) (lf 103915996946589))))) (node (node (node (node (lf 1204357) (lf 12819325087) (lf 139104396091621) (lf 1204357)) (node (lf 12147925125) (lf 14027448519) (lf 1711438235534458940) (lf 12147925125)) (node (lf 1026919682631049348) (lf 15101272279) (lf 3408241) (lf 1026919682631049348)) (node (lf 11879686289) (lf 9445746397716005191888) (lf 136355548954736) (lf 11879686289))) (node (node (lf 11208417415) (lf 125907840344261) (lf 111225898279994892218925104) (lf 11208417415)) (node (lf 118209782145171) (lf 132506252353743) (lf 141304224751841) (lf 118209782145171)) (node (lf 1035927981531652230) (lf 14832853147) (lf 85771570872336) (lf 1035927981531652230)) (node (lf 1387141674136010772) (lf 9003056068993060733092) (lf 1387141674136010772) (lf 1387141674136010772))) (node (node (lf 13490069641) (lf 127007083520135) (lf 1859763) (lf 13490069641)) (node (lf 837756402579759250) (lf 981902380739747986) (lf 3506473) (lf 837756402579759250)) (node (lf 163831125229612) (lf 139103053766813) (lf 117658348077086) (lf 163831125229612)) (node (lf 31339772813353) (lf 62129454227497) (lf 31339772813353) (lf 31339772813353))) (node (node (lf 14161191059) (lf 8560262138234951729288) (lf 843863) (lf 14161191059)) (node (lf 53328528777233) (lf 9003002018649834291348) (lf 3424597) (lf 53328528777233)) (node (lf 16040468655) (lf 53332690034719) (lf 1638472) (lf 16040468655)) (node (lf 12685107381) (lf 136905372803301) (lf 12685107381) (lf 12685107381)))) (node (node (node (lf 11074084997) (lf 860289795624386718) (lf 1135039063399366828) (lf 11074084997)) (node (lf 117110136283269) (lf 14966972615) (lf 141304224768221) (lf 117110136283269)) (node (lf 56628540153895) (lf 123709622493385) (lf 3408249) (lf 56628540153895)) (node (lf 8855234388183685070992) (lf 15504023779) (lf 2031736) (lf 8855234388183685070992))) (node (node (lf 40134925950983) (lf 125908377247941) (lf 8892402629997261095088) (lf 40134925950983)) (node (lf 7896026205551422750854) (lf 132506252353741) (lf 17249050849) (lf 7896026205551422750854)) (node (lf 89464347790445215167578120) (lf 9224371956933029675162) (lf 1179664) (lf 89464347790445215167578120)) (node (lf 1098981675319574692) (lf 127008828350631) (lf 1098981675319574692) (lf 1098981675319574692))) (node (node (lf 95118293082253) (lf 1035941177416278150) (lf 16712114405) (lf 95118293082253)) (node (lf 981886983952621714) (lf 186922681532436) (lf 3424565) (lf 981886983952621714)) (node (lf 12483674284) (lf 123709890863261) (lf 1474612) (lf 12483674284)) (node (lf 12819341499) (lf 66528037642281) (lf 12819341499) (lf 12819341499))) (node (node (lf 1220629) (lf 1695949) (lf 1693423836756508728) (lf 1220629)) (node (lf 99517413531813) (lf 122609976533143) (lf 3359063) (lf 99517413531813)) (node (lf 16040583343) (lf 123710025162959) (lf 125358687682646) (lf 16040583343)) (node (lf 139100906021021) (lf 136905372803273) (lf 139100906021021) (lf 139100906021021)))) (node (node (node (lf 11074183301) (lf 17248526513) (lf 1957999) (lf 11074183301)) (node (lf 12282159251) (lf 16040714383) (lf 9445872513899808129212) (lf 12282159251)) (node (lf 100616656707719) (lf 14564368585) (lf 3539321) (lf 100616656707719)) (node (lf 12550856883) (lf 1603340847951945764) (lf 12550856883) (lf 12550856883))) (node (node (lf 11342520455) (lf 1026932878649892996) (lf 2056437) (lf 11342520455)) (node (lf 10067542152) (lf 8855446076609906966728) (lf 17248952545) (lf 10067542152)) (node (lf 97318121808009) (lf 68725987057693) (lf 109961632350236) (lf 97318121808009)) (node (lf 1098981675319459988) (lf 1044962122311188646) (lf 1098981675319459988) (lf 1098981675319459988))) (node (node (lf 96216999387271) (lf 99135754491495030974873608) (lf 16980549845) (lf 96216999387271)) (node (lf 990895282651873428) (lf 119311307415701) (lf 3408201) (lf 990895282651873428)) (node (lf 15906250925) (lf 139103053717661) (lf 138550679928886) (lf 15906250925)) (node (lf 16845889723) (lf 136904835916005) (lf 16845889723) (lf 16845889723))) (node (node (lf 10537312403) (lf 14027432133) (lf 140754200461528) (lf 10537312403)) (node (lf 125905424130181) (lf 999917878962077846) (lf 3440993) (lf 125905424130181)) (node (lf 62125695672361) (lf 1004422578034032798) (lf 1753174) (lf 62125695672361)) (node (lf 12684992669) (lf 9150666052579048063176) (lf 12684992669) (lf 12684992669)))) (node (node (node (lf 10134560903) (lf 17181425840) (lf 131407076245678) (lf 10134560903)) (node (lf 14429708439) (lf 53331750363153) (lf 70926889590897) (lf 14429708439)) (node (lf 127005875364007) (lf 16711950553) (lf 3473789) (lf 127005875364007)) (node (lf 33538661720085) (lf 128108474179749) (lf 33538661720085) (lf 33538661720085))) (node (node (lf 11342520453) (lf 118211393167559) (lf 2056419) (lf 11342520453)) (node (lf 14496743560) (lf 14698586323) (lf 3416479) (lf 14496743560)) (node (lf 1044931881915957412) (lf 139103322218715) (lf 136349911810076) (lf 1044931881915957412)) (node (lf 104465887019174) (lf 57731273498665) (lf 104465887019174) (lf 104465887019174))) (node (node (lf 936845489248256140) (lf 119310502125705) (lf 16443416757) (lf 936845489248256140)) (node (lf 999903581552459918) (lf 8117540287063797563540) (lf 3244363) (lf 999903581552459918)) (node (lf 15906349229) (lf 9298167940976811278492) (lf 125357748158536) (lf 15906349229)) (node (lf 1548349) (lf 132506789404841) (lf 1548349) (lf 1548349))) (node (node (lf 117110136283283) (lf 15906480325) (lf 16980598971) (lf 117110136283283)) (node (lf 125906229436549) (lf 136903762043093) (lf 3424613) (lf 125906229436549)) (node (lf 11879702673) (lf 12987084341976450596896) (lf 138553766936676) (lf 11879702673)) (node (lf 139100905971885) (lf 1941613) (lf 139100905971885) (lf 139100905971885))))) (node (node (node (node (lf 1204359) (lf 12819292335) (lf 132507057823917) (lf 1204359)) (node (lf 14295408773) (lf 14966989007) (lf 1711438235534327868) (lf 14295408773)) (node (lf 1368103) (lf 136903762043081) (lf 3441009) (lf 1368103)) (node (lf 16174686381) (lf 1153045214564942040) (lf 138554572243056) (lf 16174686381))) (node (node (lf 13355901063) (lf 112713432342661) (lf 132507191877809) (lf 13355901063)) (node (lf 118208171532423) (lf 123709085573265) (lf 17249050873) (lf 118208171532423)) (node (lf 1384489) (lf 14967070931) (lf 86871082516496) (lf 1384489)) (node (lf 11363464596172608667668) (lf 9003074083391570215076) (lf 11363464596172608667668) (lf 11363464596172608667668))) (node (node (lf 13490266249) (lf 127008023109831) (lf 1728691) (lf 13490266249)) (node (lf 981871590655615122) (lf 1744981) (lf 3522857) (lf 981871590655615122)) (node (lf 1433773) (lf 123709890928845) (lf 136350046027806) (lf 1433773)) (node (lf 66524279136309) (lf 66527500738633) (lf 66524279136309) (lf 66524279136309))) (node (node (lf 14161207443) (lf 8560262142083443769480) (lf 843831) (lf 14161207443)) (node (lf 1351717) (lf 1761367) (lf 3473749) (lf 1351717)) (node (lf 12819226791) (lf 53332690001951) (lf 136353669906516) (lf 12819226791)) (node (lf 12685107357) (lf 132506789388489) (lf 12685107357) (lf 12685107357)))) (node (node (node (lf 13221568645) (lf 12819341489) (lf 1080994217999302828) (lf 13221568645)) (node (lf 7822230220957683957892) (lf 16040714439) (lf 9445872513900345131228) (lf 7822230220957683957892)) (node (lf 100617059377319) (lf 136904298930389) (lf 3449251) (lf 100617059377319)) (node (lf 12282405043) (lf 15436906723) (lf 2064508) (lf 12282405043))) (node (node (lf 40134926016521) (lf 125907840311429) (lf 9445818464107209818288) (lf 40134926016521)) (node (lf 14563860629) (lf 123709085556881) (lf 141303956250849) (lf 14563860629)) (node (lf 89464347826474012186542088) (lf 1810525) (lf 86871887822876) (lf 89464347826474012186542088)) (node (lf 1098981675319574676) (lf 131407143297191) (lf 1098981675319574676) (lf 1098981675319574676))) (node (node (lf 112711552868493) (lf 1035945575865442438) (lf 16712114389) (lf 112711552868493)) (node (lf 1286173) (lf 1531274456545656852) (lf 3473717) (lf 1286173)) (node (lf 11879686309) (lf 139103322218653) (lf 109963377180726) (lf 11879686309)) (node (lf 12685107355) (lf 62129453998121) (lf 12685107355) (lf 12685107355))) (node (node (lf 46732801122323) (lf 1794253) (lf 141303956283609) (lf 46732801122323)) (node (lf 95119098552453) (lf 999917878962176198) (lf 3318163) (lf 95119098552453)) (node (lf 16040452239) (lf 123710025162911) (lf 131955757547606) (lf 16040452239)) (node (lf 12685058221) (lf 136905372803241) (lf 12685058221) (lf 12685058221)))) (node (node (node (lf 13221666949) (lf 12752224432) (lf 132507192058031) (lf 13221666949)) (node (lf 14429642899) (lf 1712209) (lf 9335178535360133824700) (lf 14429642899)) (node (lf 127005875314855) (lf 16711885013) (lf 3391869) (lf 127005875314855)) (node (lf 12282388627) (lf 1603338648727093284) (lf 12282388627) (lf 12282388627))) (node (node (lf 13490004103) (lf 1026937276964839556) (lf 2007267) (lf 13490004103)) (node (lf 118757323341960) (lf 8855378520966094717072) (lf 1157563659344281824) (lf 118757323341960)) (node (lf 128104984289445) (lf 68725718556749) (lf 116558702215196) (lf 128104984289445)) (node (lf 1499191) (lf 1071983720075411622) (lf 1499191) (lf 1499191))) (node (node (lf 927837191354310790) (lf 12101532530700077023240) (lf 16980549813) (lf 927837191354310790)) (node (lf 990895282651873420) (lf 134705007206597) (lf 3424585) (lf 990895282651873420)) (node (lf 12684992677) (lf 139103053652125) (lf 1490998) (lf 12684992677)) (node (lf 12550824091) (lf 128108608659625) (lf 12550824091) (lf 12550824091))) (node (node (lf 12147925139) (lf 14832771277) (lf 136905574121688) (lf 12147925139)) (node (lf 99517413499013) (lf 999917328870719638) (lf 3490145) (lf 99517413499013)) (node (lf 62125695639569) (lf 1843297) (lf 1835104) (lf 62125695639569)) (node (lf 16980091053) (lf 8855486620552901755048) (lf 16980091053) (lf 16980091053)))) (node (node (node (lf 11208302727) (lf 17181409456) (lf 1974385) (lf 11208302727)) (node (lf 12282159239) (lf 62127843385361) (lf 70926889590881) (lf 12282159239)) (node (lf 127005875298439) (lf 16711885001) (lf 3506557) (lf 127005875298439)) (node (lf 1387141674337476644) (lf 9003074085041039229124) (lf 1387141674337476644) (lf 1387141674337476644))) (node (node (lf 13490004101) (lf 127007486189767) (lf 2056403) (lf 13490004101)) (node (lf 14496727176) (lf 14295916691) (lf 3449251) (lf 14496727176)) (node (lf 1044928033423917192) (lf 123709890977949) (lf 138548935098396) (lf 1044928033423917192)) (node (lf 104465887019158) (lf 66527500755017) (lf 104465887019158) (lf 104465887019158))) (node (node (lf 936845489248256136) (lf 128106595147913) (lf 991335) (lf 936845489248256136)) (node (lf 999903581552427150) (lf 9003002018649834406036) (lf 3293515) (lf 999903581552427150)) (node (lf 8707709976289488437388) (lf 9298154428528259072156) (lf 131954818023496) (lf 8707709976289488437388)) (node (lf 68723570860085) (lf 136904835915977) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 10537312389) (lf 13758931085) (lf 138555311210682) (lf 10537312389)) (node (lf 810742502202318980) (lf 14564384981) (lf 3457381) (lf 810742502202318980)) (node (lf 16174686383) (lf 12987084341976316379168) (lf 1867876) (lf 16174686383)) (node (lf 139100905906333) (lf 68727060930661) (lf 139100905906333) (lf 139100905906333))))))
set_option maxRecDepth 65536 in
private def p2570404 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc42c8c03b0011 0x6ac21d81b48b27 0x16560c781be8357 0x22e04580f10355) (w 0x13f425f851b0905 0xffc11183c30732 0xdc01f8008897f 0x166628c84fa8b2f)) (q (w 0x125624c84350929 0x13cc24cc5190a2d 0xea22cdc4830a2f 0xeca1d1c3a3086e) (w 0x5c11a43a9888a 0x123c16d82df080a 0x167615e845508f6 0xb76172843905b9))) (q (q (w 0xb9603b80850011 0x167e04980990011 0x16861b6823d05e9 0x5322d1c4990a09) (w 0x1562102c2050416 0x159a105c317063e 0x82e1058561062a 0x15662b283ed0b11)) (q (w 0x11c22b0c4a70b1d 0x143c26645a5889e 0x169e2b0858c899b 0x138a2d4c3f308f1) (w 0x16b627985ab8a32 0xbca27bc4f909ed 0x112c23a45af8482 0x139628784e48b63)))) (q (q (q (w 0x15da2d9c36f05e1 0x5322dac5650636 0xac41c545b78302 0x16ee20284948b73) (w 0x16f622584550acd 0x16fe2a680890ad5 0x9ac26584ef09bd 0xfcc23b44cb828a)) (q (w 0x137e15d82de87e7 0x99a277c47d0299 0x5322e0c26504ea 0x13e426845c3829e) (w 0x17160d184d189d2 0x142c27345c7859a 0xe5c16685c989fe 0x17362d6837e8b97))) (q (q (w 0x70a2e7c1970011 0x173416745d1821e 0x174e27c84e88b9b 0x7022eac36f05e9) (w 0x4640a045d7888e 0xa3c20e45d987c6 0x9142e781c08bb7 0x25c0044245822e)) (q (w 0x20405f45cf8142 0x27c04a80088bbb 0x87a2f0c5570bbf 0x133428d45e383f2) (w 0x1e400444cd890e 0x11da2f3c0870bcb 0x123422445e9889e 0x59c0b08216891b))))) (q (q (q (q (w 0x1fc03a80088bd7 0x17be03f80be8bdb 0x17c604a85df0b2e 0x2f405c80750b2d) (w 0xca41b845f18be2 0xca606f80db051a 0x78c19a84cd033d 0x13d428784d68be7)) (q (w 0x17de1be82570beb 0xe7c1d2815b0821 0x17ee28b84868bf3 0x1352118c2310bf1) (w 0x17f612984e30a32 0x7b60f681ff0299 0xb220ffc19300d5 0x53225ec4bd09c6))) (q (q (w 0x1c416545ff832a 0x145c1bf46018666 0x3ac1e583968a2f 0x1816101821a8c07) (w 0x10a22fdc5fb06f5 0x10a4209843102aa 0x136e27c84da8853 0x79c10d44c5898a)) (q (w 0x181e0c0814d040a 0x11ca304c2230591 0x139428d460b88a2 0x12ec25c800089cb) (w 0x12e6226839e8003 0x12ee0b381610431 0x183608e85ff037d 0x131a307c18f0359)))) (q (q (q (w 0x64c00444c78982 0x22e0d7808b0c23 0x95e14d83cf04ad 0x183a260c4c109a5) (w 0x17f416744d381f2 0x15fc1e1829b0446 0x94a167c5650b12 0x12c416745fd8536)) (q (w 0x51626481448c27 0x132624184e50595 0x9aa30ac3cb0af1 0x7940a6426b89ba) (w 0x7ec0f5814c89bb 0x3c4308408b8116 0x14220f5c1b5035e 0x17d412945098a16))) (q (q (w 0xa6c11183c306fe 0x17d62cc84c284a7 0x6ba308c015035d 0x142c26c461782ae) (w 0x12e02580d889b3 0x11da045c08b0241 0x6400443138626 0x186e21d81be8c33)) (q (w 0x187607583cb025d 0xca230fc29b0ac9 0x65c22443298412 0x15842394621857e) (w 0x129c23946238756 0x189e225858e8c4b 0x188a2f4c3170bd1 0x12c42c446238c4e)))))) (q (q (q (q (q (w 0x18a62f680b88c4f 0x15aa315c4690ae9 0x1c4309462d889e 0x8e404e86290a82) (w 0xcc4237844d0052 0x10c2a546298c5a 0x3ac05f852d0c5f 0x162412984bf01c6)) (q (w 0x159430984b100da 0x113424d857f0a92 0x8e4129c33108de 0x18ac120862d0c52) (w 0x186a309c5570c46 0x69230dc09b0412 0x1b42a081e3099a 0x8e412980b90be2))) (q (q (w 0x15ac198846f0936 0x11342bf80eb089e 0x88c2f8856484a7 0x138430082c90a82) (w 0xd9c17484ed0a46 0x94c04880a30aea 0x15ac2a4854b0662 0x113c22682390afe)) (q (w 0xffc241425388de 0x45c30d825288df 0xbc2129c6230c26 0x75c22444e18576) (w 0xc7c23b41d783b2 0x15d4234855683b3 0xddc04d83288c03 0x24401580b48653)))) (q (q (q (w 0xb2c174825700da 0x143c27184ed09ae 0x13c427a85190a46 0x162414d837909e6) (w 0xca42a483670962 0xa4430081170a96 0xcc42ba85650496 0x11dc2b5830b063e)) (q (w 0xa411c82530bd2 0x94e311849b0756 0x11da12bc31f0be1 0xc2c2a6832988a2) (w 0x17c612983ab09eb 0xde2129c2530a99 0x13c619884f10c3e 0x18062ca8211035d))) (q (q (w 0xba42ab8091031e 0x13c429184ed08d2 0x7ac09040918936 0xa40b382090422) (w 0x7c42f5808a83d7 0x26c16281d70196 0x7ac06e80df0126 0x8e404883670a92)) (q (w 0x9c422882e50bd2 0xc7c1258291051a 0x22e31380290652 0x15d2048c1ef09b9) (w 0xeac12983ad0116 0x17a42b586230be2 0x1c4167408b8756 0x376198854d0a82))))) (q (q (q (q (w 0x75e11c81e70ad6 0x3762b5823901b9 0x75e0eb814d03ea 0x86c0e986070419) (w 0x3742f680d5043e 0xa141ac842903ae 0xc7c125826d04e2 0x11cc23c844d0616)) (q (w 0xa4090860b0bd2 0x12041bb83af0756 0x12fa06ec08b0c46 0x16242a580eb0942) (w 0xcc42a685650afe 0x10a42b581d3863e 0xc7c125826d050a 0x11e422684510616))) (q (q (w 0xa408b85e908e6 0x188c24083af0756 0xc5c2d241d78116 0x11440e941eb8ad6) (w 0xa142188473089a 0x11e4185831f0496 0x3740b0811303d6 0xa4311808b03ae)) (q (w 0x11e2045c3af0756 0xeac2bb80dd863a 0x12cc2bb41d38116 0x74e0e9808b03af) (w 0xc4a0f5c09b037d 0x5a402b4253889e 0xba619c82ca859f 0xc4e248839b0359)))) (q (q (q (w 0x6b21acc30308e9 0x5542488441029e 0x113c18784748737 0xe341da430f8966) (w 0x81c0a643ad87aa 0xd6226ec2030853 0x183a1acc4510966 0xbca276c18f0c22)) (q (w 0x22278c0a50586 0x7d40a64523857e 0xcfc06641e783ce 0x87c0a980d301b2) (w 0x64408081ac81a7 0xa40e041538292 0xce425f45a5804e 0x181e147841a8be3))) (q (q (w 0x141a308c3df08ed 0x59c09145078a1e 0xbcc0e081bf0b4a 0x146c24446138146) (w 0x340d8450f8a1e 0x37228dc085017e 0x78c0d240dd8966 0x81c0f341a580e2)) (q (w 0x181230dc21d043e 0x61c0bf814d03ce 0xaa41c546058c36 0x17241c9461f8696) (w 0x17261b783888727 0x11d4311c4510a99 0x14e2313c31d0966 0xe22314c5330c26))))))) (q (q (q (q (q (q (w 0x9cc152c2a506da 0x18c630285508c5b 0xd36156834d0715 0xdac19fc33f070d) (w 0x18c41a6c34d0c5a 0x133c0d284650c52 0x3ac30184ff0a16 0x15fc0e281270446)) (q (w 0x18a6093825107ee 0x155430984650ae5 0x189c31481c5024e 0x1134225843b0872) (w 0x189e18e84b308ea 0x11d422780dd0ad6 0x48a314c31d0966 0x6f40df8161013e))) (q (q (w 0x98c176824e8c5b 0x23c13682270006 0xc8403180d106be 0xe241c580bd017e) (w 0x17ba022c2b3008a 0x7142a640d1807e 0x11d422882b38aae 0xce428745ef8966)) (q (w 0xe542a084fd03c6 0xffc2a680eb04ae 0x112c2f7858f0afe 0x12cc23a8451089a) (w 0x107c1fb856b063a 0x113422786290ab2 0x3741dc831d08ea 0x95e2c184b3024e)))) (q (q (q (w 0x41c20a8239076d 0xa7c096842304aa 0xc742f7412d805e 0x142c27382ca84ab) (w 0x150427f806d0672 0x164c0f38399017e 0x15fc075822307fe 0x163c2b585650b12)) (q (w 0x47404a818d0c46 0x86c0de81bf02a2 0xf641dc8127043a 0x113c22583df07aa) (w 0x11e423a843b04aa 0x186a20ac4b3063a 0x6942968541030a 0x135428284cf025a))) (q (q (w 0x13fc28c850b0986 0xffc0a6839909f6 0x15942bf80eb0446 0x692096c5890ad6) (w 0x2c02441a5899e 0x2f405c81c1003e 0x81c101812c8847 0xf541ec83b90b1e)) (q (w 0x113c225843707be 0x11e423a8255082a 0x11442a6831d0966 0x4b618e84b308ea) (w 0x2e212ac50b09fd 0xb7220ac0bd0016 0x113423b44c3865e 0x11e227ec3d509f7))))) (q (q (q (q (w 0x12be257850f87b2 0x2f405c80770b25 0x4b609682568bdf 0x964212850709ad) (w 0x87212bc02f053e 0x61c0a644d782c2 0x86c10f8203040e 0x142c27f86028a0f)) (q (w 0x6960758223034a 0x53227fc11d0379 0x1694004450b8406 0x2c00681aa8c07) (w 0x18c61ff82568c53 0x30406a4633893a 0x3560c7862c8183 0x6bc06a811f05c9))) (q (q (w 0x155a06ac127031e 0x18d62c6862d8392 0x24206ac21701aa 0x7242ab82e50236) (w 0x150208dc0d50b1a 0x159431bc57f0be2 0xc6c2c785890ad6 0x146c07e83110c73)) (q (w 0x87424d84b50bbe 0x244073818f02c2 0x6c42ca81f103e6 0x16340e48557031e) (w 0x48206ac0d50236 0x6bc05a818f003e 0x6ec01281208c77 0x101424841bb82ce)))) (q (q (q (w 0x183c2e1821e8c7b 0x17c42c4463f8122 0x17c62b585650afe 0x3e400f86390179) (w 0x224073814d05ca 0x84431d860f0102 0x18fc24d84ad096a 0x16340e485570406)) (q (w 0x49c06a81670376 0x5340ac806081ab 0x18e6256858e8377 0x18ee10382030c7e) (w 0x150424d84b50be1 0x53c07c8081043e 0x24430781af01ce 0x80c103863b029a))) (q (q (w 0x6f40c7831b0622 0x170a2f8c0d5031e 0x6d40c885c382c6 0x18d20dac21f035e) (w 0x177c0e045f18be2 0x18ee0c7851b031e 0x109231fc08905c1 0x85a2d1c4830b46)) (q (w 0x4b42c64641841a 0x6c2322c62d0c87 0x18fa323c437088a 0xe2a324c45d0576) (w 0xbc12c464b84f2 0x81c26b81bc8c9b 0x6ac10185c289af 0x135c048821b043e)))))) (q (q (q (q (q (w 0x18ea327c645031e 0x356322812d01aa 0x177c05e85970845 0x87c101814d030a) (w 0x24404280770436 0x63c26b81270c9e 0x88c31844238c8a 0x14b411182568c63)) (q (w 0x165c2c983ff0aca 0x15e22cbc57f0b12 0x165a1e4c3cd0792 0x15ac04a83c90936) (w 0xb922bcc0b9017e 0x177c05e81c1003e 0x15e42cbc18f010a 0x116c22e8423096a))) (q (q (w 0x356321864501aa 0x162429682230c65 0x15e61e485b50afe 0x80c0a681850ad6) (w 0x24410d821f0a0e 0x135e22d818f09ae 0x16c0638271059d 0x17ac0a6818d03b6)) (q (w 0x36426e8217037a 0x63c0d580f70022 0x1624318852c80b7 0x5a402f85b50afe) (w 0x8440488215037a 0x2c404a85df00b6 0x63c093809b013e 0xec2063c3c90936)))) (q (q (q (w 0xb3c0b4c2950522 0x124091815900ba 0x18a400f814d0356 0x82410182110426) (w 0x7042ca80b502ce 0x31e0c78127018e 0x15e402f802305c9 0x2cc0e085950426)) (q (w 0x15ac0c780c7015e 0x12d41c0838307f6 0x10d421b845b09ae 0x354188831b0be2) (w 0x4b409383770c86 0x47c0e0405f8c8a 0x17c422b858e818f 0x18e4096805f0846))) (q (q (w 0x7bc214405f80be 0x35610f821d03ca 0x2541728593017d 0x5dc29585ef013e) (w 0x35425984b50b0a 0x4403041db82e2 0x2bc05885df0362 0xc742c64291831e)) (q (w 0x14b20edc05f03b6 0xec14ac58902ee 0x165c05c80bf0bbe 0x11ac08d81c28793) (w 0x5dc294411b83b6 0x35425a83c88847 0x15021e4c05f02e2 0x16c25f81f10672))))) (q (q (q (q (w 0x49c2da85890afe 0x2bc04f809b0936 0x116c21a80950162 0x5c406a85df0ad6) (w 0x16c148829480b7 0x5a402b405b82e2 0x124080815900ba 0x7c09181ab0c52)) (q (w 0xfec10482070422 0x10dc22d85950382 0x63c05a8601031e 0x16fc31b858880af) (w 0x2040cc845b0b6a 0x6b40dd8294815f 0x46c10182070422 0x16c02b80b3015e))) (q (q (w 0x63c094812706ee 0x12d424d831b08d6 0xc4406a83830702 0xf2402f817103b6) (w 0x5c406a84ad0b1e 0x11442c6405780be 0x16c23a858c80b7 0x17e1ce810080b7)) (q (w 0x16e02d84b30b19 0x15c02d831d0c69 0x6c202bc0570c5a 0x6f202dc45b01fa) (w 0x59c0e040af82d6 0x6c2059c18f0b2a 0xc05640d58c2e 0x5840e140ad800a)))) (q (q (q (w 0x114425984748237 0x15c0e5854c82d3 0x76e02b854c8377 0x8460fb81e90299) (w 0x802148c07105d1 0x1632174c1470296 0x46c10e41bb8376 0x189c2ac411b840e)) (q (w 0xc7420f84af0b06 0xf7c02282948703 0x11d4227844b00ae 0x5c410f831d08f2) (w 0x10841cc4045825a 0x13e426a850104b2 0xb3427184e90a32 0x186c111853f00e2))) (q (q (w 0x5c42be85870ac6 0xf260d2857e8707 0x15941e4861b0a81 0x112c1c080450706) (w 0x11e41dc8475089a 0x5c4094812b063a 0x15ac0ed81bb025a 0x6ec18e8475089e)) (q (w 0x15c15981bb0966 0x15e230858c808b 0x4ae0f981b50435 0x402096c49d0b1d) (w 0xb3a008c01102b2 0xc042d040238046 0x6ee228860e836b 0x17620edc2ff0c91)))))))) (q (q (q (q (q (q (q (w 0x117431f42cf8072 0x7f60fe839a8703 0x95a118c4590461 0x524069425782ee) (w 0xe0e22884ec81a7 0x70a0fec45703f9 0x9bc2ce439b8c1a 0x95e1e782568793)) (q (w 0x68a069c1f501a5 0x3408041f581d6 0x67a210c1b101aa 0xffc24285210982) (w 0x45c1da442981d6 0x103c0ae8492886b 0x4fc0a78104881f 0x4641f182cf090b))) (q (q (w 0x15fc1118564859f 0x135e07881b0895f 0xf062bf83c10b11 0xf1e2b283c70afd) (w 0x138e2eb81150011 0x142a207c40f091d 0x87c10d817d030a 0x13b6103821c89d3)) (q (w 0x13e6274821102fa 0x644285c0150359 0x7f40b1814d02a6 0x4ae095821f0436) (w 0x54e0d5801101b1 0x96228cc5990729 0x55427745218536 0x11d20aac4950926)))) (q (q (q (w 0x4aa277c44f05fa 0x6fa095c1f308ae 0x1522295c0a90412 0x1422acc5570412) (w 0x904177405184fe 0x15e60c781ae8ac7 0x183a2bec45703e6 0x16222c3c45703e6)) (q (w 0xec22c9c58f0956 0xbec2d745978482 0x41c097459d8576 0xe5c2fa812e820f) (w 0xaec2b1410d821a 0x9ec11a412f85f6 0x1f42b1c2df05c2 0x11f424845a1800a))) (q (q (w 0xaec17e82de8923 0x17661e786148b6b 0x17ae0c3817f0299 0x12f22f7c24905e5) (w 0x8f413944bd8662 0x17c61138268847b 0x18062e0823704c9 0xed41d8816b0241)) (q (w 0x99c00782608243 0x185611b82608c1b 0xdee1bd85ad0595 0x125a285c50b035d) (w 0x2ac17a45ad82b6 0xb0c00446178486 0x12fe19884be8c4f 0x140628085d30591))))) (q (q (q (q (w 0xeca316c10f0379 0xc2c23a41d383a6 0xd84137835a8c63 0xd86150838886b7) (w 0x93a252c4a50b61 0x113c17045b1851a 0xfc04280be8c67 0x129618e84a48c6b)) (q (w 0x2f404780070091 0x13b2047c4150172 0x141c0f482110bd6 0x174c28f84868c6f) (w 0x18ee05180b88c73 0x16ca31fc0210499 0x9ca2d9c305013a 0x8ec2fb4643855a))) (q (q (w 0x17de25384748477 0x17ea322c0a305e1 0x22324c33503c6 0xebc091464f823e) (w 0x18da1d7c02902d6 0xec05f46378956 0x17de22585f68ca3 0x194e05185d705e5)) (q (w 0x93232ac3e909f5 0xb0c17982f1051a 0x196603b80088caf 0xc432dc0a10179) (w 0x17e00c805e8cbb 0x197e05c801d017d 0x122a330c00f017d 0x354080448b8a2e)))) (q (q (q (w 0x6ba28bc1b10203 0xf64239466388ba 0xb340cd83968ccb 0xec404583b28337) (w 0x16ac2cc819a8ccf 0x19a61c683a08337 0x19ae03f803b0169 0x12e61ea838d0971)) (q (w 0xbca057c16d015d 0x47c1d6466d8576 0x19c601281228cdf 0x11ca2cdc3ff0b35) (w 0xc1c308467387aa 0xc3411482da8c23 0x19de15884328ceb 0x19b233cc1fb09a5))) (q (q (w 0xac41c4466d8156 0xb6c00b82de8cf7 0x186233fc44f0cfb 0x1a060d581af0326) (w 0x37a0d0c4d10341 0x3cc0d540df82de 0x73c0f880ca82df 0x134602380ba839f)) (q (w 0xb82341c1f90925 0x183430a42298452 0x1a1626085028c2b 0xa36178828d05e5) (w 0xbc2343c31d0171 0x9ec170468985fa 0x11440d7468b85be 0x11c61ec84708d1b)))))) (q (q (q (q (q (w 0xbf4177802705e1 0xb04139468f8576 0x170417982f5050e 0x7c012830704ce) (w 0x170601a814084cf 0x11b2114c4590451 0x81410b46918a26 0x125632584948d27)) (q (w 0x1aa325c4ad070d 0x25c03b81930586 0x124620284908d2b 0x123a31ec4530c79) (w 0x9d413c82db087e 0xfc131443f88aa 0x1a661f084768d2f 0xed234dc2c30b5d))) (q (q (w 0xf7c120812104ce 0x22417f84de8243 0x137e16082f084cf 0x2f2134c2b104d1) (w 0x1a7e04f869d806e 0x113c350c31708e9 0x1a9608b81c08d47 0x1a9e044845d0361)) (q (w 0x194e00f80210ca5 0x1952354c26f06e5 0x1dc0d846ab863e 0x2f2356c45b01e6) (w 0x92431346af808e 0x106a313c2f505e2 0x5e42db416582ca 0x44c0bd81408b6f)))) (q (q (q (w 0xc7c22584768227 0x1ace00c80fe8d63 0x7fa35ac38d0869 0x2fa03ec2bf00fa) (w 0xdf20ffc047062a 0x1ad214ec29d01c6 0x81c316437d87ae 0x1ade18b83808d6b)) (q (w 0x23622e808d09ad 0x2f226bc223072d 0x111c0d846b98ca6 0x1af622886308d77) (w 0xb2a25fc4a1097d 0xa3c12546bf8662 0xd405a46c18766 0x1b1607781428d87))) (q (q (w 0x16e2363c1950379 0xa1c1c545b98636 0x1b2e01e80be8d93 0x8ca34dc0970d35) (w 0xc242d746cd8032 0xd2e1a584948d9f 0x1a2224ac44f0b69 0x117413345b58576)) (q (w 0x1a26184869a84cf 0x19d233cc45b0cf1 0x9dc21f467588b2 0x12462298490887f) (w 0x44a34dc4510a15 0xf7c358411387ba 0xf261a083c88d63 0x195a2d0c45d0b41))))) (q (q (q (q (w 0xc1674657800e 0x198600b8660859f 0x43227cc4ad09f1 0x127c324410d877a) (w 0x19260c986ac877b 0xb3a2d0c2bf0b41 0x127c2fd40398072 0x13c427182f2859f)) (q (w 0xe3e1c7844889c7 0xe5a2fdc27b0d99 0x8d2342c1a30d0a 0xe763458019073a) (w 0x1ab614d83ff0915 0x1622366c0350011 0x21432846d1825a 0x25c03b80b88ca3))) (q (q (w 0x117408086a68da7 0x22436541018112 0x1b562db821c8d4f 0x155c233c4670b05) (w 0x50c25b83dd0daf 0x7cc07886d5042a 0x16dc0b5813a842b 0x64410a46d58122)) (q (w 0x2340c780ad040a 0x2d407881ab03de 0xf435382ff062e 0xd74171408d8112) (w 0x4fc0c583f4815b 0x9401383b70276 0x191c0c986d50012 0x3c60f2845d0362)))) (q (q (q (w 0xc8c10ac23505c5 0x7cc22e847f04de 0xd9c2ba432383ca 0x155a323c54907eb) (w 0x1b562c686a788c6 0x122a36cc317013e 0xa6c1ff80e1066a 0x14f42bd820b0942)) (q (w 0x122e2a385850b16 0x15b42b786ad0ab5 0x38419a82cf06ce 0x11a429c453d893e) (w 0x1512299c53d0a66 0x14ce299854308d2 0x122c29984630aa9 0x1194089853a8917))) (q (q (w 0x14ce0f885390122 0x14cc0708335059d 0xb3e2a481dd07ea 0xc8c0488113071d) (w 0x2404a80930916 0xbfc22e82c70db2 0x6a40f881f303ba 0xc5418b80b101e2)) (q (w 0x163a049c089011a 0x27c245858d059e 0x24c15f80090132 0xbfc18a808d058e) (w 0x7c40f981dd062e 0x16dc09d40938162 0x19240798009004a 0x79404680b10126))))))) (q (q (q (q (q (q (w 0x24e3618008804b 0x9404680890c92 0x6c40c980928133 0x24e046808908ba) (w 0x32413783250429 0x2d2078c2bf00fa 0x3c2089c0250112 0x8d405640f188ba)) (q (w 0x11842318550815b 0x8560f984b683bb 0x37e216837101bd 0x8741408277042a) (w 0x37c25b421584da 0x854171827d04ea 0x81410e80ad04da 0xafc03e80f10186))) (q (q (w 0x44c09c80350012 0x26404980910b6e 0x7cc0f281f1004a 0x234044845d03de) (w 0x9618b82ff062a 0x15c203ec5c10011 0x15e40ee855308d2 0xbfc18b845d0112)) (q (w 0x4ea012c577004a 0x7fc11a40938222 0x6bc223868b05c2 0x266044845d02de) (w 0x224056c139017d 0x23403e40c3804a 0x37e09a80be80fb 0x50403e80470b41)))) (q (q (q (w 0x22401280df01e6 0x1f409980be80fb 0x1f601280890186 0xd42db80930299) (w 0x1f40d881930012 0x117404c81ef03ca 0x96012808d0112 0x163a03ec65f0011)) (q (w 0x394297408d893e 0x38c29240938a4e 0xe1a049c09301c2 0x8417a40998d92) (w 0xa9c13940c3803a 0x102c24740df855e 0x110c17140f1881e 0xa5c21940f3886e))) (q (q (w 0x44e19083728223 0xeca09ac3a90381 0x5be1c6811707ae 0x64e0a0800d0279) (w 0x32a0d8c45f0b05 0x6fa034c0690656 0x1382065c4470146 0x93417a41dd8146)) (q (w 0x3ec1d141ff8c4e 0x16e042805a81f7 0x8ac16e800b04c5 0x9d607584be842b) (w 0x9f628a84c10345 0xe02140c0210495 0x197c0d78681088e 0x7020d7c45d0112))))) (q (q (q (q (w 0x19c40df42978146 0x1acc1cf42a7837a 0x1142a542af8742 0x25c03c80ba859f) (w 0x4060c7810085c7 0x70a18ac43b0379 0x39c0a143238146 0xdc604180b88657)) (q (w 0xe0624184e50c11 0x9641cb802b0655 0x514085800084b3 0x51600782dc8217) (w 0x1aba195c30909a1 0x1cc000438f8612 0xf6c15882608003 0x54e0fd815287eb))) (q (q (w 0x6fa0fdc11f0769 0x77c0cf442d89ba 0x155c30285888887 0xd5c139445f8a82) (w 0x2440d54357868a 0xc6c33d448b8a9a 0xe341e9839e893f 0x3542ef842c89a3)) (q (w 0x13860c7845b00b6 0x87c10d82030b6d 0x8442db84ec89cb 0xe620f4c4e503d2) (w 0x19e40a9439987fe 0x5ec0c1814c82a7 0x1d603a80b889cb 0x13b615883f10861)))) (q (q (q (w 0x1502293c1970d49 0x63c352452f8666 0x7b4060814c8a67 0x7b629380088183) (w 0xf8c35284450869 0x14ee03180088a4f 0x1a7a272c4e50281 0x181c0b7453d8636)) (q (w 0x654272437d86fa 0x45c29386a504ba 0x12d430244e587e2 0x91612285268a87) (w 0xed2293c09b0171 0x181a2a2c3e10d82 0x89c131454782da 0x1ad404842a98552))) (q (q (w 0x24426e862c8aa3 0x11440c7868d01aa 0x15460c7855081ab 0x27c2a883830011) (w 0x35602b80d500c6 0x154421680ed0375 0x3560c7805701aa 0x60c27282810281)) (q (w 0x5b4303828f029a 0xf841d4843508ee 0x7040ca84450386 0x35606a854c81db) (w 0x155a0ddc3e108e5 0x189206ac46901aa 0x14041cb44e587c2 0x3761f080dc872f)))))) (q (q (q (q (q (w 0x502164c3930591 0xffc1644393890a 0x8ce11985f88593 0x160a242c31f0b51) (w 0x6ee0dd850188ca 0x1a92076c11701d9 0x15122a8c0ed0876 0x15442c14553822e)) (q (w 0x4922a8c2e708ca 0x4960a1813f02c2 0xb220b0c3eb09f5 0x84c36342c98446) (w 0x64c2f042138b6e 0x155c2a881170426 0x1194234858307c2 0xab41c5421380ae))) (q (q (w 0x1546155843289f7 0xfac2aac44d08e5 0x15b61f084788ab7 0x15da2b7c0950381) (w 0x15c232858301ba 0xb2619882c881bb 0x15c61f783e10b01 0x4422bdc1e7043d)) (q (w 0x78c244825907fa 0x199c20b857b0a82 0x62c23984370b06 0x139c12a84d90446) (w 0xcc430485d30a3e 0x3542c482c90ae2 0x37416480570426 0x12142b240d588ca)))) (q (q (q (w 0x35602b821301aa 0x45c21a825d0281 0x156c06a857e81bb 0x3562c780570426) (w 0x169a088c02b0175 0x35623080d50902 0x6ea109c0710a81 0xb2a06ac0d50896)) (q (w 0x15920ddc0eb0b8a 0xe5a12cc5f7063e 0xf542bf84af01d6 0x554197850104a2) (w 0x7e42f1821b02c6 0x1c412c854b0a82 0x55606a844b08e6 0x15fc25780eb0b95))) (q (q (w 0x152c280825107aa 0x554225847304b2 0x7cc2a6415581aa 0x976095854c84b3) (w 0x53423e81910625 0x58c12e854d03fa 0x112c239821b043e 0x129c0aa80d504b2)) (q (w 0x13ac26081f481ab 0x6f425d82a682ab 0xee4225862483fb 0x10ca06ac05701aa) (w 0x17ac11282730546 0x502112c39f08f6 0x10f4112425d8b6e 0x1014229863d0922))))) (q (q (q (q (w 0x137404a839a844b 0xc4e04d811a8593 0x842112c3e70449 0x17aa1cbc42b082e) (w 0xd1424b439f8922 0xf4c334434588f6 0x242f0807487cf 0x1d62ab80d10d3e)) (q (w 0x103a068c5df0179 0x148213cc48f04f2 0x3a40cf440f898a 0x12e03f804a81d3) (w 0x772028c01300a1 0x63c02d407f85fe 0x67e17f82e280b7 0x3720eec49d0b35))) (q (q (w 0x88c16640dd87c6 0xfb418f8478859b 0x15941f4857e85c7 0xfb6207813087d3) (w 0x1532207c421017d 0xeec2c144178426 0x5b41be43bb8afe 0x108608e814c86fb)) (q (w 0xf842a980270869 0x58e0b1814c8857 0x94a0b7c37d02dd 0x9c0e1425387be) (w 0x157c1e2855c804f 0x15402c437d8bb2 0x2641e4864280ab 0xc441a485b90716)))) (q (q (q (w 0x13741cd43c58952 0x119618b85f6887b 0x114c1f3405780ae 0x35402b856a87cf) (w 0xd0415e82da88fb 0x1e4366434188aa 0x51c0a4820c890b 0x12260e2854a841b)) (q (w 0xd5622a83550d05 0x156004803100a9 0xe12247c3110131 0x5f402a42a18542) (w 0x19f4108805100f2 0x124c078835505be 0x9cc23d82bd0682 0x123c1c5843f056e))) (q (q (w 0x1461a484550622 0x87202ac41d085d 0x6f2078c4dd02fa 0xe341fc4341823e) (w 0xff407383a70746 0x193421281310442 0x5de1288177005e 0x167a1aac03b0a45)) (q (w 0x15321c2c0bd010e 0x14c0044025804a 0x160c1df856487f3 0x97410186c6877f) (w 0x105424280bc87fb 0x123e11184bc887f 0xed2248c0a30d9d 0x1a1224bc24107c6))))))))) (q (q (q (q (q (q (q (q (w 0x127607583cb0446 0x12a615d82f905dd 0xec2262c45108e9 0x42408544d987be) (w 0x1c40d082908213 0x9c41e482b68217 0x19d413c41a184de 0xcf423d81a10562)) (q (w 0x6862b385bd057a 0xdac182833d0c95 0x3c410842798aea 0x7dc23a838b0342) (w 0x9e406a85bd0926 0x3c623d833d095a 0x12b42b383c500a1 0x3c41058251094a))) (q (q (w 0x9e4230827901aa 0x3e426e821a80a3 0xa82078c58703e6 0x10841db41a186da) (w 0x16ac16541f3871a 0xc041b6836083ef 0x3542ba420b84e6 0x187c10582798ad6)) (q (w 0x12b41a480510636 0x82c04c82728417 0x144256831b0c3e 0x46c05183748417) (w 0xadc1a582110626 0x12b41c380990716 0x13e431b820b00a2 0x144182827880a3)))) (q (q (q (w 0x26418880508133 0x7a4078812a80a3 0xd2413c4099895a 0x28c04740f180a2) (w 0x13e404c80f1060a 0x1441a4834f03d2 0x18c2028c4ad0416 0x14436a408f8896)) (q (w 0x2e204cc4ad011e 0xc9c1b940f18b9e 0x22095c2f505e6 0xec20f4c0ab014a) (w 0x632105c38d07aa 0x3a20a5c1490296 0x3941de40e983c2 0x9e622382ee83c3))) (q (q (w 0xe920bbc29f02ed 0x5b409a429187aa 0xa7e0a3811d0736 0x874150c1950bd5) (w 0x79c10d42a7854e 0xade25884748437 0xf9a15ec3e50aa9 0x1bc00042f5880a)) (q (w 0xb8e25882e28003 0x120a188c36906f1 0xcec1c343278802 0x2742ea433d86d6) (w 0xcdc1934349860a 0xec40b5841a864f 0xbf4319416b876a 0xd2e18383f2866f))))) (q (q (q (q (w 0x130a1a7c33106f1 0x45c1fd436180da 0x198a1b4c3b70762 0x8fc30a439b8112) (w 0x78c08543a587be 0x6be18b81ae8217 0x6a418b844f081d 0xafc03e43bd835e)) (q (w 0x11da1e2c317057f 0x3f41e286b700be 0x55c18b844f077a 0x2b42f4405f835e) (w 0x15ac2df831700be 0xe74170405f8a9a 0x17e02f858c815b 0x6be030828b00b1))) (q (q (w 0x79a145c4b10579 0x13340d3417d82fa 0x20c2a0833503c6 0x17a20d3c0e700da) (w 0xc5c2278229015a 0x2fa056c317057e 0x69c0568229801a 0x163c18b86a30936)) (q (w 0x191c11d40ad88ca 0x2407086530aea 0x1e410485590056 0x150405c8217017a) (w 0x162414d85e106e2 0xadc24d83b907d2 0x122415986a10bd2 0x2b40a781570b06)))) (q (q (q (w 0x40c07f839109fa 0x15dc18b854b089e 0x8a2056c199061e 0x2b618b80ad010e) (w 0x2dc02c807907f1 0x2b6056858c834f 0x167c05e84850171 0x178404386ca8453)) (q (w 0x8ee18b81b7017a 0x51c0a481570c81 0x4dc05f8087020a 0x17a411d831707d6) (w 0x4de2c680ad0332 0x2b409b81390bd1 0x3411441378b1a 0xe1405f4139862e))) (q (q (w 0x163409b8139062e 0xaec19b40ad815a 0x15ac056805e826f 0x2b62ff842c80bf) (w 0x2f209cc5ef0361 0xbfc33682298042 0x1e42e780090d4e 0x8ee02f856b002a)) (q (w 0xbfc170801901e1 0x15ac22c823b0576 0xec414982ee81e3 0xd0c0d782728477) (w 0x28c35341af86a6 0x160c088810c8567 0x8842ab85af0392 0xbfc0ed81010ac6)))))) (q (q (q (q (q (w 0x40c0cc845d0b7e 0x152c2bf82bb01ce 0x15ac02f80f10566 0x3417f80b68203) (w 0x17c1598101002a 0x6d413940b78ad6 0xaec1b582f08203 0x1ac06c80c88207)) (q (w 0x8405d406b8012 0x5240ab815900d6 0xbcc178810506de 0x6421d845d05ae) (w 0x158a035c1030576 0x40c035868b0202 0x69a035c0190576 0x15040f0852d0086))) (q (q (w 0xdcc0a7815701b2 0x1534082858f06c6 0x9b4137827f05e2 0x8d422e845505ae) (w 0x1ac2bb832b0ac6 0x642e780190576 0x9242f2404385fe 0x10a035c2bb05e6)) (q (w 0x17c07880b70b7e 0x39c34241018ad6 0x10c03682210afe 0x15ac02f80f1016e) (w 0xb5403541038202 0x1ac1dd810280d7 0x3c405b80430032 0x22035c56b00be)))) (q (q (q (w 0x155c27180790452 0xb5400c8101038e 0x17c07880b70086 0x642e7806b0ad6) (w 0xc8403180f28033 0x4cc1398009092e 0xa8c155800d003a 0x904097826104ca)) (q (w 0xf041dd82fb0b3a 0xbca006c3b9078e 0x1b442f940438b9e 0xd442a085770b1e) (w 0x24139807b068e 0x4e42a682470642 0x7a429982f305e2 0xb8416d80150d4e))) (q (q (w 0x560d882bb01ce 0x14740d1836108dd 0xe5428182550982 0x15342c786d107fe) (w 0x162400a845d08aa 0x740a0401581ce 0xf74124811905e6 0x1ee1a384fa80d7)) (q (w 0xa9403d833d04e5 0x64c0f481ec80f7 0xf7408b818b00d6 0xaec00a86a70362) (w 0x2dc00c800d0afe 0xbfc2b5805f01e2 0x76c2a6400d8ad6 0x2e2035c1c7002b))))) (q (q (q (q (w 0x155c17f80a3087e 0x2dc00c800d00d6 0x17a006c05f0ad6 0x36006857508c2) (w 0x137a00cc4610ae9 0xe34148405f86d6 0xc2c194406b889a 0x3c60418540816f)) (q (w 0x82a079c3170171 0x7fa080c38d03a6 0x10242a8410386de 0x25e04b82f2820b) (w 0x436136827106b9 0xe92088c2870571 0x13640b5826d0512 0x4be0b6814c8233))) (q (q (w 0x4d2099c30b0d31 0x4e6175829f0c0e 0x10cc218815d025d 0xbe403d412f839a) (w 0x12fc09485a280f7 0x128414d83cf0662 0xa8410c412987fe 0x55e258850e829f)) (q (w 0x5661e781750849 0x13a20bac44d0ce5 0x11e20bec61b02fa 0xe7a0c9c31907be) (w 0x10a0d1c17f0422 0x8d2021c0090492 0x69e16e82df08b2 0x68a0dac6390595)))) (q (q (q (w 0x6e417b41a38956 0x186413241c7888e 0x74e13686a88393 0x76e0cb80a50381) (w 0x16d20a2c0870289 0x19fc24a868f0a76 0x106a0f0c2bb05fa 0xf8c30041ed82da)) (q (w 0x7220ffc0470482 0x72618486890482 0x58a105c09d0179 0x18fa0a8c1cd02a2) (w 0x58e14682f304be 0x151400180350725 0xc2c239860b086e 0x15e210cc3e1063e))) (q (q (w 0x19c2ca4229839a 0x19622d80650452 0x7542bc80630b29 0xe34032844903a2) (w 0x183a032c45b031e 0x53407c83a102ba 0x19422d838d023a 0x63c03181c080cf)) (q (w 0x5740d941d180ce 0x6ce22d80f90742 0x7440d980af0299 0xe3403280670766) (w 0xf442b24065831e 0x47c2d283b480cf 0x194004818f071a 0x9240fd406580b6))))))) (q (q (q (q (q (q (w 0x7460ed80088367 0x63c02d856f0c05 0x7ca02dc0650756 0x9c420d4065815e) (w 0x24426941d588fe 0x31a0f9c45b09ba 0x2bc0f941fb813e 0x47c1db818f0682)) (q (w 0x7ca114c05b071a 0x19212fc5950166 0x142c0f2809103de 0x8a412f80630012) (w 0x16c22d818f09c2 0x18e05580c680b7 0xbd2032c1950b85 0x31e20284d10bf6))) (q (q (w 0x1392080c3d50201 0x129c04742298896 0x97e10385d0811f 0x25a0d0c3010341) (w 0x81c0f940978586 0x896255822483e7 0x4ba11dc2470475 0x27c35c412f82a2)) (q (w 0x5460938176813f 0x15020bbc4b5093d 0xc842dc410b8216 0xd2a130c4b502ee) (w 0x12c4305426588a2 0x2140d5427f87de 0x2f401081028357 0x2741a48305082a)))) (q (q (q (w 0xe1c13b83888043 0x9de125816a8207 0x1b120f5c19703d5 0x4e414042878082) (w 0x16dc12e828f01ba 0x6541d48477086a 0x37608b843b088a 0x12ea12ec0f50285)) (q (w 0xf7c0ec428185d2 0xa261ed824e83b3 0x18340a184270b2d 0x4920a1c3f1024a) (w 0x4961f881430482 0x1a720a1c4390d75 0x702147c0a10612 0x45c1fe4291831e))) (q (q (w 0xaae02085f08543 0x562020c04104b9 0xccc2b441598806 0x45c0b781bc84bb) (w 0xace2f7800882df 0xade2c482e30ac9 0x48215cc6590a2d 0xa3c0044121886e)) (q (w 0xaf618486350da6 0x65c34482c30c25 0xa3c1c784150012 0x98a147c0a30612) (w 0x104a014c029003e 0x19dc02082ab050e 0x12d4028818b07e2 0xa0405640418562))))) (q (q (q (q (w 0x2b626e85950386 0x18320a7c14f03f9 0xd7a0fec3db0482 0x9c41b681a10952) (w 0x68620e85db04da 0x10ba140c4b50a0d 0x81c107815d0342 0xac425a805109ba)) (q (w 0x5fe0bf82a682bb 0x5740bf84b50439 0x7f40a78543096a 0x12d418080410562) (w 0x1040ae82808083 0xac418081fd0a86 0x9a414482a88083 0x9b4001831b007e))) (q (q (w 0x9a20a7c041044e 0xb74127800b07b6 0xac4139833b042a 0x2e115830d0006) (w 0x5da0aec23f07e9 0x2c0ae80030b62 0x8ac34b830d0456 0xd7a005c2b1061a)) (q (w 0x12d4130838b0a86 0x57618d80510562 0x1624020814f0016 0x7c00e81c28017) (w 0x179c2ef80b8803b 0x16240ae830d0a7a 0xf6c02a40418016 0x51c0c381050812)))) (q (q (q (w 0x12d40288543015a 0x1460f4826d0562 0x91412f841d09d9 0x15613684b50316) (w 0x9bc136837502ed 0x61c1648122815b 0xc4c10e81c30012 0x15425a831b0d3e)) (q (w 0x1442ef80ad0412 0x15942c4800b0082 0x1060f181b48017 0xcac028c6890245) (w 0x8da02ac2e50012 0x15430b802903a6 0x28c0e080b30612 0x3dc0d54029831e))) (q (q (w 0x90c151812a815b 0x2cc18480550052 0xa60c780a30382 0x15619883350a6d) (w 0x6c2028c0510011 0x63c04884dd09fe 0xe6c01440b383de 0x2b40f98209031e)) (q (w 0x28c2ca402989ba 0x2cc23085750052 0x15342c4800b0aca 0x2ce31b85888053) (w 0x104207bc4b10835 0x113403583a1045a 0x3fc082c3d5071a 0x53e18584fc8257)))))) (q (q (q (q (q (w 0x9e08f80270cdd 0x1882076c42b01d9 0x51c1c6844d03aa 0x4ae02d812b0292) (w 0x4e20aec411055d 0x4ac0044139875e 0x181c136866f0462 0x129c1ea838d01ee)) (q (w 0x9c125412b82ea 0x47420c816d075a 0x13f417e82530256 0xf5406e816e804f) (w 0x14355823281bb 0x754224814f058a 0x9b4138815d0292 0x9c02d80af01ee))) (q (q (w 0x129c1c6866701ba 0x2be22683d502ea 0x3fc136800304ed 0x12e403585f902b6) (w 0x3fe1ea838d089a 0x181c1da81b90169 0x5c007815d028e 0x199c02d844d045e)) (q (w 0x5d425383d5071a 0xa7c20d401781ba 0x5c11985df04da 0x9c02d86ab01fe) (w 0x129c1c6866701ba 0x2bc22683d502ea 0x5ac14981c6802f 0x2bc00b8139076a)))) (q (q (q (w 0x199c14584fd01ba 0x5e2ab83d5071a 0x5e00b81d702e9 0xc5421a85470765) (w 0xf840ec8027886e 0xf84013405b822e 0xbac0764027822e 0x6f40e18445086a)) (q (w 0x2be1f08477022e 0x1a94058c0b10541 0x5b43038435088a 0x9c05783e108ee) (w 0x2c423b405b80b6 0x16c09a83e1004e 0x9e2ab83e1022e 0x146202dc3ff0701))) (q (q (w 0xbc1f640af81d6 0x1284198805a805f 0x2c6259819280b7 0x153206ec1210c21) (w 0x29c2f740ed86b2 0xb340aa854a814f 0x63207fc2cf0aca 0x95a08ec61b01a6)) (q (w 0x14d429885250446 0x137421d84fe8243 0x12cc0698475023a 0x2401d812101a7) (w 0x2fc32f80b9012a 0x3fc03680710a4e 0x15ac1ff81690a9a 0x171c069841681ff))))) (q (q (q (q (w 0x2542f080eb0076 0x1a1c2a584af017e 0xb3c2ab80170a4e 0x171a01dc54d004e) (w 0x1b42a584af01d6 0x126c262854d0076 0x9c167801701fe 0x2c42ab830f0ad6)) (q (w 0xee18e80170afe 0x162401d84a50b1d 0x2c610384fe8077 0x133c069c25509ad) (w 0x4760f482b281ff 0xf7c18382410231 0x76a08cc611086e 0x175a045c0970116))) (q (q (w 0x105408e8009023e 0x28c18585570116 0x16c2c7408b8aae 0x2c404840978aca) (w 0x1642048c18f0706 0x3cc05f865f012a 0x14a204ac083062e 0x178c0be8171005e)) (q (w 0x14e4038849c805f 0x163c06a84a7005e 0xbe07582750446 0x141404a84230849) (w 0x10a40f180af0a72 0x119424d857307fe 0x1502058c56b0d46 0x13cc14e852d012a)))) (q (q (q (w 0x10a40f183ff015e 0x2c41b3856b0942 0x1a8a058c29b005e 0x15ac23580b10b4e) (w 0x193c0e140b1805e 0x26e04d81eb082a 0x2c42a48209062e 0x15941be802f0ad6)) (q (w 0x2c623e858e805f 0xffc075851909e5 0x150404a829481e7 0xde419a83ff084a) (w 0x256250829b01e6 0xe6411080f105b9 0xcd404a85050b32 0x3ac14d8379065e))) (q (q (w 0x25618b80f30942 0xd9c32385590135 0x15ac1be8317012a 0x159401780b10252) (w 0x155c00b85890116 0x5c2bf808b0aea 0x22e358858e805f 0x1c42a0831f00e9)) (q (w 0xffc25083310992 0x5c2c4802f0afe 0x22c01782530ad6 0xbe013854b005e) (w 0x11440fd80910571 0x5c017854d031e 0xae2013c557004e 0x15da017c18f03f6)))))))) (q (q (q (q (q (q (q (w 0x11e2013c0270076 0x155c00b81170432 0x152a01dc02707b2 0xadc2bf845f034a) (w 0x153420f80170ad6 0x9c1ec803b0c16 0x1994225844f0b1e 0x5e01384b1004e)) (q (w 0x15fa013c4b30ad9 0x18ac00b403b89fa 0xe642fa861c80eb 0x55c05f85890056) (w 0x1b403780730212 0x3fc0fa80e90886 0xf2c11180eb0616 0x5c0e2856500ea))) (q (q (w 0x15fc0a7807480df 0x23c2c7406f80de 0xea037c07500de 0x9a01dc577012e) (w 0xc2c01d40278606 0x152c03a8229004e 0xc2c0ab402780de 0x9e013858900ea)) (q (w 0x1d201dc4510d31 0x1be013854d06b2 0x15fc2c4805b0ac1 0xc2c05b84fd07b2) (w 0x9c2a680750d7a 0x9e2b2806f0aee 0x46421b81c90249 0x4cc02381ff0072)))) (q (q (q (w 0xf7c1638017036e 0x1d401383070076 0x9c00b81b701ba 0x9c183865500ea) (w 0x94c2b5402780ea 0xc3c2b54039804e 0x11a400b403b804e 0x1be2588470808f)) (q (w 0x1ce01384ef0ad5 0x41411d814701ed 0x341c683d50202 0x113c17e806f0576) (w 0x1d625380270ad6 0x8d40e980a70bc9 0x19fc03984b300ea 0xaec17e849503c2))) (q (q (w 0x9c2b580470aea 0x126423740478072 0xb4c227806e80e7 0x1be013856b008e) (w 0x6bc08682b500c1 0x14142128171052a 0x15dc03983ff0536 0x129c25985a70a96)) (q (w 0xf0c00780130d32 0x113c235857f0ac6 0xb4c19780390aca 0x9c2b582d905a2) (w 0x1bc2c4804704f6 0x15ac16984fd0936 0xb4c23a8047004e 0x9c2b5844f008e))))) (q (q (q (q (w 0x9c351856a801f 0x1e404380428027 0x3c09b82fd0576 0x2fa021c0270ad6) (w 0xa54319865f06aa 0x14142a084250106 0x122421480af03c6 0x163c2c483ff0a96)) (q (w 0x16fc0a186b6808f 0x162414d80470a9a 0x126c006856b0962 0x1a6402b854b0796) (w 0x113c00b803b0aee 0x15fc01c85650ad6 0x9c006800f00d6 0xc5c02185750026))) (q (q (w 0x22006c0270ad6 0x6c06d400f8cba 0x82c36981cf0012 0x1f2009c09d082a) (w 0x2040f886d30c52 0x1a342a640178bba 0xe60f8854c804f 0xee07c81ef0359)) (q (w 0x1532021c09d0171 0x16542a640478a16 0x1ae0f2854c80c3 0x1532037c1ef0a99) (w 0x1dc2a640738112 0x1de042854c80eb 0x153203cc4570a99 0x63c2a6407d88ba)))) (q (q (q (w 0x20e0cc82008103 0x1532042c1a90a99 0x3e42a640878322 0x22e07e854c8113) (w 0x1532048c60f0a99 0x146c2a640958c52 0x26e2be854c812f 0x153204ec69b0a99)) (q (w 0x1a542a640a78d02 0x2c635e854c815f 0x153205bc2e50a99 0x1b4c2a640b984ce) (w 0x376328854c817f 0x1532074c5330a99 0xe6c2a640eb82a6 0x3ce0f9854c81e3))) (q (q (w 0x153207bc27f0a99 0xa442a640f984ca 0x3fe0d5854c81fb 0x1532080c2bd0a99) (w 0x2b42a6402f805e 0x4e009854c815b 0x153200bc0170a99 0xce4020403b8076)) (q (w 0x41608d821a8083 0x159a064c3250191 0xa142e44109894a 0x15da010c0210692) (w 0xa6c1a7408d811a 0x4661828644821b 0xc601880a10169 0x46e12d82830479)))))) (q (q (q (q (q (w 0x62000c0010595 0x354084411d8132 0x47404c857500ae 0x16402980cc80af) (w 0x97429f405381ae 0x324057405580aa 0x29c004803900d6 0x10c00a80b900fa)) (q (w 0x197a01cc07305fe 0x1b5202cc2ff00e6 0xc1431d806b81da 0x1ce2ba80770aee) (w 0x15dc18280bf0011 0x1aa039c57500e6 0x1cc2bb8305013e 0xa42a7406b8aea))) (q (q (w 0x34a039c3cd07a2 0x182424584e701ce 0x242b5857f00ea 0x1d4004407380e6) (w 0xcbc075805480fb 0x107c014807d00e6 0x3c402484e9096e 0x81c079806f012a)) (q (w 0x204051806109ba 0x152c23583770aae 0x3f42ab40298902 0x7e01480a1003e) (w 0x3f4030820700a1 0xfc01b85570146 0x1ac2ba8463003e 0xa603780ac803f)))) (q (q (q (w 0x1a9c04080630361 0x2d201bc0b70aea 0x118c2ab803f8146 0x7e2ba801f006e) (w 0x204023802f0361 0x7c2c7825900f2 0x26c353402f8d4e 0x1a9c26e8060806f)) (q (w 0x24435340478112 0x1d400480a1008e 0xbc12c807900ee 0xdc2ba801f0b1e) (w 0x3fa00fc01f0b1e 0x14bc2b5402f8116 0x6c405180e8806f 0x7e2ba801f0d4e))) (q (q (w 0x15fa023c0f90b19 0xddc012856b00b6 0x1ac00f80470aca 0x582012c5890aea) (w 0x7c012858d0616 0x23c2c640258aea 0x15d400f80250b1e 0x9407b858c804b)) (q (w 0x7c2c64025803e 0xe602c8038803f 0xc2c05f80dd001d 0x24c1bd856a801f) (w 0x52c034404780aa 0x81400980db0d26 0xb041b1803b008e 0x6c0b180c3088e))))) (q (q (q (q (w 0x28432f80bd00da 0x40405f83f70012 0x58a009c039002e 0x3401380bb088e) (w 0x4a00dc4f50616 0x188c27a808f0616 0x2c4258849b001a 0x4441314013801e)) (q (w 0x46a013c2ed03a6 0x3140138279065a 0x21c1fb840d0022 0x25400d8441088e) (w 0x13d404e802f01fe 0xa4002800f001a 0x541ad80770086 0x12c400b808f0cc2))) (q (q (w 0x9e2002c30b0162 0x104413681d3049a 0xfdc2228085074e 0x10c0028101012e) (w 0xc03b80290cc2 0x13d431184b10026 0x34185808f0162 0xddc2ba8025003e)) (q (w 0x1634230800580d6 0x460068500801f 0x152a002c005001e 0x34233400f806a) (w 0x159414785568027 0x4e00885750026 0x27c32b84150011 0x1b5c185800d0146)))) (q (q (q (w 0x9440088575001a 0x7400440118026 0x67c32d80088027 0x46008858c802b) (w 0x31a00bc13f0a95 0x341b4401b88a6 0x760c0854a801b 0x152a00fc1830a95)) (q (w 0x5e42a5402581de 0xa60c4854a804f 0x152a017c18b0a95 0xf742a5403587ae) (w 0xee0bd854a8073 0x152a01ec03d0a95 0x43c2a540338066 0x11e08b854a8087))) (q (q (w 0x152a028c0f50a95 0x4f42a54055822a 0x16e09d854a80b3 0x48a030c1410a95) (w 0x49c0244063824e 0x1e00380528093 0xed2029c41f02a1 0x10c0f34069808e)) (q (w 0x2a410481c3042e 0x1be01e81d080d7 0x7e00f803b0299 0x162009c01301a1) (w 0x2ac0e1403b80a2 0x194c00a405180aa 0x11c2eb40038006 0x7a00ac0a30922))))))) (q (q (q (q (q (q (w 0x7e14b8061032a 0x18a02cc04700dd 0x2940ed81bf02ce 0x1940304063832e) (w 0x5e00b81c30382 0x72c03883330375 0x16ec112801a80c3 0x1a9a00dc405072e)) (q (w 0x15dc251808d0166 0x68c1e9801a80cb 0xb1c030857f0362 0x15e02b80648037) (w 0xc1400c40618da2 0xcfc041406f80ca 0x840e68273041a 0x1bc10f82a50206))) (q (q (w 0x6402b80650936 0x163a010c061005e 0x464010407380ae 0xab4139836b0582) (w 0xbc10f821d025e 0x184032849b0072 0x42a010c0190362 0xa940108045069a)) (q (w 0x126c00c856b00de 0x86039806500c2 0x126c010807b0031 0x66002806100ca) (w 0x194096800b0d4d 0x2e00c825100ae 0x3e007803d0011 0x6602a803300b5)))) (q (q (q (w 0xc42010c2210979 0x1c4020402f8532 0xa410b40338016 0x28c02c8016807b) (w 0xd41c681b3008e 0xb40b98130802f 0xd9413580010996 0x1afc0ef819d005e)) (q (w 0x43414d8159090e 0x16ac28a84c7064e 0x144c27b850d0932 0xf3423685110a12) (w 0x619881cb0016 0x16a009c4150025 0x7421d800f0b5a 0x11c21e829703b6))) (q (q (w 0x7e423185570146 0x9c42c7847b06ae 0x5c2bf402d8362 0xdfc35381dd005f) (w 0xa6c005856b0662 0xb60d8802d0b12 0x17343538017095d 0x2c2b580370426)) (q (w 0x11c10483228083 0x6c414d8040808b 0xeda016c02d0b12 0x175c22282f70526) (w 0x91c0518047052e 0x9cc0d886a70083 0x1a42016c565005a 0x17f426a84db0336))))) (q (q (q (q (w 0x15fc25782f70472 0x28c02380170bae 0x15e00586a70362 0x6c402b804506e5) (w 0x9b41bb856b0d4e 0x142016c02d04de 0xb42c440458412 0x76c007402d8aca)) (q (w 0x7e01c8047003e 0xb401cc6a70362 0xd8c02b8588805b 0x10ec1a240518072) (w 0x1340ad8297000e 0x137410180550032 0x7e401e80290c5e 0x173c05a85ed0d4e))) (q (q (w 0x38c296862f0096 0xcc42c781f9065e 0x9c2f680c0800f 0x1a9c0358045003a) (w 0xcc42c780070a92 0x18240174007865e 0x16ac23185570362 0xa6c003837909e6)) (q (w 0x14401c800b0b12 0x1e2b58565005a 0xc8c10b80430421 0x163c29685590052) (w 0x155c01980e101ca 0x118c01680070a82 0x5c1e340078ad6 0x118c00383bf0aae)))) (q (q (q (w 0x57c073827c800f 0x10f40c2840b009a 0x14c29680a303f2 0x1624288850908a6) (w 0x11ac2b2851309b6 0x2c2368515098e 0x65c24640178396 0x13400480d90586)) (q (w 0x10f40be866b0062 0x28c00b806d03f2 0x114c029852d071a 0x136c2c485110a12) (w 0x131c23585650a26 0x72c005846d0a2a 0x156408240178aae 0x12dc00085490152))) (q (q (w 0x1c1bb846b0b1e 0x62b285890aae 0x1484036802b007d 0x5c2bf84af093a) (w 0x15942ab85890002 0x72c236851309b6 0x60d8800b000e 0x143401b821303ed)) (q (w 0x2c00381cb08da 0xac08340018002 0x17b400480b503b6 0x3ec1d181b301ce) (w 0x10f41c683d3080e 0x123c010857f0362 0x131c051845f0b26 0x107c236850d0a2a)))))) (q (q (q (q (w 0x72c0008557019e 0x2e2b280070016 0xcc2c785930035 0x4005841f0a82) (w 0xea000c463000e 0xecc123800902ca 0x11c03481b303b6 0x15aa003c035071a)) (q (w 0x15d2005c0110002 0x442b585770002 0x5e00f85748003 0x6605281970859) (w 0x16c12480250011 0x7b4007801d001a 0xc8c0ed843d088a 0x28c00a8041052e))) (q (q (w 0x1184008400d808e 0x562318010801f 0x5c2ba80070019 0x6c400a800f0aae) (w 0x1a9c00840078022 0x2007c28f001b 0x51405d400185fe 0x74c08985e7034e)) (q (w 0xaec03f8003051a 0xddc00580a305fe 0x4a001c00d001e 0x32c0cb85b30002) (w 0x15da000c2090a56 0x13c02e40038006 0x91c0c2802304e6 0x13c4031801903b6)))) (q (w 0x27c024800901be 0xc1402f8415017a 0x28c00780070006 0x340518001001a) (w 0x3c033800f05ce 0x11842ba8011000e 0x50022 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2570404 : (runProg 5 (evenMask 217) (s2570404,get4 s2570404 0) p2570404).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h32 h44 h58 h59 h63 h80 h92 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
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
  have u76 := (R (R (R Z3939 u12 12) u63 63) u127 127)
  have u17 := (R (R Z4015 u63 63) u127 127)
  have u81 := (R (R Z4016 u63 63) u127 127)
  have u96 := (R (R (R Z4078 u32 32) u63 63) u127 127)
  have u33 := (R (R Z4101 u63 63) u127 127)
  have u97 := (R (R Z4102 u63 63) u127 127)
  have u53 := (R (R Z4160 u63 63) u127 127)
  have u117 := (R (R Z4161 u63 63) u127 127)
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1551,Z2767,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u76 Z497 76),(R u101 Z1939 101),Z3158,(R u76 Z497 76)⟩,⟨(R Z932 u81 81),Z2254,Z3782,(R Z932 u81 81)⟩,⟨(R u96 Z1219 96),Z2473,Z4150,(R u96 Z1219 96)⟩⟩,⟨⟨(R u65 Z118 65),Z1712,Z2875,(R u65 Z118 65)⟩,⟨(R u76 Z547 76),Z2042,Z3278,(R u76 Z547 76)⟩,⟨(R Z983 u81 81),(R u101 Z2304 101),Z3879,(R Z983 u81 81)⟩,⟨(R (R Z1311 u25 25) u58 58),Z2589,(R (R Z1311 u25 25) u58 58),(R (R Z1311 u25 25) u58 58)⟩⟩,⟨⟨Z183,Z1799,(R u121 Z2941 121),Z183⟩,⟨Z647,(R u121 Z2102 121),Z3339,Z647⟩,⟨(R Z1040 u92 92),Z2361,(R (R Z3960 u63 63) u127 127),(R Z1040 u92 92)⟩,⟨(R (R Z1391 u92 92) u123 123),Z2658,(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩⟩,⟨⟨(R Z405 u80 80),Z1865,(R u59 (R u57 Z3002 57) 59),(R Z405 u80 80)⟩,⟨Z781,Z2167,Z3707,Z781⟩,⟨(R u85 Z1156 85),Z2381,Z4111,(R u85 Z1156 85)⟩,⟨Z1518,Z2682,Z1518,Z1518⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u96 Z1585 96),Z2795,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u76 Z501 76),(R u101 Z1987 101),(R (R Z3183 u58 58) u61 61),(R u76 Z501 76)⟩,⟨Z941,(R u76 Z2258 76),Z3829,Z941⟩,⟨(R u96 Z1225 96),(R Z2486 u80 80),(R (R Z4164 u63 63) u127 127),(R u96 Z1225 96)⟩⟩,⟨⟨(R u65 Z130 65),Z1752,Z2906,(R u65 Z130 65)⟩,⟨Z557,Z2048,Z3304,Z557⟩,⟨Z1000,(R u101 Z2317 101),Z3908,Z1000⟩,⟨Z1319,Z2593,Z1319,Z1319⟩⟩,⟨⟨Z190,Z1811,(R (R u121 Z2945 121) u123 123),Z190⟩,⟨(R Z668 u69 69),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3521,(R Z668 u69 69)⟩,⟨(R u85 Z1062 85),Z2367,(R (R Z3980 u63 63) u127 127),(R u85 Z1062 85)⟩,⟨Z1403,Z2662,Z1403,Z1403⟩⟩,⟨⟨(R u65 Z450 65),Z1870,(R u59 (R u57 Z3015 57) 59),(R u65 Z450 65)⟩,⟨Z894,(R (R Z2192 u41 41) u44 44),Z3713,Z894⟩,⟨(R u85 Z1167 85),Z2391,Z4122,(R u85 Z1167 85)⟩,⟨(R u96 Z1530 96),Z2687,(R u96 Z1530 96),(R u96 Z1530 96)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u96 Z1636 96),(R Z2803 u117 117),(R u65 Z67 65)⟩,⟨Z512,(R u101 Z1997 101),Z3206,Z512⟩,⟨Z968,(R u76 Z2262 76),Z3862,Z968⟩,⟨(R u121 Z1268 121),Z2541,(R u121 Z1268 121),(R u121 Z1268 121)⟩⟩,⟨⟨(R u76 Z172 76),Z1758,Z2910,(R u76 Z172 76)⟩,⟨(R u76 Z600 76),Z2054,(R u96 Z3308 96),(R u76 Z600 76)⟩,⟨Z1015,Z2341,Z3943,Z1015⟩,⟨(R Z1338 u92 92),(R Z2641 u123 123),(R Z1338 u92 92),(R Z1338 u92 92)⟩⟩,⟨⟨(R Z298 u69 69),Z1818,(R u121 Z2976 121),(R Z298 u69 69)⟩,⟨Z716,Z2148,Z3569,Z716⟩,⟨(R u85 Z1104 85),Z2372,Z4055,(R u85 Z1104 85)⟩,⟨(R u85 Z1482 85),Z2667,(R u85 Z1482 85),(R u85 Z1482 85)⟩⟩,⟨⟨Z478,(R u101 Z1895 101),(R Z3099 u123 123),Z478⟩,⟨Z923,(R Z2219 u123 123),Z3758,Z923⟩,⟨Z1182,(R Z2429 u127 127),Z4130,Z1182⟩,⟨(R u96 Z1538 96),Z2692,(R u96 Z1538 96),(R u96 Z1538 96)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u96 (R Z1654 u92 92) 96),Z2851,(R u65 Z71 65)⟩,⟨(R u76 Z543 76),Z2016,Z3210,(R u76 Z543 76)⟩,⟨Z972,Z2266,Z3875,Z972⟩,⟨Z1288,(R Z2567 u58 58),Z1288,Z1288⟩⟩,⟨⟨Z177,Z1765,(R u121 Z2933 121),Z177⟩,⟨(R (R (R u76 Z614 76) u80 80) u92 92),Z2061,Z3321,(R (R (R u76 Z614 76) u80 80) u92 92)⟩,⟨Z1031,Z2348,Z3951,Z1031⟩,⟨Z1381,Z2647,Z1381,Z1381⟩⟩,⟨⟨(R Z400 u80 80),(R Z1844 u44 44),(R u121 Z2980 121),(R Z400 u80 80)⟩,⟨(R Z723 u80 80),Z2161,Z3656,(R Z723 u80 80)⟩,⟨(R u85 Z1108 85),Z2376,Z4103,(R u85 Z1108 85)⟩,⟨(R u85 Z1493 85),Z2678,(R u85 Z1493 85),(R u85 Z1493 85)⟩⟩,⟨⟨(R u76 Z489 76),(R u101 Z1934 101),(R (R Z3103 u92 92) u123 123),(R u76 Z489 76)⟩,⟨Z927,Z2250,Z3763,Z927⟩,⟨(R u96 Z1213 96),(R Z2456 u44 44),Z4144,(R u96 Z1213 96)⟩,⟨(R u96 Z1542 96),Z2698,(R u96 Z1542 96),(R u96 Z1542 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u96 Z1580 96),Z2768,(R u65 Z19 65)⟩,⟨(R u76 Z498 76),Z1957,(R (R Z3179 u58 58) u61 61),(R u76 Z498 76)⟩,⟨(R Z933 u81 81),Z2255,Z3783,(R Z933 u81 81)⟩,⟨Z1221,Z2478,(R (R Z4153 u63 63) u127 127),Z1221⟩⟩,⟨⟨(R u65 Z126 65),Z1726,Z2882,(R u65 Z126 65)⟩,⟨(R u76 Z548 76),Z2043,Z3281,(R u76 Z548 76)⟩,⟨(R Z985 u81 81),(R u101 Z2310 101),Z3881,(R Z985 u81 81)⟩,⟨(R (R Z1312 u25 25) u58 58),Z2590,(R (R Z1312 u25 25) u58 58),(R (R Z1312 u25 25) u58 58)⟩⟩,⟨⟨(R u76 Z184 76),Z1800,(R u121 Z2942 121),(R u76 Z184 76)⟩,⟨Z657,(R u121 Z2106 121),Z3509,Z657⟩,⟨(R Z1041 u92 92),Z2362,Z3965,(R Z1041 u92 92)⟩,⟨(R (R Z1392 u92 92) u123 123),Z2659,(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩⟩,⟨⟨(R u65 Z434 65),Z1866,(R u59 (R u57 Z3003 57) 59),(R u65 Z434 65)⟩,⟨Z786,Z2168,Z3708,Z786⟩,⟨(R u85 Z1157 85),Z2382,Z4112,(R u85 Z1157 85)⟩,⟨Z1519,Z2683,Z1519,Z1519⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u96 Z1587 96),Z2797,(R u65 Z63 65)⟩,⟨Z502,(R u101 Z1988 101),(R Z3184 u58 58),Z502⟩,⟨Z944,(R u76 Z2259 76),Z3830,Z944⟩,⟨(R u96 Z1226 96),(R Z2487 u80 80),Z4165,(R u96 Z1226 96)⟩⟩,⟨⟨Z141,Z1753,Z2907,Z141⟩,⟨Z558,Z2049,(R u96 Z3305 96),Z558⟩,⟨Z1006,(R u101 Z2320 101),Z3915,Z1006⟩,⟨(R Z1335 u92 92),Z2630,(R Z1335 u92 92),(R Z1335 u92 92)⟩⟩,⟨⟨Z284,(R Z1813 u97 97),(R u121 Z2973 121),Z284⟩,⟨(R Z669 u69 69),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3524,(R Z669 u69 69)⟩,⟨(R u85 Z1066 85),Z2369,(R (R Z4033 u63 63) u127 127),(R u85 Z1066 85)⟩,⟨Z1409,Z2663,Z1409,Z1409⟩⟩,⟨⟨Z455,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3052,Z455⟩,⟨Z898,Z2205,Z3715,Z898⟩,⟨(R u85 Z1168 85),Z2409,(R (R Z4123 u63 63) u127 127),(R u85 Z1168 85)⟩,⟨Z1532,Z2688,Z1532,Z1532⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u96 Z1641 96),(R Z2804 u117 117),(R u65 Z68 65)⟩,⟨(R u76 Z539 76),(R u101 Z1998 101),Z3207,(R u76 Z539 76)⟩,⟨Z969,Z2263,Z3863,Z969⟩,⟨(R u121 Z1271 121),(R (R Z2562 u49 49) u58 58),(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩,⟨⟨Z173,(R Z1760 u97 97),Z2911,Z173⟩,⟨(R u76 Z606 76),Z2055,(R u96 Z3309 96),(R u76 Z606 76)⟩,⟨Z1018,Z2342,Z3945,Z1018⟩,⟨Z1339,(R Z2642 u123 123),Z1339,Z1339⟩⟩,⟨⟨Z331,(R Z1839 u44 44),(R u121 Z2977 121),Z331⟩,⟨(R Z718 u80 80),Z2154,Z3570,(R Z718 u80 80)⟩,⟨(R u85 Z1105 85),Z2373,Z4062,(R u85 Z1105 85)⟩,⟨(R u85 Z1487 85),Z2674,(R u85 Z1487 85),(R u85 Z1487 85)⟩⟩,⟨⟨Z479,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R Z3100 u92 92) u123 123),Z479⟩,⟨Z924,(R Z2220 u123 123),Z3759,Z924⟩,⟨Z1189,(R Z2432 u127 127),Z4131,Z1189⟩,⟨(R u96 Z1539 96),Z2693,(R u96 Z1539 96),(R u96 Z1539 96)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u96 (R (R Z1655 u80 80) u92 92) 96),(R (R Z2856 u117 117) u127 127),(R u65 Z115 65)⟩,⟨(R u76 Z544 76),Z2028,Z3264,(R u76 Z544 76)⟩,⟨Z979,(R u76 Z2267 76),Z3876,Z979⟩,⟨Z1302,Z2580,Z1302,Z1302⟩⟩,⟨⟨(R u76 Z178 76),Z1773,(R u121 Z2934 121),(R u76 Z178 76)⟩,⟨(R (R u76 Z615 76) u92 92),(R u121 Z2093 121),Z3322,(R (R u76 Z615 76) u92 92)⟩,⟨(R Z1036 u92 92),Z2356,Z3954,(R Z1036 u92 92)⟩,⟨Z1384,Z2649,Z1384,Z1384⟩⟩,⟨⟨(R Z401 u80 80),Z1850,(R u121 Z2981 121),(R Z401 u80 80)⟩,⟨(R Z771 u80 80),Z2164,Z3658,(R Z771 u80 80)⟩,⟨(R u85 Z1109 85),Z2378,Z4104,(R u85 Z1109 85)⟩,⟨Z1496,Z2679,Z1496,Z1496⟩⟩,⟨⟨Z492,(R u101 Z1936 101),(R u121 Z3137 121),Z492⟩,⟨Z928,Z2251,Z3776,Z928⟩,⟨Z1215,(R Z2458 u44 44),Z4145,Z1215⟩,⟨Z1543,Z2699,Z1543,Z1543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u96 Z1582 96),Z2790,(R u65 Z21 65)⟩,⟨(R u76 Z499 76),(R u101 Z1985 101),(R (R Z3180 u58 58) u61 61),(R u76 Z499 76)⟩,⟨(R Z934 u81 81),(R u76 Z2256 76),Z3827,(R Z934 u81 81)⟩,⟨(R u96 Z1222 96),Z2482,Z4162,(R u96 Z1222 96)⟩⟩,⟨⟨(R u65 Z128 65),Z1750,Z2885,(R u65 Z128 65)⟩,⟨Z554,Z2045,Z3302,Z554⟩,⟨(R Z988 u81 81),(R u101 Z2311 101),Z3896,(R Z988 u81 81)⟩,⟨(R (R Z1313 u25 25) u58 58),Z2591,(R (R Z1313 u25 25) u58 58),(R (R Z1313 u25 25) u58 58)⟩⟩,⟨⟨(R u76 Z185 76),Z1801,(R u121 Z2943 121),(R u76 Z185 76)⟩,⟨(R Z665 u69 69),(R Z2112 u97 97),Z3514,(R Z665 u69 69)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2365,Z3971,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1396,Z2660,Z1396,Z1396⟩⟩,⟨⟨(R u65 Z441 65),Z1868,(R u59 (R u57 Z3013 57) 59),(R u65 Z441 65)⟩,⟨Z792,Z2169,Z3710,Z792⟩,⟨(R u85 Z1159 85),Z2386,(R (R Z4113 u63 63) u127 127),(R u85 Z1159 85)⟩,⟨(R u96 Z1527 96),Z2684,(R u96 Z1527 96),(R u96 Z1527 96)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z1605 u127 127),(R Z2801 u117 117),(R u65 Z64 65)⟩,⟨Z505,(R u101 Z1995 101),Z3187,Z505⟩,⟨Z945,Z2260,Z3859,Z945⟩,⟨Z1231,(R u121 Z2516 121),(R (R Z4166 u63 63) u127 127),Z1231⟩⟩,⟨⟨Z151,Z1755,Z2908,Z151⟩,⟨Z564,Z2051,(R u96 Z3306 96),Z564⟩,⟨Z1012,Z2325,(R (R Z3917 u63 63) u127 127),Z1012⟩,⟨(R Z1336 u92 92),Z2636,(R Z1336 u92 92),(R Z1336 u92 92)⟩⟩,⟨⟨Z287,(R Z1814 u97 97),(R u121 Z2974 121),Z287⟩,⟨(R Z670 u69 69),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3566,(R Z670 u69 69)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2370,(R (R Z4049 u63 63) u127 127),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R u85 Z1475 85),Z2665,(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩,⟨⟨Z459,(R u101 Z1889 101),(R (R Z3078 u44 44) u58 58),Z459⟩,⟨Z920,Z2214,Z3716,Z920⟩,⟨(R u85 Z1170 85),Z2413,Z4125,(R u85 Z1170 85)⟩,⟨Z1536,Z2690,Z1536,Z1536⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u96 Z1647 96),Z2806,(R u65 Z69 65)⟩,⟨(R u76 Z541 76),(R u101 Z2000 101),Z3208,(R u76 Z541 76)⟩,⟨Z970,(R u76 Z2264 76),Z3864,Z970⟩,⟨(R u121 Z1274 121),(R (R Z2563 u49 49) u58 58),(R u121 Z1274 121),(R u121 Z1274 121)⟩⟩,⟨⟨(R u76 Z175 76),(R Z1761 u97 97),(R u121 Z2931 121),(R u76 Z175 76)⟩,⟨(R (R (R u76 Z612 76) u80 80) u92 92),Z2058,(R u96 Z3310 96),(R (R (R u76 Z612 76) u80 80) u92 92)⟩,⟨Z1027,Z2345,Z3949,Z1027⟩,⟨(R Z1340 u92 92),(R Z2644 u123 123),(R Z1340 u92 92),(R Z1340 u92 92)⟩⟩,⟨⟨Z332,Z1841,(R u121 Z2978 121),Z332⟩,⟨(R Z720 u80 80),Z2158,Z3653,(R Z720 u80 80)⟩,⟨(R u85 Z1106 85),Z2374,Z4063,(R u85 Z1106 85)⟩,⟨(R u85 Z1488 85),Z2675,(R u85 Z1488 85),(R u85 Z1488 85)⟩⟩,⟨⟨(R u76 Z486 76),(R u101 Z1932 101),(R (R Z3101 u92 92) u123 123),(R u76 Z486 76)⟩,⟨Z925,(R Z2221 u123 123),Z3760,Z925⟩,⟨Z1195,(R Z2434 u127 127),(R (R Z4132 u63 63) u127 127),Z1195⟩,⟨(R u96 Z1540 96),Z2694,(R u96 Z1540 96),(R u96 Z1540 96)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u96 (R (R Z1657 u80 80) u92 92) 96),(R (R Z2858 u117 117) u127 127),(R u65 Z116 65)⟩,⟨(R u76 Z545 76),Z2029,Z3275,(R u76 Z545 76)⟩,⟨Z980,(R u76 Z2268 76),Z3877,Z980⟩,⟨Z1305,Z2583,Z1305,Z1305⟩⟩,⟨⟨(R u76 Z181 76),Z1796,(R u121 Z2939 121),(R u76 Z181 76)⟩,⟨(R (R (R u76 Z616 76) u80 80) u92 92),(R u121 Z2096 121),Z3331,(R (R (R u76 Z616 76) u80 80) u92 92)⟩,⟨(R Z1037 u92 92),Z2358,Z3958,(R Z1037 u92 92)⟩,⟨(R (R Z1389 u92 92) u123 123),Z2651,(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩⟩,⟨⟨(R Z403 u80 80),Z1853,(R u121 Z2982 121),(R Z403 u80 80)⟩,⟨(R Z774 u80 80),Z2165,Z3665,(R Z774 u80 80)⟩,⟨(R u85 Z1111 85),Z2379,Z4106,(R u85 Z1111 85)⟩,⟨Z1500,Z2680,Z1500,Z1500⟩⟩,⟨⟨Z495,(R u101 Z1937 101),(R u121 Z3138 121),Z495⟩,⟨Z929,Z2252,Z3778,Z929⟩,⟨(R u96 Z1216 96),(R Z2460 u44 44),Z4146,(R u96 Z1216 96)⟩,⟨Z1544,Z2753,Z1544,Z1544⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u96 Z1584 96),Z2792,(R u65 Z25 65)⟩,⟨(R u76 Z500 76),(R u101 Z1986 101),(R (R Z3181 u58 58) u61 61),(R u76 Z500 76)⟩,⟨Z936,Z2257,Z3828,Z936⟩,⟨(R u96 Z1223 96),(R Z2484 u80 80),Z4163,(R u96 Z1223 96)⟩⟩,⟨⟨(R u65 Z129 65),Z1751,Z2895,(R u65 Z129 65)⟩,⟨Z556,Z2046,(R u96 Z3303 96),Z556⟩,⟨Z989,(R u101 Z2313 101),Z3897,Z989⟩,⟨(R Z1314 u58 58),Z2592,(R Z1314 u58 58),(R Z1314 u58 58)⟩⟩,⟨⟨(R u76 Z187 76),Z1808,(R u121 Z2944 121),(R u76 Z187 76)⟩,⟨(R Z666 u69 69),Z2117,Z3515,(R Z666 u69 69)⟩,⟨(R u85 Z1060 85),Z2366,Z3978,(R u85 Z1060 85)⟩,⟨Z1398,Z2661,Z1398,Z1398⟩⟩,⟨⟨(R u65 Z447 65),Z1869,(R u59 (R u57 Z3014 57) 59),(R u65 Z447 65)⟩,⟨Z883,Z2170,Z3712,Z883⟩,⟨(R u85 Z1166 85),Z2389,Z4121,(R u85 Z1166 85)⟩,⟨(R u96 Z1529 96),Z2685,(R u96 Z1529 96),(R u96 Z1529 96)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u96 Z1634 96),(R Z2802 u117 117),(R u65 Z65 65)⟩,⟨Z510,(R u101 Z1996 101),Z3205,Z510⟩,⟨Z967,Z2261,Z3861,Z967⟩,⟨(R u121 Z1265 121),(R (R (R Z2537 u81 81) u97 97) u117 117),(R (R Z4167 u63 63) u127 127),(R u121 Z1265 121)⟩⟩,⟨⟨Z160,Z1757,Z2909,Z160⟩,⟨(R u76 Z595 76),Z2052,Z3307,(R u76 Z595 76)⟩,⟨Z1013,Z2329,Z3940,Z1013⟩,⟨(R Z1337 u92 92),Z2639,(R Z1337 u92 92),(R Z1337 u92 92)⟩⟩,⟨⟨Z289,(R Z1817 u97 97),(R u121 Z2975 121),Z289⟩,⟨Z671,(R (R Z2143 u44 44) u58 58),Z3568,Z671⟩,⟨(R u85 Z1103 85),Z2371,Z4053,(R u85 Z1103 85)⟩,⟨(R u85 Z1481 85),Z2666,(R u85 Z1481 85),(R u85 Z1481 85)⟩⟩,⟨⟨Z469,(R u101 Z1891 101),Z3090,Z469⟩,⟨Z921,(R Z2217 u123 123),Z3756,Z921⟩,⟨(R u85 Z1171 85),Z2415,Z4129,(R u85 Z1171 85)⟩,⟨(R u96 Z1537 96),Z2691,(R u96 Z1537 96),(R u96 Z1537 96)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u96 (R (R Z1653 u80 80) u92 92) 96),Z2839,(R u65 Z70 65)⟩,⟨(R u76 Z542 76),Z2011,Z3209,(R u76 Z542 76)⟩,⟨Z971,(R u76 Z2265 76),Z3874,Z971⟩,⟨(R u121 Z1277 121),(R (R Z2565 u49 49) u58 58),(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩,⟨⟨(R u76 Z176 76),(R Z1763 u97 97),(R u121 Z2932 121),(R u76 Z176 76)⟩,⟨(R (R u76 Z613 76) u80 80),Z2060,(R Z3311 u127 127),(R (R u76 Z613 76) u80 80)⟩,⟨Z1028,Z2346,Z3950,Z1028⟩,⟨Z1341,(R Z2646 u123 123),Z1341,Z1341⟩⟩,⟨⟨(R Z352 u69 69),(R Z1843 u44 44),(R u121 Z2979 121),(R Z352 u69 69)⟩,⟨(R Z721 u80 80),Z2160,Z3654,(R Z721 u80 80)⟩,⟨(R u85 Z1107 85),Z2375,(R (R Z4064 u63 63) u127 127),(R u85 Z1107 85)⟩,⟨(R u85 Z1490 85),Z2677,(R u85 Z1490 85),(R u85 Z1490 85)⟩⟩,⟨⟨(R u76 Z488 76),(R u101 Z1933 101),(R (R Z3102 u92 92) u123 123),(R u76 Z488 76)⟩,⟨Z926,(R Z2222 u123 123),Z3762,Z926⟩,⟨Z1201,Z2435,(R (R Z4140 u63 63) u127 127),Z1201⟩,⟨(R u96 Z1541 96),Z2696,(R u96 Z1541 96),(R u96 Z1541 96)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u96 (R (R Z1658 u80 80) u92 92) 96),Z2859,(R u65 Z117 65)⟩,⟨(R u76 Z546 76),Z2030,Z3276,(R u76 Z546 76)⟩,⟨Z982,(R u76 Z2269 76),Z3878,Z982⟩,⟨(R (R Z1310 u25 25) u58 58),Z2588,(R (R Z1310 u25 25) u58 58),(R (R Z1310 u25 25) u58 58)⟩⟩,⟨⟨(R u76 Z182 76),Z1797,(R u121 Z2940 121),(R u76 Z182 76)⟩,⟨(R (R (R u76 Z617 76) u80 80) u92 92),(R u121 Z2100 121),Z3333,(R (R (R u76 Z617 76) u80 80) u92 92)⟩,⟨(R Z1039 u92 92),Z2359,Z3959,(R Z1039 u92 92)⟩,⟨(R (R Z1390 u92 92) u123 123),Z2655,(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩⟩,⟨⟨(R Z404 u80 80),Z1854,(R u59 (R u57 Z3001 57) 59),(R Z404 u80 80)⟩,⟨(R Z775 u80 80),Z2166,Z3668,(R Z775 u80 80)⟩,⟨Z1128,Z2380,Z4110,Z1128⟩,⟨Z1507,Z2681,Z1507,Z1507⟩⟩,⟨⟨(R u76 Z496 76),(R u101 Z1938 101),(R (R Z3155 u117 117) u127 127),(R u76 Z496 76)⟩,⟨(R Z930 u81 81),(R u76 Z2253 76),Z3780,(R Z930 u81 81)⟩,⟨(R u96 Z1217 96),(R Z2461 u44 44),(R (R Z4147 u63 63) u127 127),(R u96 Z1217 96)⟩,⟨Z1546,Z2764,Z1546,Z1546⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2570404 ok2570404)
