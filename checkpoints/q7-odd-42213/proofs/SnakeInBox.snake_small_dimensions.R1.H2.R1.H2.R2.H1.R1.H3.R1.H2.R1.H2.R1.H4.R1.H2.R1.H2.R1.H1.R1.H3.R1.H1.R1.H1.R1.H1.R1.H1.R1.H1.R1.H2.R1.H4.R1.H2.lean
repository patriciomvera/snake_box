import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2728370 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 10939990040) (lf 286725) (lf 286725)) (lf 123708011454623) (lf 106115691372703) (lf 1612349146650951718)) (node (node (lf 10268844169) (lf 14362001443) (lf 10268844169) (lf 10268844169)) (lf 97318121824421) (lf 15503777927) (lf 16040960209)) (node (node (lf 117110136348821) (lf 125357211287616) (lf 117110136348821) (lf 117110136348821)) (lf 106114751783057) (lf 1712333) (lf 1148555360443547838)) (node (node (lf 981886983952629915) (lf 16912449643) (lf 981886983952629915) (lf 981886983952629915)) (lf 106115288703129) (lf 16980287645) (lf 3293515))) (node (node (node (lf 1089541) (lf 139648178307096) (lf 1089541) (lf 1089541)) (lf 319523) (lf 9371806279240076607646) (lf 128108608659625)) (node (node (lf 87420906365063) (lf 17046986878) (lf 87420906365063) (lf 87420906365063)) (lf 10994736881380318609442) (lf 127557309071496) (lf 2056371)) (node (node (lf 100615582834835) (lf 15436636262) (lf 100615582834835) (lf 100615582834835)) (lf 12148170899) (lf 14295916693) (lf 3293453)) (node (lf 86440483642843358226989070) (lf 16845873339) (lf 105784551419033653416149022) (lf 3424615))) (node (node (node (lf 4764917767) (lf 138548935098396) (lf 4764917767) (lf 4764917767)) (lf 125906229502117) (lf 7121298999747529801888) (lf 16712016041)) (node (node (lf 7674638256168252833928) (lf 100067638165556) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12685025453) (lf 14027432133) (lf 17114783959)) (node (node (lf 7895918115861830975622) (lf 1925332) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1499191) (lf 1108003719927611542) (lf 3309861)) (node (lf 8191210140627843072142) (lf 68723570810909) (lf 140202699514015) (lf 3219847))) (node (node (node (lf 22541666164741) (lf 138549069316126) (lf 22541666164741) (lf 22541666164741)) (lf 127004935774343) (lf 14295801989) (lf 1957999)) (node (node (lf 29138736029701) (lf 13087719478) (lf 29138736029701) (lf 29138736029701)) (lf 11879702671) (lf 14966972615) (lf 17114816699)) (node (node (lf 720660063086346376) (lf 136354475212896) (lf 720660063086346376) (lf 720660063086346376)) (lf 9076653869361651925158) (lf 14698569883) (lf 3424567)) (node (lf 35736342732817) (lf 9298023808194401632412) (lf 130307766132963) (lf 100065222246416)))) (node (node (node (node (lf 548883) (lf 105563317338136) (lf 548883) (lf 548883)) (lf 123708011454621) (lf 140200686117023) (lf 8781695141208057757862)) (node (node (lf 1155085) (lf 15301640227) (lf 1155085) (lf 1155085)) (lf 101716705222821) (lf 8486466157489704943750) (lf 130857723298000)) (node (node (lf 1237015) (lf 136352327729216) (lf 1237015) (lf 1237015)) (lf 97318390276241) (lf 14027432081) (lf 3195139)) (node (node (lf 10477894764999764770828) (lf 138555109113976) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 136901614280857) (lf 1135030266031145116) (lf 3473751))) (node (node (node (lf 10000343173) (lf 92369446043676) (lf 10000343173) (lf 10000343173)) (lf 1859747) (lf 1441187619047702560) (lf 16712016103)) (node (node (lf 113810124955783) (lf 11274838056) (lf 113810124955783) (lf 113810124955783)) (lf 1433763) (lf 1695949) (lf 1126035161941164210)) (node (node (lf 118208171548823) (lf 1925315) (lf 118208171548823) (lf 118208171548823)) (lf 1482805) (lf 52232775721031) (lf 3277079)) (node (lf 88521357615255) (lf 16845856923) (lf 123710025162959) (lf 3244399))) (node (node (node (lf 11208302727) (lf 92369580261406) (lf 11208302727) (lf 11208302727)) (lf 8412490009117514285188) (lf 869299194036617376) (lf 1925347)) (node (node (lf 10403094675) (lf 14228553780) (lf 10403094675) (lf 10403094675)) (lf 11611185293) (lf 1679557) (lf 16577650871)) (node (node (lf 1253401) (lf 123159664394326) (lf 1253401) (lf 1253401)) (lf 170428463505430) (lf 53332287348761) (lf 3457321)) (node (lf 18144022470673) (lf 103916399665309) (lf 1585320401457315920) (lf 3383707))) (node (node (node (lf 84122371432583) (lf 12080021539) (lf 84122371432583) (lf 84122371432583)) (lf 6715398561535624495238) (lf 125908377182341) (lf 13503584176538449985582)) (node (node (lf 117108257235091) (lf 125356540198966) (lf 117108257235091) (lf 117108257235091)) (lf 16040452263) (lf 14966972559) (lf 208915598770236)) (node (node (lf 828750302635262088) (lf 15301697636) (lf 828750302635262088) (lf 828750302635262088)) (lf 9076653868811560468630) (lf 15101288605) (lf 3350935)) (node (lf 53328528744465) (lf 69823350956091) (lf 130307497435301) (lf 14228258832)))) (node (node (node (node (lf 1335429) (lf 117657945423896) (lf 1335429) (lf 1335429)) (lf 123708011454609) (lf 105015642808479) (lf 1908841)) (node (node (lf 112710479126669) (lf 1925155) (lf 112710479126669) (lf 112710479126669)) (lf 101716705222793) (lf 14027382921) (lf 130857454665904)) (node (node (lf 47830836387863) (lf 1736899) (lf 47830836387863) (lf 47830836387863)) (lf 11879686289) (lf 15101206673) (lf 3293443)) (node (lf 10805813403) (lf 136901614182553) (lf 1826911) (lf 3211615))) (node (node (node (lf 13221601413) (lf 10469531676) (lf 13221601413) (lf 13221601413)) (lf 88255274414894044026257412) (lf 106115691421857) (lf 1908965)) (node (node (lf 44533509398543) (lf 123156577386536) (lf 44533509398543) (lf 44533509398543)) (lf 1925307) (lf 1794255) (lf 1024101)) (node (node (lf 100615985488019) (lf 16913031292) (lf 100615985488019) (lf 100615985488019)) (lf 103916265447573) (lf 1540282755513507862) (lf 3473689)) (node (lf 122606352326807) (lf 35738222026781) (lf 123710025097375) (lf 3252619))) (node (node (node (lf 13355835527) (lf 10603749406) (lf 13355835527) (lf 13355835527)) (lf 56628540153895) (lf 1614019) (lf 15906676909)) (node (node (lf 12013756563) (lf 126455917625396) (lf 12013756563) (lf 12013756563)) (lf 15906218125) (lf 1679501) (lf 16712122600)) (node (node (lf 10330573011789929414664) (lf 15772336214) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 105015777091751) (lf 6376087579) (lf 3244331)) (node (lf 35736342749209) (lf 139101174472885) (lf 1585320401054597152) (lf 3539327))) (node (node (node (lf 10268778631) (lf 12885426211) (lf 10268778631) (lf 10268778631)) (lf 1384489) (lf 56630687883271) (lf 17114718415)) (node (node (lf 86321931657349) (lf 136351656640566) (lf 86321931657349) (lf 86321931657349)) (lf 1450033) (lf 53331750395921) (lf 2089087)) (node (node (lf 87421711769747) (lf 139653278580836) (lf 87421711769747) (lf 87421711769747)) (lf 136901614297269) (lf 15101239501) (lf 3506497)) (node (lf 88521357631633) (lf 69823350956079) (lf 1062975421309026468) (lf 126453501706256)))) (node (node (node (node (lf 1597575) (lf 10201423896) (lf 1597575) (lf 1597575)) (lf 8265006124671624773776) (lf 7084410014100092207262) (lf 66527500738601)) (node (node (lf 1171471) (lf 16644333688) (lf 1171471) (lf 1171471)) (lf 8560118005452542083208) (lf 114362498449544) (lf 2023635)) (node (node (lf 47832447049751) (lf 15033983072) (lf 47832447049751) (lf 47832447049751)) (lf 12953460881) (lf 14698602707) (lf 3547567)) (node (lf 12684894365) (lf 4228358203) (lf 53332690001951) (lf 3490145))) (node (node (node (lf 7231862348606289805445) (lf 123155772080156) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 99517145063557) (lf 106115557171377) (lf 15638241449)) (node (node (lf 7674566190327676371080) (lf 15771959336) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 4094042157) (lf 1053962173398220994) (lf 16712130791)) (node (node (lf 118208171532423) (lf 15034122336) (lf 118208171532423) (lf 118208171532423)) (lf 846777897163571348) (lf 122609976533143) (lf 3522845)) (node (lf 7010483411371519295630) (lf 68723839311925) (lf 140202699612319) (lf 3473785))) (node (node (node (lf 7305658333200028598407) (lf 123155906297886) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 96218610196615) (lf 14295867589) (lf 139104127590605)) (node (node (lf 15944596496403) (lf 138550545711156) (lf 15944596496403) (lf 15944596496403)) (lf 7449468967) (lf 7449731143) (lf 17114833147)) (node (node (lf 101715631349911) (lf 125359358771296) (lf 101715631349911) (lf 101715631349911)) (lf 135802505322663) (lf 1794203) (lf 3309873)) (node (lf 53330676293663) (lf 103915996946589) (lf 123709957996704) (lf 9663963152))) (node (node (node (lf 92919001325701) (lf 1335363) (lf 92919001325701) (lf 92919001325701)) (lf 10920940892388331929636) (lf 15503843527) (lf 140203773452463)) (node (node (lf 117108257235077) (lf 13087801408) (lf 117108257235077) (lf 117108257235077)) (lf 11215841098488869093392) (lf 15101206735) (lf 1720444884026638398)) (node (node (lf 102815008776339) (lf 138553901154406) (lf 102815008776339) (lf 102815008776339)) (lf 101717107875993) (lf 15101173917) (lf 3293511)) (node (lf 106113677910169) (lf 106115691405495) (lf 61029808136231) (lf 139647641436176))))) (node (node (node (node (node (lf 548869) (lf 92369177608216) (lf 548869) (lf 548869)) (lf 88521223381137) (lf 140200686117047) (lf 128108608413863)) (node (node (lf 11342585993) (lf 14362632278) (lf 11342585993) (lf 11342585993)) (lf 101716168335525) (lf 127008023109831) (lf 16040960177)) (node (node (lf 117110136283269) (lf 126456722931776) (lf 117110136283269) (lf 117110136283269)) (lf 12953460911) (lf 14027432081) (lf 1148555359906676926)) (node (node (lf 981886983818403986) (lf 16913358972) (lf 981886983818403986) (lf 981886983818403986)) (lf 136902151184565) (lf 16980222109) (lf 3342667))) (node (node (node (lf 1409359877) (lf 86871887822876) (lf 1409359877) (lf 1409359877)) (lf 1351843) (lf 1581121) (lf 16712016103)) (node (node (lf 113809185431687) (lf 98967321215016) (lf 113809185431687) (lf 113809185431687)) (lf 1433773) (lf 630851) (lf 1859795)) (node (node (lf 118207768879251) (lf 876611) (lf 118207768879251) (lf 118207768879251)) (lf 12550856883) (lf 14295802005) (lf 3293455)) (node (lf 86441664369572614550798358) (lf 12819325083) (lf 123710025195735) (lf 3457383))) (node (node (node (lf 4765048839) (lf 139648446742556) (lf 4765048839) (lf 4765048839)) (lf 125906229436549) (lf 869299194305118384) (lf 909419)) (node (node (lf 1204243) (lf 105565196386356) (lf 1204243) (lf 1204243)) (lf 11879686285) (lf 1712333) (lf 17114783927)) (node (node (lf 7896026205551489900690) (lf 16644735096) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 34638307581975) (lf 1108007568553853078) (lf 3227943)) (node (lf 8191210140077751713934) (lf 106115557187765) (lf 8265145767599913156766) (lf 3391869))) (node (node (node (lf 22541666230281) (lf 139648580960286) (lf 22541666230281) (lf 22541666230281)) (lf 100617059360903) (lf 15369543813) (lf 69826438291535)) (node (node (lf 10182836929063844724740) (lf 14228570166) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 16040468655) (lf 16040714439) (lf 16846119099)) (node (node (lf 828750302635278484) (lf 138553498501216) (lf 828750302635278484) (lf 828750302635278484)) (lf 9076653869361651925142) (lf 16846119067) (lf 3473719)) (node (lf 53328528777233) (lf 9298010295745849426076) (lf 128108474425541) (lf 105562780467216)))) (node (node (node (node (lf 9518817198302440767492) (lf 10201096216) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 106113677861009) (lf 105015911309471) (lf 9076843046387410583718)) (node (node (lf 9887797121270329483268) (lf 15302156388) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 97318121808009) (lf 14027382981) (lf 130857723297968)) (node (node (lf 30238247673875) (lf 138551351017536) (lf 30238247673875) (lf 30238247673875)) (lf 11879686313) (lf 1843409) (lf 3227907)) (node (node (lf 10478020867438799962132) (lf 139654620758136) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 106115288604825) (lf 1135030266031079580) (lf 3490135))) (node (node (node (lf 11074084997) (lf 98966515908636) (lf 11074084997) (lf 11074084997)) (lf 1351717) (lf 1441187619047604256) (lf 136904835915945)) (node (node (lf 113811198828687) (lf 13087604776) (lf 113811198828687) (lf 113811198828687)) (lf 1532079) (lf 1679555) (lf 1024121)) (node (node (lf 100615582834823) (lf 16643981379) (lf 100615582834823) (lf 100615582834823)) (lf 1387141674136010772) (lf 48934106488855) (lf 3375385)) (node (lf 105014166282395) (lf 9224227824150620029082) (lf 140202833862871) (lf 3285391))) (node (node (node (lf 13355786375) (lf 98966650126366) (lf 13355786375) (lf 13355786375)) (lf 8412526037914533249156) (lf 869298094524989600) (lf 2056427)) (node (node (lf 14161191059) (lf 117659824472116) (lf 14161191059) (lf 14161191059)) (lf 15906218149) (lf 15906480325) (lf 2039929)) (node (node (lf 48929945346057) (lf 125358687682646) (lf 48929945346057) (lf 48929945346057)) (lf 170427993604118) (lf 66526426882073) (lf 3522857)) (node (lf 35736342749213) (lf 139100906021045) (lf 1585320401457315872) (lf 3441023))) (node (node (node (lf 92918464454791) (lf 12080930868) (lf 92918464454791) (lf 92918464454791)) (lf 8486322024707362447522) (lf 8412670172895966150788) (lf 17114718439)) (node (node (lf 99516339626131) (lf 126456051843126) (lf 99516339626131) (lf 99516339626131)) (lf 12819226767) (lf 8781650092566125265038) (lf 16980598973)) (node (node (lf 1269787) (lf 15772450916) (lf 1269787) (lf 1269787)) (lf 106115288719541) (lf 16980336853) (lf 3375425)) (node (lf 53330676293657) (lf 35738356211759) (lf 1062977070778040516) (lf 117657408552976)))) (node (node (node (node (lf 1597573) (lf 123155503644696) (lf 1597573) (lf 1597573)) (lf 7084274890716363292816) (lf 140200551833775) (lf 66527500755045)) (node (node (lf 112711552868493) (lf 1335403) (lf 112711552868493) (lf 112711552868493)) (lf 6789194545579406164104) (lf 15638077637) (lf 129757943038128)) (node (node (lf 30238247673863) (lf 14362001475) (lf 30238247673863) (lf 30238247673863)) (lf 106114751733905) (lf 14430150867) (lf 3326211)) (node (lf 86322065875085) (lf 7084382990303170461848) (lf 53332690034775) (lf 3318163))) (node (node (node (lf 11074183301) (lf 13087506460) (lf 11074183301) (lf 11074183301)) (lf 99517413531813) (lf 106115691389105) (lf 15638241449)) (node (node (lf 114909770817679) (lf 125355600674856) (lf 114909770817679) (lf 114909770817679)) (lf 1053944579064430754) (lf 1925327) (lf 1024053)) (node (node (lf 118208171532435) (lf 17046683715) (lf 118208171532435) (lf 118208171532435)) (lf 101716973625493) (lf 1540279456911376406) (lf 3490073)) (node (lf 105014166282383) (lf 68723839311931) (lf 140202833862815) (lf 3375481))) (node (node (node (lf 11208417415) (lf 13087522846) (lf 11208417415) (lf 11208417415)) (lf 56627600613383) (lf 1630403) (lf 16980484301)) (node (node (lf 14161240211) (lf 12080472116) (lf 14161240211) (lf 14161240211)) (lf 3288719399) (lf 15906480269) (lf 16712122552)) (node (node (lf 10330573015638421454856) (lf 136353804124246) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 105015777091735) (lf 1827035) (lf 3309867)) (node (lf 53328528793625) (lf 106115557073053) (lf 15101321425) (lf 83572547584016))) (node (node (node (lf 11342520455) (lf 12886237248) (lf 11342520455) (lf 11342520455)) (lf 26940786663433) (lf 12027664488512300269574) (lf 17114718383)) (node (node (lf 99516339658901) (lf 138550679928886) (lf 99516339658901) (lf 99516339658901)) (lf 35737416622121) (lf 15101206735) (lf 210015244632158)) (node (node (lf 102815008792731) (lf 15435915366) (lf 102815008792731) (lf 102815008792731)) (lf 106115288719529) (lf 16980386005) (lf 3522881)) (node (lf 106113677910173) (lf 69823350956063) (lf 1062977070777794724) (lf 15771762704)))) (node (node (node (node (lf 1335443) (lf 15771828248) (lf 1335443) (lf 1335443)) (lf 8265006124671490523280) (lf 9371810785588751548574) (lf 15638257893)) (node (node (lf 25840603766799) (lf 16912449571) (lf 25840603766799) (lf 25840603766799)) (lf 8560118009301034123400) (lf 1044949476048404616) (lf 2023603)) (node (node (lf 47832446984199) (lf 15301640259) (lf 47832446984199) (lf 47832446984199)) (lf 7084346957107568115856) (lf 14430134419) (lf 3383707)) (node (lf 12684861581) (lf 12819341499) (lf 69825498701903) (lf 3514795))) (node (node (node (lf 1543577607) (lf 125354795368476) (lf 1543577607) (lf 1543577607)) (lf 125906229469349) (lf 106115557171361) (lf 2040041)) (node (node (lf 7674638247921714299016) (lf 136350717116456) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7315267629) (lf 1679437) (lf 16712130775)) (node (node (lf 118209782210711) (lf 15302557796) (lf 118209782210711) (lf 118209782210711)) (lf 828761849185206420) (lf 1108007568553951430) (lf 3490079)) (node (lf 8191075032088930599054) (lf 35738221912093) (lf 140202699579599) (lf 3506553))) (node (node (node (lf 1122313) (lf 125354929586206) (lf 1122313) (lf 1122313)) (lf 127005338443943) (lf 15369609413) (lf 139104127590573)) (node (node (lf 29138736029715) (lf 139650057355316) (lf 29138736029715) (lf 29138736029715)) (lf 7449600047) (lf 14027448519) (lf 16980599003)) (node (node (lf 101715094462601) (lf 126458870415456) (lf 101715094462601) (lf 101715094462601)) (lf 135802505322647) (lf 14967070931) (lf 3375413)) (node (lf 18143888220177) (lf 139100905971885) (lf 15504023779) (lf 10939924496))) (node (node (node (lf 10268778629) (lf 1597603) (lf 10268778629) (lf 10268778629)) (lf 10920940888539839889416) (lf 13893165191) (lf 140203773255855)) (node (node (lf 117110136316053) (lf 14228652096) (lf 117110136316053) (lf 117110136316053)) (lf 106114751783081) (lf 123709085573265) (lf 1720444884026638398)) (node (node (lf 120407194820755) (lf 139653412798566) (lf 120407194820755) (lf 120407194820755)) (lf 136901614297257) (lf 16980385949) (lf 3342663)) (node (lf 123705863954585) (lf 106115691405471) (lf 1612349146718330918) (lf 85772107743256))))) (node (node (node (node (node (lf 286727) (lf 98966247473176) (lf 286727) (lf 286727)) (lf 106113677893785) (lf 106115691307167) (lf 9076870068535266394310)) (node (node (lf 11342651529) (lf 15033172003) (lf 11342651529) (lf 11342651529)) (lf 92919941079177) (lf 118211393151111) (lf 16040927441)) (node (node (lf 6641530511650192507012) (lf 12885778496) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11879702673) (lf 15101206733) (lf 1148553160883421374)) (node (node (lf 981886983952621714) (lf 17046683755) (lf 981886983952621714) (lf 981886983952621714)) (lf 101716973658265) (lf 1135030266031145164) (lf 3359063))) (node (node (node (lf 2483200005) (lf 10469269532) (lf 2483200005) (lf 2483200005)) (lf 1368227) (lf 11806208975238779502624) (lf 1908967)) (node (node (lf 96217938927759) (lf 100066832859176) (lf 96217938927759) (lf 96217938927759)) (lf 1532077) (lf 647235) (lf 1859763)) (node (node (lf 87421443301511) (lf 1925187) (lf 87421443301511) (lf 87421443301511)) (lf 12282388627) (lf 117112082825364) (lf 3277077)) (node (lf 86441664369572614550798350) (lf 16845889723) (lf 140202833862875) (lf 3539303))) (node (node (node (lf 9597689991) (lf 10603487262) (lf 9597689991) (lf 9597689991)) (lf 6641602578041397330052) (lf 869299194305118368) (lf 1941739)) (node (node (lf 1812111379) (lf 12080144436) (lf 1812111379) (lf 1812111379)) (lf 15906250925) (lf 15906513101) (lf 16577781975)) (node (node (lf 7896026205551489900678) (lf 16913170556) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 1396149973036613654) (lf 9076798001593970114710) (lf 3375401)) (node (lf 1318945) (lf 106115557187741) (lf 9371954918371161129118) (lf 3416479))) (node (node (node (lf 9739988966106397196292) (lf 11274616867) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 127005875364007) (lf 125908377247941) (lf 69826438291503)) (node (node (lf 10182836931262867980292) (lf 117659958689846) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 12819226791) (lf 13893165199) (lf 9372081034554964132026)) (node (node (lf 828746454143238280) (lf 139653010145376) (lf 828746454143238280) (lf 828746454143238280)) (lf 9076626847213796245654) (lf 15101288661) (lf 3506487)) (node (lf 53330676293661) (lf 1564735) (lf 130307766132933) (lf 9664225296)))) (node (node (node (node (lf 1106053) (lf 13087473688) (lf 1106053) (lf 1106053)) (lf 123705863905425) (lf 140200551866551) (lf 9076870068535266164902)) (node (node (lf 86321394720901) (lf 15435874339) (lf 86321394720901) (lf 86321394720901)) (lf 101716168319113) (lf 15637995717) (lf 1071986469257216176)) (node (node (lf 47830433718291) (lf 139650862661696) (lf 47830433718291) (lf 47830433718291)) (lf 106114751766673) (lf 15101206673) (lf 3252619)) (node (node (lf 10478020867438799962124) (lf 139654889193596) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 136902151184553) (lf 1135026967093543068) (lf 3539287))) (node (node (node (lf 13221568645) (lf 100066027552796) (lf 13221568645) (lf 13221568645)) (lf 55528357437477) (lf 1441187618913386528) (lf 15638257833)) (node (node (lf 927837191354310790) (lf 14228455464) (lf 927837191354310790) (lf 927837191354310790)) (lf 1925295) (lf 1794253) (lf 991333)) (node (node (lf 118207768879239) (lf 16644595832) (lf 118207768879239) (lf 118207768879239)) (lf 103915996995749) (lf 52232641372183) (lf 3408153)) (node (lf 88521357582479) (lf 1548349) (lf 123710025162911) (lf 3342703))) (node (node (node (lf 10134610055) (lf 100066161770526) (lf 10134610055) (lf 10134610055)) (lf 8412526040113556504708) (lf 1597507) (lf 16980484325)) (node (node (lf 10403111059) (lf 123157382692916) (lf 10403111059) (lf 10403111059)) (lf 12684992653) (lf 13758931085) (lf 206716307046488)) (node (node (lf 10330320810210796666888) (lf 126458199326806) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1396149973036613654) (lf 66526963769369) (lf 3162411)) (node (lf 53328528793629) (lf 106115557138605) (lf 1585320401457250336) (lf 3473791))) (node (node (node (lf 9731907719) (lf 12214255651) (lf 9731907719) (lf 9731907719)) (lf 8486285992611741450374) (lf 1630279) (lf 16040911055)) (node (node (lf 117108525670547) (lf 12214689846) (lf 117108525670547) (lf 117108525670547)) (lf 16040583343) (lf 1712209) (lf 16980484285)) (node (node (lf 32437673631771) (lf 136354743648356) (lf 32437673631771) (lf 32437673631771)) (lf 101717107974313) (lf 14698586269) (lf 3408193)) (node (lf 53330676293649) (lf 35738356211743) (lf 1062977070778040484) (lf 123154966773776)))) (node (node (node (node (lf 1204359) (lf 125354526933016) (lf 1204359) (lf 1204359)) (lf 8264866511433774596240) (lf 140200551833759) (lf 57731273498665)) (node (node (lf 918828892453732493) (lf 1925283) (lf 918828892453732493) (lf 918828892453732493)) (lf 8560118009301034123428) (lf 15637979273) (lf 2056439)) (node (node (lf 47830433718279) (lf 14362894422) (lf 47830433718279) (lf 47830433718279)) (lf 12953460905) (lf 14698586323) (lf 3350935)) (node (lf 12684861595) (lf 9150418326558640242840) (lf 53332690001999) (lf 3375457))) (node (node (node (lf 13221666949) (lf 14228357148) (lf 13221666949) (lf 13221666949)) (lf 95119098552453) (lf 106115691389089) (lf 16712016101)) (node (node (lf 97317584773257) (lf 126455112319016) (lf 97317584773257) (lf 97317584773257)) (lf 1417261) (lf 1794243) (lf 827445)) (node (node (lf 118209782145171) (lf 17047249022) (lf 118209782145171) (lf 118209782145171)) (lf 103915996881045) (lf 12617996333166656798742) (lf 3522841)) (node (lf 87421577519247) (lf 35738221977645) (lf 140202699612375) (lf 3424633))) (node (node (node (lf 13355901063) (lf 14228373534) (lf 13355901063) (lf 13355901063)) (lf 88859811084653856798556166) (lf 1728707) (lf 16980484269)) (node (node (lf 7748434236364146507923) (lf 15772057652) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4228259887) (lf 1695823) (lf 136905708339384)) (node (node (lf 10330573015638421438472) (lf 138552827412566) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 101717107859607) (lf 1794259) (lf 3178801)) (node (lf 35736342749201) (lf 139101174472877) (lf 15101321377) (lf 85771570872336))) (node (node (node (lf 84122371432581) (lf 548899) (lf 84122371432581) (lf 84122371432581)) (lf 57727649128487) (lf 12027736546106338197510) (lf 16040714415)) (node (node (lf 117108525703317) (lf 139650191573046) (lf 117108525703317) (lf 117108525703317)) (lf 35737416605737) (lf 1712335) (lf 210015244632126)) (node (node (lf 120407194837147) (lf 15772467302) (lf 120407194837147) (lf 120407194837147)) (lf 106115288719513) (lf 15101239453) (lf 3547567)) (node (lf 123705863954589) (lf 69823216672815) (lf 1892455) (lf 136349106503696)))) (node (node (node (node (lf 1597587) (lf 136349643374616) (lf 1597587) (lf 1597587)) (lf 1335331) (lf 9371810785588751483038) (lf 136904835916005)) (node (node (lf 43432789811215) (lf 16912769148) (lf 43432789811215) (lf 43432789811215)) (lf 8560118009301034107016) (lf 127556637982856) (lf 2056419)) (node (node (lf 84023517546408279781031942) (lf 15302418532) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12282405043) (lf 14698569875) (lf 3211529)) (node (lf 6936696433977169445004) (lf 12685107379) (lf 69825498701855) (lf 3539297))) (node (node (node (lf 2617319431) (lf 15771861020) (lf 2617319431) (lf 2617319431)) (lf 125905424130181) (lf 106115557105825) (lf 16712016041)) (node (node (lf 7674638256168252850316) (lf 138549740404776) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 4094009381) (lf 5436448781) (lf 16712130743)) (node (node (lf 118209782145159) (lf 15436775526) (lf 118209782145159) (lf 118209782145159)) (lf 846776247694688404) (lf 999917328870719638) (lf 3522847)) (node (lf 8191210140627843104918) (lf 68723839311917) (lf 122609976598687) (lf 3539321))) (node (node (node (lf 22541666164743) (lf 126454441230366) (lf 22541666164743) (lf 22541666164743)) (lf 100616656707719) (lf 13758931077) (lf 130307497500845)) (node (node (lf 15944596496389) (lf 105565330604086) (lf 15944596496389) (lf 15944596496389)) (lf 11879702695) (lf 14966989007) (lf 16980598971)) (node (node (lf 101715094446217) (lf 15033262176) (lf 101715094446217) (lf 101715094446217)) (lf 135801968320663) (lf 16846151899) (lf 3391797)) (node (lf 35736342732825) (lf 139100905971869) (lf 8634112179769926238370) (lf 92368640737296))) (node (node (node (lf 11342520453) (lf 1736739) (lf 11342520453) (lf 11342520453)) (lf 10920940892388331929608) (lf 15503909063) (lf 9372022478413690945710)) (node (node (lf 99516339626117) (lf 117660629778496) (lf 99516339626117) (lf 99516339626117)) (lf 97318524493969) (lf 14027448465) (lf 1148555360443678942)) (node (node (lf 837756402579759250) (lf 16643981419) (lf 837756402579759250) (lf 837756402579759250)) (lf 136901614297241) (lf 16980287693) (lf 3195211)) (node (lf 106113677910161) (lf 140200686117051) (lf 1612345848116068390) (lf 86871619387416))))) (node (node (node (node (node (lf 548871) (lf 100065759117336) (lf 548871) (lf 548871)) (lf 106113677893777) (lf 140200686117039) (lf 9076870068535266394278)) (node (node (lf 6198790635083801870468) (lf 15033720928) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 128104447402149) (lf 127008023044231) (lf 15906513073)) (node (node (lf 7822122132367603810436) (lf 15772155968) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 106114751766697) (lf 123709085556881) (lf 9408965512754617893054)) (node (node (lf 1286173) (lf 17047576702) (lf 1286173) (lf 1286173)) (lf 136901614280873) (lf 1008926177527169180) (lf 3424599))) (node (node (node (lf 9463472261) (lf 10940022812) (lf 9463472261) (lf 9463472261)) (lf 1466531) (lf 1441187619047702576) (lf 15638257833)) (node (node (lf 113810124972175) (lf 105564391079976) (lf 113810124972175) (lf 113810124972175)) (lf 1925293) (lf 12175328519692063703106) (lf 1728691)) (node (node (lf 100615985504407) (lf 1597547) (lf 100615985504407) (lf 100615985504407)) (lf 6863008549520194945170) (lf 1761367) (lf 3293461)) (node (lf 86441664369572614550765582) (lf 12550824091) (lf 123710025195679) (lf 3211631))) (node (node (node (lf 10134560903) (lf 10940039198) (lf 10134560903) (lf 10134560903)) (lf 8412526040113757855906) (lf 869299194305052832) (lf 1958123)) (node (node (lf 10134659219) (lf 13087703092) (lf 10134659219) (lf 10134659219)) (lf 12684992677) (lf 14027432077) (lf 16577781943)) (node (node (lf 7896026205551422750854) (lf 17047388286) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 170428463505446) (lf 66526963769431) (lf 3424553)) (node (lf 18144022470681) (lf 139101174472891) (lf 1843297) (lf 3359103))) (node (node (node (lf 9740061023700435124228) (lf 11275624488) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 127005875298439) (lf 125907840311429) (lf 13503516619794991923246)) (node (node (lf 99516071190675) (lf 123157516910646) (lf 99516071190675) (lf 99516071190675)) (lf 11745419407) (lf 16040845519) (lf 2072701)) (node (node (lf 828750302635278472) (lf 126459138850916) (lf 828750302635278472) (lf 828750302635278472)) (lf 9076653869361651826838) (lf 16980386011) (lf 3522871)) (node (lf 35736342700049) (lf 35738356244535) (lf 128108474179749) (lf 13087408144)))) (node (node (node (node (lf 1204357) (lf 14228324376) (lf 1204357) (lf 1204357)) (lf 123708011454617) (lf 140200551866527) (lf 9076870067985174806694)) (node (node (lf 95118293082253) (lf 15436374118) (lf 95118293082253) (lf 95118293082253)) (lf 128105521160357) (lf 13356277897) (lf 130857723101360)) (node (node (lf 30238650343447) (lf 1736771) (lf 30238650343447) (lf 30238650343447)) (lf 12953460909) (lf 1712273) (lf 3260675)) (node (lf 10478020867438799912972) (lf 136902151184537) (lf 1135030265628426396) (lf 3227993))) (node (node (node (lf 11074117765) (lf 105563585773596) (lf 11074117765) (lf 11074117765)) (lf 55528088969221) (lf 106115691421873) (lf 16712016101)) (node (node (lf 26939175854089) (lf 117659019165736) (lf 26939175854089) (lf 26939175854089)) (lf 1532067) (lf 1695939) (lf 991285)) (node (node (lf 118209782161559) (lf 16912449603) (lf 118209782161559) (lf 118209782161559)) (lf 103916265447589) (lf 1540282755513507910) (lf 3424537)) (node (lf 105014166282391) (lf 35738222026805) (lf 140202833862863) (lf 3482023))) (node (node (node (lf 11208351879) (lf 105563719991326) (lf 11208351879) (lf 11208351879)) (lf 1368103) (lf 581699) (lf 15906676941)) (node (node (lf 14161207443) (lf 125356405981236) (lf 14161207443) (lf 14161207443)) (lf 15906349229) (lf 1941709) (lf 136905775456441)) (node (node (lf 10330573015638421454868) (lf 14362173526) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 1396149973036613654) (lf 1549304248486510616) (lf 3195179)) (node (lf 18144022437905) (lf 106115557138589) (lf 12986944728738332016672) (lf 3506559))) (node (node (node (lf 92919001325703) (lf 12215148598) (lf 92919001325703) (lf 92919001325703)) (lf 8486322024707295297670) (lf 56630687948871) (lf 16040911023)) (node (node (lf 117110136283283) (lf 15772074038) (lf 117110136283283) (lf 117110136283283)) (lf 8781505959783715618958) (lf 53331750412305) (lf 139105000063164)) (node (node (lf 50029859676187) (lf 138553766936676) (lf 50029859676187) (lf 50029859676187)) (lf 101717107974297) (lf 16980336797) (lf 3440961)) (node (lf 88521357631641) (lf 69823350956087) (lf 1044961022799544484) (lf 125353990062096)))) (node (node (node (node (lf 1335431) (lf 126454038577176) (lf 1335431) (lf 1335431)) (lf 8265006124671624773784) (lf 140200551768223) (lf 66527500754985)) (node (node (lf 918828892453707908) (lf 16643981347) (lf 918828892453707908) (lf 918828892453707908)) (lf 8560081976655523119240) (lf 127557309087940) (lf 2023651)) (node (node (lf 47832447000599) (lf 15033172035) (lf 47832447000599) (lf 47832447000599)) (lf 11879653521) (lf 14295916691) (lf 3449251)) (node (lf 10805813397) (lf 9150449853405433495704) (lf 69825498701911) (lf 3440993))) (node (node (node (lf 13221798021) (lf 117658213859356) (lf 13221798021) (lf 13221798021)) (lf 125905692598437) (lf 106115691323553) (lf 136904835899561)) (node (node (lf 6493974569610265067656) (lf 11275165736) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3288703013) (lf 1925339) (lf 17114800375)) (node (node (lf 100615985488007) (lf 14363033686) (lf 100615985488007) (lf 100615985488007)) (lf 846777897163571364) (lf 1540282755446259734) (lf 3391773)) (node (lf 122608365592731) (lf 35738221977629) (lf 122610245099679) (lf 3449251))) (node (node (node (lf 13356032135) (lf 117658348077086) (lf 13356032135) (lf 13356032135)) (lf 100617059377319) (lf 1859779) (lf 15906480301)) (node (node (lf 1220629) (lf 136351522422836) (lf 1220629) (lf 1220629)) (lf 3288719375) (lf 6376005711) (lf 16712007864)) (node (node (lf 88520954929289) (lf 139652339056726) (lf 88520954929289) (lf 88520954929289)) (lf 105015642742935) (lf 2056411) (lf 3244337)) (node (lf 53328528793617) (lf 139101174472861) (lf 15101206689) (lf 86871082516496))) (node (node (node (lf 9731907717) (lf 1597475) (lf 9731907717) (lf 9731907717)) (lf 57727112241161) (lf 14430101703) (lf 140203773452495)) (node (node (lf 99516071190661) (lf 12885450816) (lf 99516071190661) (lf 99516071190661)) (lf 35737416572945) (lf 14027448465) (lf 210015244501054)) (node (node (lf 102814874558611) (lf 136354877866086) (lf 102814874558611) (lf 102814874558611)) (lf 136902151184567) (lf 16980385997) (lf 3227975)) (node (lf 88521357598865) (lf 69823216672799) (lf 61029942616103) (lf 138548129792016)))) (node (node (node (node (lf 873787397950718084) (lf 138548666662936) (lf 873787397950718084) (lf 873787397950718084)) (lf 303139) (lf 9371810785588483047582) (lf 15638257893)) (node (node (lf 9961593105863934074886) (lf 17046683683) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 385059) (lf 127557309087880) (lf 2056403)) (node (node (lf 87421443301523) (lf 15435874371) (lf 87421443301523) (lf 87421443301523)) (lf 12550840499) (lf 8043744303020015894674) (lf 3326217)) (node (lf 1302559) (lf 12685107355) (lf 69825364418591) (lf 3359079))) (node (node (node (lf 4764852231) (lf 136349911810076) (lf 4764852231) (lf 4764852231)) (lf 99517413499013) (lf 106115288670369) (lf 1908905)) (node (node (lf 7674638256168252850312) (lf 139649252048936) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11879686309) (lf 7315496973) (lf 17114783975)) (node (node (lf 6715326495144419672198) (lf 1736811) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 846777897163456660) (lf 1108007568553951382) (lf 3178789)) (node (lf 8191210140627843104910) (lf 68723839311901) (lf 140202699579551) (lf 3187075))) (node (node (node (lf 13745036271621) (lf 136350046027806) (lf 13745036271621) (lf 13745036271621)) (lf 127005875314855) (lf 15369674949) (lf 9298226494919463764140)) (node (node (lf 29139004497941) (lf 12214362166) (lf 29139004497941) (lf 29139004497941)) (lf 12819243183) (lf 16040730831) (lf 17114816731)) (node (node (lf 6789122479188201341064) (lf 15772418144) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 7010591510958326464662) (lf 14967070875) (lf 3359031)) (node (lf 53328528777241) (lf 7084401006900703232156) (lf 1876069) (lf 98965710602256))) (node (node (node (lf 92919001391241) (lf 1736867) (lf 92919001391241) (lf 92919001391241)) (lf 10920940892388331913224) (lf 14430036103) (lf 16040960233)) (node (node (lf 117108525670533) (lf 123158187999296) (lf 117108525670533) (lf 117108525670533)) (lf 11879702697) (lf 15101206733) (lf 1148555360443678910)) (node (node (lf 981871590655615122) (lf 16644923512) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115288703145) (lf 14295867549) (lf 3244363)) (node (lf 123705863954577) (lf 106115691372719) (lf 13208364209916567142438) (lf 10200834072))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x263e0e583ed0851 0x264649b85471271 0xd7e1af869b06cd 0xd9e39787b70f2d) (w 0x3f411f83d9067d 0x265618e83629327 0x265e07e8239067d 0x6724ccc3f70ded)) (q (w 0xaca4cdc2c70592 0x14d21fec3fd080e 0x54c395871b0f0a 0x267e2cc8549133b) (w 0x26862cc85490a69 0xf3c4d1c3810671 0x1b042dd853a934b 0x26a63e48784934f))) (q (q (w 0x1cac4d5c7c90ebd 0x53c4d7c349135b 0x26ce2ce89989363 0x2a3e1c7c50f85) (w 0x2ea4dac05d00c2 0x26de25c80970146 0x26e634c869f0df9 0x14c44ddc9a90e55)) (q (w 0x1c5c3e586f6937b 0x169c25c47178f0e 0x4641a449bf8b62 0x4a4360853e9383) (w 0x27163e487c69387 0x271e0b880eb0339 0x272608f8125003d 0x150a4e5c1190a65)))) (q (q (q (w 0x11dc29ec53d0d32 0x118429245438b52 0x1a7c4e7c103139b 0x268608889a093a3) (w 0x274e4848391114d 0x275646c864d119d 0x275e4a2864d1275 0x27661c28381114d)) (q (w 0xfee1fd84050565 0x276e22f823b0be5 0x242239bc7c50e6d 0x27764b0885f0402) (w 0x274e36b838f13a5 0x1e523bec7c10ef9 0x1f1e3e389df8f92 0x18a44f0c6b90da9))) (q (q (w 0xe141c488ba93c7 0x279e2a385ce93cb 0x1e2202cc47f00b1 0x1b5a4f4c7a30f5e) (w 0x10541b149eb8c82 0x117c24e49ed8d86 0x27c632685ea93df 0xde446e49f388be)) (q (w 0xe2c45249f5914e 0x1e124fac9f506ea 0x27de29789df93be 0x1dc43ccc79b0f31) (w 0x27ee23e854093f3 0x2764401837f1011 0x228c1c888d693fb 0x1b6437749e593ca))))) (q (q (q (q (w 0x280618e89ec93ff 0x8cc11d896b0565 0x11fc29e4a038446 0x281e1f786f6940b) (w 0x127a504c38713d5 0x26ac3b54a0b8a16 0x283e31d86d6941b 0x284641580fb1069)) (q (w 0xaca509c69b0671 0xc542254a15860e 0x1adc35d8956942f 0x22b407d88a29433) (w 0x287635e86d49437 0x3ec4a14a1f8c82 0x1a843774a2191ae 0x289607d81649447))) (q (q (w 0x2764461838b1145 0x236c07d894693b3 0x1d4c3c98780944f 0x1b4a514c2a1094e) (w 0x9741b24a2b8d76 0x28be35e86d2945b 0x3bc518c3210671 0x28d632086d49467)) (q (w 0x7a51bc3150885 0x8cc19f4a3988fe 0x7e420484489477 0x28fe3618362947b) (w 0x2906200825d06bd 0xf4411983fd0885 0x270e2df89c29487 0x29162e687c71331)))) (q (q (q (w 0x291e07980f51191 0x130424f4a119422 0xafc15944c1893a 0x1d763e2875c9493) (w 0x1f1644c892d003d 0x7a496c47f0a81 0xf7419c4a4b864a 0x293e12b835e949b)) (q (w 0x28e2528c40d0565 0xc5414e4a3988a6 0x88c112829894a7 0x1ed63db87b494ab) (w 0xb141594a578ede 0x296e3e4879e94b3 0xd9252ec64d0d11 0x295252fc6990d4e))) (q (q (w 0x19343454a618c7e 0x2996361836494c7 0x1b4a3a9c7530541 0x16cc2ec4a678d6e) (w 0x98414d4a6983f6 0x138c33e4a6b8c5a 0x29be265868894db 0x1b1c2408a4b06c9)) (q (w 0x132425c4a4b84be 0x29c62ec84e10aa6 0x14c2539c23b052d 0x1e543c2c71b0f0a) (w 0x814079816894eb 0x211c429801e94ef 0x4a4096812310a7 0x24544e4885694f3)))))) (q (q (q (q (q (w 0xd924e4ca791106 0x89c4378a798d92 0xc745264a7b844a 0x29f618a829a949b) (w 0x28342144a7f8c7e 0x1c6c3af834a9503 0x1d7e2ab86a88e37 0x1492541c08102c1)) (q (w 0x28341a24a8588d2 0x203c1c488c8868b 0x20141b88806950f 0xdf41c488c09513) (w 0xfbc1a34a899512 0xfbc54083469517 0x3c60788168951b 0x2a3e3a387b70edd))) (q (q (w 0x1d9c29b87190f19 0x2a4e22f85ee9523 0x1ff254ac6e30d51 0x1edc3c34a9783b2) (w 0x1bf254cc7cb0f0f 0x1edc3b04a9b8db2 0x1bdc1a387618f96 0x1d443d8870a953b)) (q (w 0xf6c1594a9f8016 0x1d1e3db87469543 0xcea550c3cb1541 0x165c2974aa3863a) (w 0x2a9e32c85ea954b 0x173c554c7c70ded 0x1c4a555c3f30b3a 0xc8406a47138e2a)))) (q (q (q (w 0x102c16382b28e2b 0xc744ca833b0672 0x2abe19186a8955b 0x1d943c5c79b0f15) (w 0x28c60758a309563 0x2a72559c3230565 0xfdc54e4ab587de 0xfe42224ab78b3a)) (q (w 0x27de4fb85ca9573 0x2aee34882c50d11 0x14d24efc9df0b95 0x2aec32f4abd9562) (w 0x1ae43684abf8d12 0x2b0e37082b29583 0x267a558cab10695 0x1c6439a499f8222))) (q (q (w 0x11241e983fa8e6b 0x1742562c1f30896 0x1c2c0054ac789da 0xb742214ac98e1a) (w 0x131432f4acb85ca 0x6f2566c68b0d22 0x18c0a94acf82e6 0x2a5628c8a9495a3)) (q (w 0xcda569c109029d 0x1c643a54ad5863a 0x1c6638c87668e97 0x2b523b3ca9f0541) (w 0x1d441504a9f8482 0x1dfe3bf84a68ea3 0xaca56bc3c30565 0xce256cc3d90792))))) (q (q (q (q (w 0xb1c19c4adb8066 0x2b7e1b88ad495bb 0x554570c3670ba1 0x1c3438589b495c7) (w 0x1c361b889948e17 0xd324dac65b0bd9 0x77c4174ae5821e 0xfdc5724ae783d6)) (q (w 0x1d263d7874895d3 0x77c2e547318e62 0x2bb6558853295d7 0x192c5614aef822e) (w 0x2bc62c885ca9587 0x10a2579c0630fd5 0x44c0a94af5877e 0x267e0e9899e95ef))) (q (q (w 0xd32397c7b70e5d 0x277c5524af987da 0x1b6437f4afb8b2e 0x23f41bb88e495fb) (w 0x2c06088884c95ff 0x17ba39fc7bf0e7d 0xdc436a4b0388d2 0x2c1e20a8706960b)) (q (w 0x2f2584c08f0179 0x1ad44b74b0b8622 0x22bc2cb88be961b 0x145c19286a8961f) (w 0x2c4e0b880d49623 0x103c3834b1581da 0x237412f88a6962f 0x1f263e487449633)))) (q (q (q (w 0x1b5a58dc07f017d 0xe4436a4b1d8722 0x2c86289853e963f 0x2c8e1d483a70d51) (w 0x1df6253877d0f21 0x2c5a3c8c2e7016d 0x2140b44b178dc2 0x2c9e17b842c964b)) (q (w 0x2b5a594c3890da9 0xb1c1f04ad7879a 0x2c6e18b8b1a9657 0x14921a2c3450855) (w 0xfcc37b4b2d8a26 0x13143454b2f8b3e 0xb9c05644c58d22 0x11141808ad69663))) (q (q (w 0x31c0834b338892 0x1a8415f8336966b 0x2fa162c2c50dde 0x5bc5144b37814a) (w 0xa9420e416f82da 0x340a04b398546 0x19e41594b3b801e 0x2cfe2d4853a967b)) (q (w 0x2b6e18e8adb15bd 0xa84118873f0e99 0x14642d1853a8e7f 0x4d428d85409683) (w 0x4d43e24b438d92 0xcfa5a3c053168b 0x1c025a4c44b057e 0x2d2e36484030b56))))))) (q (q (q (q (q (q (w 0x2d361e8898315ad 0x2d3e1e283d30565 0xcda5a8c5b30e01 0x2d4e152831f0492) (w 0x2d5602a805706c9 0x9b25abc5db0c0d 0x15640c14b5985ca 0x2d76024816696b7)) (q (w 0xd941b18b5516b1 0xcea5acc12f0a82 0x2d7e07b81690056 0x1bea4ccc59f1331) (w 0x2d863d087b70f96 0x2d3a5b1c3030891 0x2d96224844b07fe 0xc0c1598b4f1571))) (q (q (w 0x17ea55ccb65061e 0x26fc4254b4f96c2 0x1e8a4dfc8c711aa 0x13e42ec47a38f5e) (w 0x2d962d685d88f5f 0x2d665ac812f14f5 0x2d9e27c85a90bb1 0x9b23cfc7c90f3d)) (q (w 0xd8c11282dd0256 0x1ec07847c986c2 0x26e04d816e81e3 0x5be127810906c9) (w 0xcec19c839b1655 0x112c18683fa9657 0x2941774b69888a 0xffc18782b296d7)))) (q (q (q (w 0x2db6222844b07f2 0x17f25b7c26506c1 0x5cc1d54b7188da 0x1b0c201836096e7) (w 0x84418680be96eb 0xa4015833e96ef 0x2dee355894496f3 0xb941ab805304d1)) (q (w 0x2dfe32686ee96fb 0xc7c524c2df1491 0x2e062258339067e 0xcda5c1c0fb0a49) (w 0x1a9419d4b858d4a 0x2e262898b82970f 0x1a425c5c2e30dfd 0x2a5c6c6310a16))) (q (q (w 0x9444bb47138e26 0x2e4635f8606971f 0xd925c9c5a30a79 0x99c1b24b958092) (w 0x2e6605281c0972f 0x10725cdc0a1017d 0x19ac136441d8736 0x1b0c37f83610ce6)) (q (w 0x29462098a50973b 0xcea5cfc2ab07c1 0xba41b04ba18486 0x1b6420986ff1747) (w 0xb941b24ba58d86 0xacc5d3c31d132a 0x2dba5d4c6950dba 0x1b1c4ca4b6f8d8e))))) (q (q (q (q (w 0x26545d3841c9757 0x2b7656e833a883b 0x2eb6007800d028d 0x2ebe3e7878b0a6d) (w 0x7023b9c7750ee5 0x2ec6208835f05ce 0x14c25d9ca511329 0x107254ccb2f1532)) (q (w 0xc7419c8ba7155a 0x2ece3618bb2955b 0x2ed620186c31329 0x2a825dbc0a709d5) (w 0x1bfa5d2c31d174a 0x117c1244bb99586 0x127a5ddc33b0a4a 0x2da5dec50b0c4a))) (q (q (w 0x50a5dfc049009e 0x41a0a1c145002a 0xd820a2c015001a 0x1edc3d04bc180a6) (w 0x193c22d85ea8f43 0xf541e382b28f6f 0xa8c15583e29787 0x2f1e2ed8604978b)) (q (w 0xd7a5e4c02d0a49 0x1dd439e4bcb8802 0x2ef62408bbc8e7b 0x1c1438086731585) (w 0xc7409389ec979b 0xf34187844a979f 0x2f4e34e85f097a3 0x2b0c159840f0e01)))) (q (q (q (w 0x1a8432286ee97ab 0xf4422283391702 0x1c0c34a87049703 0xc7419081468e07) (w 0x2f5e2cf86f68e0b 0x2f6601782c90491 0x2df2598c04f1661 0x88c5ec4b7d844a)) (q (w 0x9ae112826a97b3 0x1b92193c227064d 0x191c33e46e58c96 0x122622984888cfb) (w 0x147a2eec4570bb9 0x1144235451f88aa 0x9a6112826888d7 0x9b2137c22504dd))) (q (q (w 0x191432f426d844a 0x92611182488cbf 0x92a122c2230489 0x88c126424b8446) (w 0x91e1118246849b 0x1c32536c64714d9 0x1aec368470d8d7a 0x2c1635e8b0497b7)) (q (w 0x2ed25eec6bb0da9 0xdbc5e74bb586d6 0x29261118a48979f 0x9524d2c0f31349) (w 0x113c23942558442 0x11d6227847488e7 0x199a334c6430cd1 0x87c11846678c86)))))) (q (q (q (q (q (w 0x290609b8a408463 0x29aa53bc38114ed 0xdc456d4a6b80e6 0x274e36589d295b7) (w 0x2be250fc37b143d 0xf6c1624bdf8232 0x29c62288a70858b 0x2da2157c2af16a5)) (q (w 0x114c5254b5383fa 0x290e1118a429497 0x26da5acc34116b1 0x1c4400549b78032) (w 0x1c26384800a8e23 0xa82005c70f0015 0x1d3c150470f8e9a 0x1d363c084a68543))) (q (q (w 0x1cca253c783094d 0x1e6c39d47338f36 0x1ce63ba87388e77 0x1c22387c7bf0e1d) (w 0x1f0415047098f82 0x1d0e3d887428543 0x1e3a3a7c7b10eed 0x1eac00547758f62)) (q (w 0x1c863c987208017 0x1c9a391c7930e45 0x1e4c3bc47278f26 0x1c463c987108eef) (w 0x1c7a3a6c7930e99 0x24a400f471f8ed2 0x12be257801e8ed3 0x7a22ac455003d)))) (q (q (q (w 0x21dc00f445188a2 0x1e06493801e8ef3 0x7a226c44d003d 0x115c00f445388a6) (w 0x12ae255801e88af 0x7a25ac4b5003d 0x247400f47839156 0x1e4e488801e8f1f)) (q (w 0x7a3cdc8f9003d 0x24d400f47ab9262 0x1efe48a801e8f63 0x7a3e0c8e1003d) (w 0x203400f48779242 0x22ae48c801e901b 0x7a463c8c7003d 0x20cc00f47e78fce))) (q (q (w 0x7600e84b8803f 0x12e2419c87b0971 0x6425c40138026 0x12e644a88328033) (w 0x17723b4c8950ed1 0x8743bc45dd8452 0x1e0644987808ef3 0x115a226c8790899)) (q (w 0xdcc52044578452 0x1e0e43387829067 0x1e4a3c7c88b0f1d 0x21cc3cd487b90fe) (w 0x1eae44e87aa8f37 0x1efa3d8c8a10f61 0x21bc3e047bf9106 0x21de44788768f83))))) (q (q (q (q (w 0x22aa406c8011019 0x21ac4634895910e 0x1f6e3ed87e69157 0x2aaa00fc827003d) (w 0xdfc52147e783b2 0x23863648b58918f 0x109247cc00d136d 0x1282212c9c1141a)) (q (w 0x142c488c63108be 0x2b740158248922b 0x743e249198676 0x24764bf80130032) (w 0x18c428584630941 0x4ac09084509243 0x24a61f689c0924f 0x97c498c6c70c15))) (q (q (w 0x1f4438c8348926b 0x4641fb8999136f 0xc7c32883e09483 0x2e1c19f833b0bda) (w 0x62521c6330476 0x932555c5a50b5e 0x18b45358299057e 0xfdc4e04b5984c2)) (q (w 0x2b741f0833896d3 0xcea5f0c6a10dc2 0x2f9611d8be38642 0x10a251fca51147d) (w 0x18fc24f4be794ae 0x1ab449d4be98a16 0x189c335868a97d7 0x1c04176841897db)))) (q (q (q (w 0x23d25f7c6d91536 0xcea5f8c3f307da 0x2fd618e8bf38472 0x2fde1dc83bf1055) (w 0x297e52f825d08a9 0x1aac5fcc6ad12dd 0x1ab435788ce97f7 0x68c04d81a697fb)) (q (w 0x181a04dc1a7013a 0x2ffe335809d84be 0xd92600c3ff0891 0x300e364813d177e) (w 0x301616f82eb016d 0xc7c603c033066d 0xb7c15982af855e 0x2e042258445058a))) (q (q (w 0x302636c87009703 0xce25c0c3d11701 0xaca157c31f055e 0x302180c30d0602) (w 0x8ac5ec827f00b6 0x3ac43d430d84e2 0x303606e81549817 0x2dca607c2510bf5)) (q (w 0xd0c13e4c11863e 0x87c13c434382a6 0x4cc06a4c138442 0x5c4190851b182b) (w 0x1cd41a14c1781d6 0x7f43f743438e96 0x2c3944c1990b6 0x44c389411d823a)))))))) (q (q (q (q (q (q (q (w 0x306e08583488e53 0xdac09d840106c5 0x53a60ec6c9063a 0x30220b7c27902de) (w 0x302260fc6c10b7e 0xdac56a4c218d82 0x139c2da891c9847 0x30963608afd1842)) (q (w 0x1142005c00b0e49 0x1a6c190853f0272 0x309e15f82488e4b 0x1644392833d061a) (w 0x9c429284610b96 0x1e643de874b0a26 0x133404b430d8f76 0x8ac06b816e899b))) (q (q (w 0xc741b58ad50672 0x3640a7416f8d92 0x1c2c3a847258216 0x10ac1f383eb0686) (w 0x304c3b9842d0776 0xd0e39a87250e96 0x1132385c2510bf9 0x1262614c0ef0206)) (q (w 0x132448e4c2b88f6 0x27fc2678c24985b 0x269e23b89a6984b 0x30be2de85b71239) (w 0x1e6a618c0d90e21 0x30ce0098019003a 0x1ec261ac1090a7d 0x30de4c380130032)))) (q (q (q (w 0x30e604680770181 0x111a5cdc06d1735 0x13dc0604c3b8812 0x28404780b6987b) (w 0x31061b58362987f 0x30764808c1d11d1 0xd22621cbd90181 0x4e45024c45821e)) (q (w 0x54c06e8728940b 0x217a392c1550e4a 0x1cf40d147298b3a 0x31264e286f6988f) (w 0x14f2496c1391259 0x11fc00c8c4b8b7a 0x15fc230878f0272 0x25ac28985250ada))) (q (q (w 0x30e45cd87c4989b 0x1ca6394898a989f 0x314609981390f89 0xfea5a2c13d1689) (w 0xff46104c53811e 0x55262ac9ff0caa 0xc741cb4c5781ae 0x30ea62cc33f067a)) (q (w 0x1c3c3aa4c5b83e6 0x1b1423e853a98bb 0xc741b5833898bf 0x2dae2088b6a98c3) (w 0xd2a631c4151811 0x1cd438c815304e6 0x3196389877a84e7 0x319e364813b1641))))) (q (q (q (q (w 0x100c22183cd1799 0x4d43d54c6986d6 0x87c13d4c6b827a 0x7f461d4c6d8442) (w 0x2e00580e49877 0x3152072c22b18b1 0xf3c4204c5587a2 0xf446304c5987a2)) (q (w 0x31c639a87bc98df 0x1a423abcac90ead 0xf4456a4c738cd6 0x100c2214c7586d6) (w 0x31e632a83fa98ef 0x1a32638cc710d99 0x31f63128c7b8a1e 0x310263fc47d0c09))) (q (q (w 0x15c29e4c41863a 0x320e01b84509903 0x922642c0ef0f1d 0x17457b4c878caa) (w 0x3226590893a95ef 0x4f409a89cf0f1d 0x1b246448c8b8a26 0x9413d4c8d9276)) (q (w 0x1844b3815504a2 0x42c64487110d8a 0x2bdc48d88890212 0x22244b4875304e6) (w 0x20ea647c7350e96 0xec44b78c918b02 0x323c1f384290766 0x7ac49d8c8d11d2)))) (q (q (q (w 0x1ef43b982f505e6 0x172c2c8854d0d9a 0x7ac36687bb0f32 0x16744b84c8d8a9a) (w 0x1e6464585cb176a 0x216c2a686cd0f76 0x307648088e9183a 0x259c24386c50a89)) (q (w 0x9ec60b82510f1e 0x55439280251076 0x2224389802100c2 0x42c0848af71236) (w 0x17f2010c10f10b6 0x1b144b3825108e6 0x424010877b1912 0x164457b893b0a26))) (q (q (w 0x1744139802189ae 0x1d2c52d87990b96 0x1ef43d987bb0e6a 0x24ec60e854d0d9a) (w 0x643c74025991a 0x3132139c013003a 0x20ec42d8101182e 0x24ec01281df03a6)) (q (w 0x19ac38340258d5a 0x1c9608187aa89af 0x1b323bdcc71029d 0x9fa57bc7490f72) (w 0x2d3260ec1550e62 0x18325a6c3d1113a 0x392626c6c10cd6 0x3960aa827f01ae)))))) (q (q (q (q (q (w 0x1b32641c2231905 0xda252bc42d14ae 0x164429e4c898276 0x1d2c0724c8b8212) (w 0x39613881490e6a 0x2c82619c9071865 0xc643f04c8d8d92 0x323e1df8a568fc3)) (q (w 0x162a649c10f0695 0x27fa64ac5250992 0x32661ed8c978caa 0x2f264dc2af0565) (w 0x1fda64ec0a709fa 0x114a64fc7d50b02 0x14ec00c8ca1803a 0x15b42bf89cf134e))) (q (q (w 0x323c41d893b0a26 0x1644360896b1116 0x1eec3cc81eb0b96 0x25ba647c54d0d9a) (w 0x172c2c88c8f1842 0x10ac1f287bb0f32 0x153436687bd0ee6 0x1ab4480802503d6)) (q (w 0x9e415e873e991f 0x3941b48061049e 0x216c364831d0276 0xfbc1f983f111d2) (w 0xf941cc8c8f12e2 0x1ef43b9874b0856 0x7ac52b86cd075a 0x942a683291202)))) (q (q (q (w 0x396356888912d2 0x7cc5e6830f088d 0x31544b742bd8812 0x222c2e585910d56) (w 0x1b343dd879912d6 0x306418643998a9a 0x54c06b80630fde 0x296c4458021029e)) (q (w 0x1cd40b788e90f66 0x216c27687bd0e96 0x17442e5859d1276 0x25c4355896f07a2) (w 0x1b343dd87990732 0x2e6c3c740218a9a 0x305c18c850f1872 0x20ec0b7c85b0fde))) (q (q (w 0x7140ef81d303d2 0x9435680e50042 0x172c1b381528043 0x14ec2a085910212) (w 0x143c3f740258a26 0x9402d8063093e 0x1b14308854d1276 0x186430b896708fa)) (q (w 0x31e434940258042 0x5bc48040e5888e 0x7ac0e981e91076 0x186401281c503be) (w 0x19cc55040218042 0xbcc17a8752804b 0x19bc132860682df 0x31a41878bcc861b))))) (q (q (q (q (w 0x1efa1ccc6c30806 0x254400e80130032 0xdac1ff84428e7f 0xdac20084429737) (w 0x30e6356894a9833 0x1a8c30240218042 0x189423e866b0a8a 0x10ac547827c98ab)) (q (w 0x2df434e8706951f 0x19ac6268c550c0a 0x14fa5bec47d0d8a 0x2eea626c6c9168a) (w 0x273c19080ef15ba 0x1b0409c87289777 0x1f1423f853b0a7a 0x164462683971776))) (q (q (w 0x1ca628989cf1132 0x1b2423f813d0a81 0x157c23b8c2c98ab 0x3bc06a8b430a4a) (w 0x313462a87c5026a 0x313628989cf063a 0x84634c6b112d9 0x3264528870098f3)) (q (w 0x946124c8f8db2 0x226464c8a5115fa 0x96364898912fe 0x1a3a612caa11935) (w 0xb7c48e86530986 0x2a6c37f85b50b76 0x1b6464c8c250ce6 0x26244bf88990d82)))) (q (q (q (w 0x1cbc3b78428984b 0x941cb8c249937 0x30964e286f8804b 0x328e4788c4d1285) (w 0x69a5b0cb61181d 0x1d9404c8ca58e76 0x85c0878ae9017e 0x24241f7814910be)) (q (w 0x3144617853c842f 0x85c3128b8e994f 0x1fd4287806d093e 0x85e48482f105ee) (w 0x1dac5c7c9ab0691 0x43c10b842b1953 0x1f1423f8ca710be 0x23c41cb83ef1776))) (q (q (w 0x31344e785810afa 0x262c4a185130e52 0x242463c8989004a 0x226413885c70292) (w 0x2f32012c02112a6 0x1e7c13e421787fa 0xc0c1fe8bb88e53 0x404630479f861e)) (q (w 0x18945be4bb9879e 0x3136358898896fb 0x25fc2c882171932 0x26e429d4c799132) (w 0x303c2fe866108da 0x262c3608c789957 0x7f42234c7992a6 0x30b2657c319195b))))))) (q (q (q (q (q (q (w 0x3bc06a85250ab2 0x1a6c23b847f0f8a 0x273c6288b210a7a 0x392616c9430a26) (w 0x39618c850f03fa 0x1674658cc2d10bd 0x254c4b6859118f2 0x246263cc0250042)) (q (w 0x117428084990052 0x16ec29c8b47123a 0xe645da8b750b6a 0x14e644c831d06d6) (w 0x185460784d90bf9 0x1c646494b4784a2 0x32cc3d28caa9967 0x25dc12886150d82))) (q (q (w 0x2df6658827116fa 0x32ae312866b0989 0x3132658ccb30f49 0x303c330868f0ca6) (w 0x25dc30a82511962 0x18c3fa83191956 0x1e7c6554cb18a02 0x26ac6494cab8cd6)) (q (w 0x1492659c2510e56 0x250c2898cb588b2 0x25dc659814d01ae 0x24740878cb11956) (w 0x16d42df85bb10be 0x1b0429c88f116fa 0x25fc44c82711316 0x94010895312da)))) (q (q (q (w 0x16fe2898c5e8a73 0x148c3778c870679 0x14ec24c86950d36 0x15f42b5891d08ee) (w 0x273c358898907a2 0x16c4b682710a26 0x250c03187f50a1e 0x2df6010802512a6)) (q (w 0x18544bb85bf1285 0x54c4d68ae898bf 0x32c634186ee9957 0x11ca655c10f1955) (w 0x8bc01f80c518ca 0x17f40a681a70346 0x1e8c399873b04f6 0x1d8c3b286630e92))) (q (q (w 0x25dc1288ae9169e 0x217c2df83f7021e 0x24ac44b8c2d1286 0x328c5be8c5f12a6) (w 0x31e4010895312da 0x11f424f40c58a72 0x140448e4b7d8c4a 0x1d844d94c2d89ea)) (q (w 0x302632cae918bf 0x134661781fd09a2 0x9442688c6510bd 0xc642878b7d12ee) (w 0x254c02d80630fea 0x2df62a985c489a3 0x3194127860d0cda 0x314442f86f10b8e))))) (q (q (q (q (w 0x1b14312847d0a82 0x1d9a628c513139e 0x8b406c816d007e 0x5340d181a7045e) (w 0x1ccc39d827b0bfa 0x1d9433287490f46 0x43c5748b4f0ec6 0x30bc41f885f07ee)) (q (w 0x1ac44c4857d0b02 0x31444bb861504a2 0x314651894309a2 0x225c0128c790a72) (w 0x254c4b6892b12fa 0x296c5b840258042 0xc642878c4e818b 0x242442f87f5182e))) (q (q (w 0x7ac0e981e9107e 0x254c01281c503be 0x1b7437740218042 0x2b5456d8248804b) (w 0x19bc306422d86e2 0x2a8432a86ee845f 0xbc434844d18566 0x2ce411645398cc2)) (q (w 0x320a116c70d083a 0x1c643d2441d8032 0x54c4d6834c8ccb 0x261c00e8c368ecf) (w 0x2b6e6128794935b 0x17f24fcc9f90b95 0x1ca630a82510e52 0x2d3e3b287330299)))) (q (q (q (w 0x1cc613e873102a5 0xc3e18783030565 0x2dc61138223066d 0x110a612cc9907f9) (w 0xd9c2e74c2f861e 0x40c00f436782aa 0x11fc6504c378202 0x2f640ce4c4f88ee)) (q (w 0x3bc2294c51867a 0x328628989ce98f3 0x14ea22ec45d0941 0x1742651c4770b7a) (w 0x3bc61b4cb38f3a 0x2e3e1f78b8e986f 0x182c30282e904d1 0x32e6287849e996f))) (q (q (w 0x19242ee4cbb80da 0x127c0168496997b 0x33062358496997f 0xd12661c63b0da9) (w 0x26ac1a64cc584a2 0x33260778524998f 0xce2665c251151d 0x133c4ff4c07980e)) (q (w 0x333e0238498999b 0x1aec668c63b0da1 0x1b9266ac02119a7 0x4f429e46e58aae) (w 0x146c22a4cd788fe 0x172c3e386f299b3 0x336e1c186d28f8f 0x2f266ec671157d)))))) (q (q (q (q (q (w 0x1bfa66fc305014a 0xce2670c673082e 0x2392671c10115b2 0x18ec66a8021160a) (w 0x1adc3684ce58042 0x3354358894a99cf 0xcf2674ccd512aa 0x92424b8ceb8a46)) (q (w 0x1a4432a86ed09c6 0x1a644e7869b0d26 0x127a676c4f50da2 0x1e9402d85fd08da) (w 0x33b41788343151e 0x253427a861504a2 0x1ae439f883707de 0x15f42b5858112ae))) (q (q (w 0x244c1388ce70da2 0x8449b894b129e 0x339466a88fd03d6 0x52c663434399d2) (w 0xbc42158a8f0ed6 0x1854128873f19da 0xfbc2be894d0ad6 0x1b4449b89570d72)) (q (w 0x252c138834319ce 0x339466a88fd03d6 0x8431d802119d2 0x52c1c186d68297) (w 0x43c42b414b8042 0x30be1578c2e8687 0x86010863b0295 0x1bbc6038c87066d)))) (q (q (q (w 0xd220a5c6950d36 0xbe2663c10f07da 0x9c05e4c5d98ba 0x95c1b04ce5817e) (w 0x2ffe3138bfe99d3 0x114a57cc10f15f1 0x15c42b280c70026 0x612676c0550a4a)) (q (w 0x12b42c44cef819a 0x1e643dd45898b1e 0x33c622f82488b1f 0x2f405f8027012d) (w 0x33ce2d887ae804f 0x107a67ac4e50911 0x122220dc41b0556 0x11f45a1441f89c2))) (q (q (w 0x1ec07b816899ef 0xff41e68b4899f3 0x33ee3618afc9693 0x33f608f81250f05) (w 0xf1c5e1830f1801 0xdc1244b6d96da 0x2e5e3638b9699ff 0x1e7e35f866b0f3d)) (q (w 0x592680c02b1605 0x172a681c3650092 0x1a0c4ff4d0594ea 0x2bf43398bc30886) (w 0x342603a81689a0f 0x1152311c6230da9 0x18d436a4d0b80e2 0x343e09281669a1b))))) (q (q (q (q (w 0x34465e883fd0889 0x179e01b85e70491 0x344e0b1804702d1 0x17ba678c46119e1) (w 0x2b741244d15970e 0x17b268cc33b1a2f 0x17b268dc6510482 0x176c2f54d1d8bb6)) (q (w 0x29416e80b69a3f 0x2e8e1768ba29a43 0x1e0a691c5130a81 0x1c32692c10301de) (w 0x2f0618e86bd1782 0x9b2683cc251a0d 0xc045624d2780a6 0x2aa42e543c5878a))) (q (q (w 0x34a60268140958b 0x2d4a4f4c9e90bf9 0x1adc60443c5878a 0x179e56e85e696a7) (w 0x2922695c02f016d 0xb741364d2d87f2 0x2b52698c35f1a5f 0x142c3494d2d9a5a)) (q (w 0x2a7e1ec8a9e9a67 0x176269ac5931a09 0x8841a34d378a16 0x34ee08b85329a73) (w 0x1eca69ec37f142d 0x176c3544d3f9356 0x1cf41fb81a29a83 0x350e4d9859d0fa2)))) (q (q (q (w 0xcfc19c83211905 0x20c40ba88509a8b 0x352606f814e9a8f 0x351a6a5c1eb029d) (w 0x14da6a3c1d303be 0x353e2cf8d4d8e2e 0x1c5a6a8c0c90899 0x2eba6a9c59707de)) (q (w 0x113c08c8b2f0b3e 0x35563398702975f 0x11326a8c0f91aa1 0x1abc4624d5781ee) (w 0x356e22f891a9ab3 0x24aa6aec6ad1235 0x113c4e54d5f8d56 0x3586230844c9397))) (q (q (w 0x246a26bc6bf09ad 0x2314356833d0486 0x60c1d3839f0d5e 0x35542684d63801e) (w 0x359636c892510f2 0x19dc6b3c4790c09 0x35944624d698d7e 0x358c22681790d5e)) (q (w 0xfbc4998d5107ca 0x243c355892f0b02 0x24942be801c9ac7 0x35b62c088309ad7) (w 0x16444fb8d6f83ca 0x243c355892f1ac6 0x7026b1c547089e 0x38c0c44d718156))))))))) (q (q (q (q (q (q (q (q (w 0xbdc39087270116 0xc491887502de 0x60a001c4a30012 0xce4004c31f0642) (w 0x231400188a9070a 0x160441883b70762 0x10a421583ad0572 0x5ac3de87730e72)) (q (w 0xcfa001cd510292 0x1bf2045c3850476 0x247c071c6bf0cd6 0x60a0c4c6d90c2e) (w 0x22c5f2839f07ba 0x246c0c488a9070a 0x1abc36688c50d5a 0x1c5a001cd510006))) (q (q (w 0x22e2278aa50b2e 0x16444fb44a38a8e 0x243c2a3844f0006 0x35bc6b184a31266) (w 0x237c2ac88f7121e 0x1c86355892e8007 0x311c3c640038006 0x272c2cc81190e4f)) (q (w 0xc42883ed03b2 0x23dc46f816b0a8e 0xbe439187588007 0xb4c0588275013e) (w 0x6942e786cd0572 0x1ecc214842b068e 0x1dcc38c873d0f2a 0x1c252878d1352)))) (q (q (q (w 0x270a003c1d907da 0x117c6ae409f8a26 0x354428980b18a4a 0x245c0018913121e) (w 0x6963628c7e8007 0xae608c844f1a9d 0x129622787270a6d 0x1c0a391cd5f125d)) (q (w 0x243a393c6710b5e 0x270e49787598ae6 0x311e00e80130899 0x15cc3904d4f89f2) (w 0x270a001c90f0006 0xf3c0c14d5f8d56 0x1a9c5c14d63873e 0x35ce19c8d451adf))) (q (q (w 0x35d61c08d511ac6 0x58a6bbc23b1235 0xe7c6bcc18103f2 0x3340688339134a) (w 0x26966a883811aea 0x5fa6bac07b02d1 0x11346ba820503f2 0x35ee36285409aeb)) (q (w 0x1b1423e85db196d 0x186448f891b1afb 0x35fe45486110c2e 0x9126c0c45f0a49) (w 0x2140b24d838596 0x361e0b888309b0b 0x1c2a4fdc6c513f5 0x14146a74d89889e))))) (q (q (q (q (w 0x355e0648d569a9f 0x1abc46289a5121d 0xcfa001c5590006 0x1b324d2c23b06fe) (w 0x2c44874d8b84ee 0x30a4121844d01a6 0x2c6356891b121e 0xc7c19085810305)) (q (w 0xf4461480b1067a 0x2c6355892f121e 0x247a6b8c5b11ae1 0x15640584d8d93f6) (w 0x363e23e849c8163 0x364633885c10e05 0x1bba660ccbf1981 0x3fc2264d9387aa))) (q (q (w 0x2c46ac4d958192 0x365e2c0890e8163 0xcf41cb823b1ab9 0x6041cf8d998672) (w 0x366e06880c90d96 0x1b2c21483ad1b31 0x17046b24d9991ee 0xf941f789331ad6)) (q (w 0x117c2f94d6582f2 0x18446bf823b0c9a 0x1ed469d86cd1226 0x36643b5876f1352) (w 0x1ab448d890f1aca 0x357c48b854d1b36 0x113c6cb883103ba 0x237c001880b0ab2)))) (q (q (q (w 0x32439080b111ee 0x361c4284d6581a2 0x35966b28d589ad7 0xce419e8239072d) (w 0xe9c1cf8d591852 0x1b2c2ac81870306 0x2c46b2844d121e 0x1c844878d6d0006)) (q (w 0x33342e080128007 0xa94155839f17aa 0x249443c818302fe 0x11342c080b18d6e) (w 0x35c4d78d4a9acb 0x120c2ee84690a4a 0x16f429f853b0212 0x60c0bf80131646))) (q (q (w 0x1aec28985810afa 0x1134492808b1226 0x35966b2893307de 0x3fc0098ca302fd) (w 0x1aec28985250afa 0x35942a4891308c2 0x129207fc44d124a 0xe2252c1190b32)) (q (w 0xe440fb8247012a 0x91e0b281610712 0x359622781091a99 0x91c6b6c6350da1) (w 0x244c2cb807b1aca 0x149434c85130afa 0xa9449983ef1ac2 0x16040c1817f0162)))))) (q (q (q (q (q (w 0x245c07f880b01f2 0x3382058c44d0ae6 0x24cc35b80ff8db2 0x237c058890e848f) (w 0x23dc001892b0ab2 0x35861c18c068163 0x246a6b2c4fb0bb1 0x53a6c3cb7f0d6a)) (q (w 0x366669d89bb9376 0x23126cdc913022e 0xe7c1d48d611b0e 0x2c46cb8183074e) (w 0xc4958559089a 0x59424a85248163 0x26826c3c38f0dae 0x244c06f85491376))) (q (q (w 0x113c19c8a2b118a 0x15026cec10f039a 0x244c35d8d9f88ee 0x36826d1c5491b43) (w 0x53c39589a91342 0xe0c46280df1b46 0x361c405810f1b3a 0x113c2b98917039a)) (q (w 0x5dc4288831121e 0x33406980c902f2 0x2494267801d01a2 0x112c16f8a5882ef) (w 0x5e64928879088a 0x5e410281f90301 0x28ac6cd49a1871e 0x37c10089171b46)))) (q (q (q (w 0x7140c888310302 0x113c19c8179118a 0x14fa0bcc9a11016 0x26ec2994a598d76) (w 0x113c0ef8da31b0f 0x36763ac89169b37 0x366e08b80df1b36 0x34c6cd8d971061)) (q (w 0xe0c4628da1019a 0x5dc4d0880b02f2 0x249437784cf003a 0x34406680d30192) (w 0x24946cf801c82ef 0x5e635d80cd01a6 0x5e44d0c57d121d 0x366e1c4833882f3))) (q (q (w 0x23126d0c63b19cd 0x117c48d8d9b0d6a 0x1524487880b0a4a 0x178433b8cbc9b47) (w 0x27fc35486d10dfa 0x2bec2c889330d6e 0x35aa2f0c44f13ee 0x17844fbc1d903ca)) (q (w 0x34406980c91b46 0x244c4d0801d1b3a 0x24940bb88f702f2 0x150427085c482ef) (w 0x214415c89130a7e 0x142434942b99266 0x33543f286590c5e 0x366c454880b05ee))))) (q (q (q (q (w 0xbc44628339070e 0x1dcc214842b076e 0x16f437b801d0fa2 0x296448989250b22) (w 0x14ba2f0c3ef1226 0x1bdc3e587871b46 0x5c441885e10b2e 0x1d6448b89f70572)) (q (w 0x34c064844f07de 0xae649980d1019a 0x152406f89bb0a6d 0x202c462811703be) (w 0x1b4c227838f0706 0xe0c19c45e18b2e 0x1a542f08d9c8cb3 0x722f0c6d91266))) (q (q (w 0x249429f85bd1342 0x6042f089130d2a 0x23dc06680d31062 0x1a5436e86d90572) (w 0x35e20bbc1771b2e 0xae61cf83d7071e 0x243c29284950dad 0x33406980c902ca)) (q (w 0x26ee3148ac08bc3 0x2a341288d6b923e 0x15cc48b89f71af3 0x243c1c888a9075a) (w 0x178c3148cbc93ef 0x1aa448786d10a4a 0x27dc49986b70db2 0x34406980c90bc2)))) (q (q (q (w 0x33406482b911ee 0xfbc12340c982ee 0x2a8446242478852 0x1cd46a580df048e) (w 0xeb449288790ee6 0x1e342a481dd022e 0x15cc48b85491a76 0xe7c22788310302)) (q (w 0x5e44898195121e 0x77c2a48d9882f3 0x3674123c117089e 0x16f400e42b981be) (w 0x244c4878a590afa 0x20c40c088c50572 0x5e447b83d707a2 0x5dc1cf80c91016))) (q (q (w 0x249405880d3019a 0xc495855911be 0x3262898c948163 0xe412186b11235) (w 0x3254069845508c2 0x1cd40a9805b10f2 0x1ce40c68089022e 0x113c2a48d3b0f1a)) (q (w 0x231461480c91226 0x77c497816b0d66 0x1962044c831122e 0xeb41df88f70012) (w 0x1acc4628c290112 0x2312004c831125e 0xe7c6cd80898d66 0x325435380d30306))))))) (q (q (q (q (q (q (w 0x24bc004880b1aa2 0x21441f684a48013 0x222064c1c503de 0x3240b481778712) (w 0x2c4497816b00f6 0xc495844d1b2a 0x32646f85131226 0x5e66ca838f1ae9)) (q (w 0x15640bc80c911ed 0x36544e680031256 0x36544e640c9889a 0x24ac0588009089a) (w 0x5e646f85590006 0x63648f8d891151 0x128423c86110c82 0x174400984ed0932))) (q (q (w 0x54c02d84610afe 0x26a439a87a30f2a 0x152469d878d0f12 0x5e42898913022e) (w 0x1134492844f03d6 0x2c400480c91016 0x237c2ac80031256 0x358404440c9922e)) (q (w 0x118429286a7032a 0x365449780c911ee 0x24ac0588009089a 0x32646f85590006) (w 0x24cc48985bb14b1 0x74c1f68d43094a 0x196440588f7021e 0x7435988c51b36)))) (q (q (q (w 0x5c44288cb5032a 0x32406980cd01a2 0x237c49280091b2a 0xc495855902d6) (w 0x2648b80b1125e 0x10aa064cca90851 0x2448740d185ee 0x5e64928d4e8013)) (q (w 0xae61d483a30e01 0xf821d4c38f0dad 0x366c56e839f032a 0x23146ab86d30d36) (w 0x24bc0bb84230d66 0x5de001892b0162 0x23dc0cac38f141d 0x5de001892b02ee))) (q (q (w 0x129647b83830111 0x17863d187cd140e 0x362445483870111 0x18ec36b85910bc2) (w 0xefc6bc45e19ad6 0xe1c1c188a911ee 0x64441886b3118a 0x283c0c8c5d9038a)) (q (w 0x2b022f0c1790bc2 0x45c29b45e38c3a 0x24ac2ac85e08c3b 0x24bc46f80090006) (w 0x113c30e45e18162 0x19661fb8c448c3b 0x187436886bb1225 0x1ce61c18a0e8c3b))))) (q (q (q (q (w 0x1e2c3e78a0711ee 0x164435988c50c3a 0x5e40c8461d8c22 0x178430886d70c3a) (w 0x202c2ac80b1125e 0x24ac46f800902ee 0x339c49940098006 0xc49580090163)) (q (w 0xe001892b0c76 0x14fa004c1ff0bb1 0x6120bbc53b00aa 0x18a449685dd1646) (w 0x5dc2af80150c6a 0x249448785130d76 0x121429e41798006 0x5fc00c8139090b))) (q (q (w 0x1aec28981768bbb 0x5e60bc8bda8bc3 0x150230ec64d0bd9 0x141400c462980a6) (w 0x6442c88d4c8f13 0x283c1c4880b022e 0x2241f7844f0a16 0x1acc39c88c48113)) (q (w 0x245c4e1808911ee 0x22646f81791226 0x2260448da11265 0x152404583ef0949) (w 0xfbc1288a9c8323 0xe4447b88a9094b 0x165c0c8880b071e 0x24bc31d86d70162)))) (q (q (q (w 0x15241288aee8163 0xe3c1c6880b1152 0x152404547cd889e 0x1f3e22f85ea8117) (w 0x362430a89f31235 0x2a2c3b1890f0f46 0x202c1c888a904a2 0x1f3447b83ef0116)) (q (w 0x1b4434b86b71266 0x152469d408b8dae 0x18ec04547cd889e 0x237c0bc89130162) (w 0x22604489bb123e 0xd1a058c597140d 0xfbc25141798e32 0x270e22f8b2c8947))) (q (q (w 0x27de356891b121e 0x60a577c5bd0031 0x62622c6dd0ac6 0x350e2ac857d090a) (w 0x14f42af8aef02fd 0x2bbe00a847f0afa 0x2bba220c3fb0881 0x243c390812d0b02)) (q (w 0x2244958003124a 0x1a0e341844695df 0x157c2e0857d0031 0x1a6449982b91a9b) (w 0x17a447b8b830946 0xce419e86ef0702 0x31140c183a7073e 0x1aac4978015124a)))))) (q (q (q (q (q (w 0x3ec2ac86ad1236 0x24bc2c086af118a 0x172a1d3c90f0d56 0xf441c08445038a) (w 0xd2449788c507ca 0x1e5447b86ab0d5e 0x1e344d480070e32 0x214408c85991396)) (q (w 0x2bbc4898547074e 0x224495800302d6 0x1ecc366400791be 0x246c1e889a4874f) (w 0x269635586ad125e 0x18fc53f80571975 0x246a4e5c07306fe 0x1ab4308847f13de))) (q (q (w 0x1ed43e686cd1226 0x15343ca87971352 0x29fc02b849e93df 0x27bc2e784ed0c7e) (w 0x1cc4e587e503d2 0x2bb24e5c54d06fe 0x26744d487b31b16 0x153422781170f9a)) (q (w 0x2bbe2a685ca933b 0x1b405b8c53088d 0x1f9405081730602 0x7a44288d631062) (w 0x7140e98d4703be 0x1f9600a892510f2 0x1cd402d8c571b01 0x244c3ce89ef0a26)))) (q (q (q (w 0x35743f2899d15de 0x1f962a689cb1152 0x35624cec5bd1409 0x5f23f2c80b0fca) (w 0x160461082b90812 0x24946a1417d8d82 0x24cc2ce88510272 0x1c842c8801502fa)) (q (w 0x22a406b89a482fb 0x1b344188189048e 0x1ecc49788c50b02 0x26a435586af1266) (w 0x5f448987cd0b2e 0x202c3f285910a9a 0x224391417d921e 0x1a5423f85448313))) (q (q (w 0x1b740c281390d3e 0x62123c563002a 0x61412385bd0b06 0x249436e8563188a) (w 0x268400c4247802a 0x157c6cb817f0b7a 0x17720bfc015124a 0x24943778559099e)) (q (w 0xe7c5ad4563802a 0x91c0bf80150ac6 0x6246cb80030312 0x8ec34b8a9282ff) (w 0x18444548d4d1812 0x1b3413b885107ca 0x2314494834902a6 0x1ecc1a5891b121e))))) (q (q (q (q (w 0x1abc49987190e6a 0x128c3c689a90d5a 0x5fc48981170f9a 0x5f447b81eb0312) (w 0x2494003880b0a9a 0x237c044892b0006 0x1e240849c8007 0x243c0018573122d)) (q (w 0x263c50689288007 0x5fe0ee842882fb 0x1c8a0c4c5ad1409 0x10a2001c0890006) (w 0x91e1f6808983a2 0x352251c3150d25 0x48c07383210a36 0x177628989fa8ac7))) (q (q (w 0x311a391c6dd061d 0x193401247e58032 0x1f9649287e4804b 0x1a3a4d0c571121d) (w 0xe140b449a585be 0x12124e5c08501f6 0x1ec4904485825a 0x308628b8d8093df)) (q (w 0x31162d185a90fc9 0x311e26e84df0e05 0x2da2629c479092d 0x1b42548c1191522) (w 0x315e35d8b698c7a 0xd226a1c6b3125d 0x16cc0044d4787de 0x24cc54888508013)))) (q (q (q (w 0x113c2d285a71523 0x16bc5484d4d8b22 0x113c6a687e50b62 0x2a4662289130b22) (w 0x21441df81f51061 0x1d644978baf151a 0x339c5ed89331226 0x22a447b82510c76)) (q (w 0x1d660e283870706 0x231448785731a85 0x247c54885d90eb2 0x357c49589a11376) (w 0x357c4958a0f11be 0x20c6074844c8eb3 0x27ea3acc50b0eb1 0x3e441849a18a36))) (q (q (w 0x2ebe04289189523 0x59434c869b1b02 0x424594838901f6 0x1e1c3e685371016) (w 0x165c503890f0f96 0x1acc4628ce71266 0x18ec3ac8917089e 0x1e1e46f8cd31226)) (q (w 0x1b4404586b9123d 0x18ec3ac891711be 0x22e4978cd31226 0x64436b47878f0e) (w 0x18ec3ac891711be 0x36844998cd31226 0xea4405408b8116 0x18ec3c388f70116)))))))) (q (q (q (q (q (q (q (w 0x142404880c08117 0x1b641ee8b7e8323 0x311627a86908f0f 0x350e34984df0d15) (w 0x15f418787e50c62 0x19345bf80250db6 0x249443c86ad1236 0x3536487808b1256)) (q (w 0x24bc6a683d11ab1 0x1aac47b808b1256 0x1b326a6c08b1256 0x21d462e4d4f8c22) (w 0x328448748759246 0x35fc6bb833c9247 0x91c36683ad0d5a 0x153446f876b0f66))) (q (q (w 0x1d6448b808b1256 0x31744d58cc698bb 0x11341908c1510a2 0x237c0018c291246) (w 0xe48785131a9a 0x24ac502859115dd 0x245c6a681eb0116 0x1e6466388510eb2)) (q (w 0xc6a688df0f76 0x18444ed444d9356 0x22a430b8d8c9247 0x214432681391246) (w 0x1ab4663892f1236 0x26ac22686cd0d56 0x24ac6a6854d11be 0x144c3ac89170116)))) (q (q (q (w 0x347a001c003121e 0x22a430b891f08be 0x24bc48d864d1246 0x1b3435586ad0c22) (w 0x24ac2a680030f66 0x243c3ac89170116 0x22a417f8a728007 0x2dfc02d82771542)) (q (w 0x93c31881530d9a 0x246c39a87b30db2 0x26a44998aed125e 0x354c35586ad0f1a) (w 0xc48987cd022e 0x237c4928879089e 0x7ac045892b0a9a 0x35643ac89171a9a))) (q (q (w 0x125a001c08b1256 0x13d4318844d88be 0x19d4345478d88ee 0x18fc312818c8f9b) (w 0x1b343d98a5b0c22 0x237c045892b0c22 0xac4188d80831b 0x125c25086a308f6)) (q (w 0x193422f85eb0be6 0x24ac0c68d5d09ea 0x636001880b0116 0x1f92418c1e50851) (w 0x6362be856b031a 0x244c04589f71255 0x237e26e849890a3 0x248e096853d00e2))))) (q (q (q (q (w 0x3e40748523095e 0x151c489885108ee 0x15ac2be87e5031a 0x24ac3ac891710f2) (w 0x1c84001880b0116 0x2a12001c08b1256 0x1c40b0408b81f2 0x1c862cc85ca831b)) (q (w 0x269a3accc470d1d 0xc48747e58a26 0x2146357892a8007 0x17aa4fbc5190a7d) (w 0x360c2f54a738d46 0x2bbe3518a858bde 0x128260ac50b0941 0x21444624c2989e6))) (q (q (w 0xc428c36f06fa 0x347e12f829898bb 0x59a6a6c0e91841 0x29ca6a8c12b00e2) (w 0x3ec19c8b830dda 0x24bc48788c5063a 0x317400186ab0d5e 0x355c50e892a9aaf)) (q (w 0x340a6abc00318ba 0x18c46ab4d038256 0x357651780029aaf 0x355c48d86ad1256) (w 0x22a2428c00310a2 0x184c30c891f04be 0x2142504d578006 0x358e12f83649ac3)))) (q (q (q (w 0x5926b5c0fb0675 0x31542478a9118ba 0x1b2409785130a82 0x245c2a38913121e) (w 0x2a4642880031abe 0x357262ec4ad0b89 0x2a446aec92b06fa 0x1ac46ad4a918006)) (q (w 0x1b244894d7590a2 0x2ecc4998aad154a 0xc741b780fb15ba 0x357c48b86af118a) (w 0x113c36687b31352 0x2a44001892510f2 0x3ec63748c58846 0x231447b8d59122f))) (q (q (w 0x23160018d75125e 0x23de35e837d0da5 0x231600188c51ab9 0x22a43528a4b0c15) (w 0x184c30c8365123e 0x117c230891b1aae 0xc43c86d51256 0x246e462861110a2)) (q (w 0x24ac48f86131ab5 0xc48d86bd0d8e 0x356a48dc8c510a2 0xde449588a90c32) (w 0xc462891b06fa 0x118449348c590a2 0x21440018879118a 0x8ec073833a90a3)))))) (q (q (q (q (q (w 0x2316042816690f3 0x243a48dcbaf02c9 0x1b0c583485190a2 0x1b0c20a8368923f) (w 0x24ce1b68338924b 0x2a461b6823b1545 0x11aa583c0770931 0x2ebe24b8cbf0996)) (q (w 0x337625484f919b9 0x64009801d10f5 0x103c6084d579282 0xacc5618ad91823) (w 0x21ea6acc311060a 0x33626adc0e701ee 0x1b1429e853f090e 0x8ec18f833699b3))) (q (q (w 0x285617d8a149abb 0x357e12d82ff0535 0x12226bac6c706c1 0x125c25084e30096) (w 0xd4291846a9aef 0x35fe35f86049af3 0x1832557c6c7155d 0x9126c1c66b0d7e)) (q (w 0x17ac1638d89806e 0x20ba6c6c5ed1b17 0xb7414c4d9587ba 0x2a8419a8d97853a) (w 0x36762ed89349b33 0x1f5a5dbc4f7176d 0x2a5a6d1c1ed03b2 0x744064a9783d6)))) (q (q (q (w 0x369640d80130032 0x369e28b80ef0e29 0x1e221d1c3a30305 0x294467d478989e6) (w 0x36a608b834899f7 0x151c2e54dab9356 0xcc01482929b5b 0x197632e85f09b5f)) (q (w 0x14c26cec6211b39 0x32e43ec4db18b2e 0x17f417b805b08da 0x1e8c65ccc1304f6) (w 0x2a2c30a87630e92 0x1adc35c889f111a 0x87c110863b0da2 0xdc4436838310e2))) (q (q (w 0x2cba6d9c38710ca 0x2a626dac76b138a 0x222254cc59f0a96 0x185c30988651522) (w 0x36e61b88a2e9b6f 0x4843bc80f71741 0x21f26ddc31d0256 0x3ec43e4dbd81de)) (q (w 0x4dc07e87789b7f 0x7440ee8845104a 0x326c0a74dc1818e 0x370e16082929937) (w 0x37163bc810310f9 0x225a6e3c3ff19d1 0x40c5f94dc98d56 0x28b609e8a2c9b97))))) (q (q (q (q (w 0x18c46e6c6ad1111 0x37466dc8dcf912e 0x1ffa6e9c57310f9 0x4843bc4dd59b7e) (w 0xc7448d4dd78256 0x36fc548836d1bb3 0x375c07b8bf29bb7 0x2fce1b6831d1bb6)) (q (w 0x375e3bc8dcb10f9 0xc741b2825d1b7a 0xa414c4dbd86da 0x2a6444f4ddb8472) (w 0x8cc6968a5110e2 0xa6414d8845066a 0x4f402381371102 0x8741ab8ddb0ef2))) (q (q (w 0x37446dc88971122 0x4245f987ff06da 0x14c6eb4d2d818e 0x36f40638d2d06c2) (w 0x21c2696c36d063a 0xa6c4228a99062a 0x376c3bc8047026e 0x374408480c706ba)) (q (w 0x2204361889f06da 0x2fcc3ff8d2d0d92 0x37325f9cdb9112e 0x1aac44d4d2d8476) (w 0x224410e8aa11b7b 0xc7419b8db9112e 0xb7c14a4dd786da 0x37446eb825706be)))) (q (q (q (w 0x2a625f9cbf306da 0x34b45f94a998222 0x37325f9cdb9112e 0x36e444b8bf31522) (w 0x97406681409523 0x34b66378dbc97e7 0x37326decdb9112e 0x36e444b8dd79b76)) (q (w 0x19845b587d89bbb 0x304c2fd82f105ee 0x1ef43d9874b14b6 0x152c54c86cd108a) (w 0x36f44388ddd0ffe 0x2a44432822106be 0x1b2444086c3113e 0x225c363888d1b6e))) (q (q (w 0x17a45ec4dbd9b72 0x143c05d868d0936 0xbdc02d846d0fb2 0x296c609827b0bfa) (w 0x1b343de87b30e96 0x3776432821f0442 0x152c6ee8d2d10e1 0x225c6db8a911ba2)) (q (w 0x36046ec4d2d9b72 0x34b43ff869910fa 0xb9c16e835d1a5b 0x220418e833b05d2) (w 0xd76363888d0d92 0xb7c17582ed1a59 0x22341ae8dbd06b6 0x1b24363833b1102))))))) (q (q (q (q (q (q (w 0x375c3ff435d863a 0x36e444b835d174e 0x4d465087789a5b 0x152c440887d027a) (w 0x2d5a6dbcdb9112e 0xbac6ee4b5784ca 0xb746ee4dbd85be 0x22346de836105ce)) (q (w 0x2224637887116ae 0x1aac356833b1136 0x2e8c5d38d2d1b6e 0x3744548835d063a) (w 0x2222696cdb9112e 0x185c30c888d16ae 0xc741ae8ba31a5a 0x21946e88db9112e))) (q (q (w 0x2d5c6e6435d9522 0xc743638ba31a5b 0x37666e88db9112e 0x225a6e2c2631b89) (w 0x37126eecdb90d5a 0x37165d3835d018e 0x36f419b83ad1935 0xf941ff88711b82)) (q (w 0x1ffc6db8dc506c2 0x4246ee88891b76 0x374418e8ba3174e 0x223430b835d01ae) (w 0x21946dc88971bb2 0x2dac6944c9b9522 0xbc433087d905de 0x54460985fb00c6)))) (q (q (q (w 0x1ecc39a874b14b6 0xd6c06386cd0f7a 0xd7406b82210212 0x21946ec888d0c2e) (w 0x22042a581491522 0x36e444b8c9b0d92 0x21c454c884485df 0xbbc1af83ff0822)) (q (w 0x1b0c44f8db9112e 0x375464d86c91102 0x3bc3bc42ef86ba 0x98c43e810306b7) (w 0x34b2177c35d05de 0x36e444b86c70cde 0x1d3c3d4435d9ba2 0x1d2c52d8cb88e9f))) (q (q (w 0x87c11087bd0f66 0x1ea644b861710e2 0x326e43e85731135 0x1b342a686ab110a) (w 0x1ffc1b58dd10f52 0x36e444b861706de 0xd744468a9110ca 0x270c44442ef85de)) (q (w 0x21f21aec6ad10fa 0x1ea6355889b13e6 0x186444485db1ba2 0x2a444328617111a) (w 0x2fa65ccdb9112e 0x592694c511041a 0x1d2c13d805b1b7e 0x36e444b86cd0f7a))))) (q (q (q (q (w 0x219465c821f0442 0x2222696c36f1522 0x375c6964dbb8c9a 0x34b66dc889706de) (w 0xbc46e8850f0d25 0x1ffc03187d91826 0x1ef43a5827b1a5a 0x32e410f82210d9a)) (q (w 0x36e444b8a9110ca 0x34b62cb86f29973 0x1aac3568dbb1135 0x36e444b8cb91b77) (w 0xdbc0978a249973 0x21a512c7ff10fa 0x21f4650851318aa 0x33dc1364dbd9522))) (q (q (w 0x1ec03883650ef2 0xc746de836f025e 0xbbe36482ef1522 0x33de6dc8dcd112d) (w 0x2c8422f85d30941 0x15346db888510fa 0x1b246e88db9112e 0x21f22e9ca2519ee)) (q (w 0x146c5a1848f1992 0xbbc03680770ef2 0x30a400942ef8ba6 0x145c681877900f6) (w 0x15942b88b830d32 0x3ec6b58add19e2 0x1ffc442887d06de 0xbbc440854b0a8e)))) (q (q (q (w 0x36e444b831d1122 0xbbe65c8a911ba2 0x22222e9c06302a9 0x185c30c888d1afa) (w 0x17ea512c61110ca 0xcea548c7630f46 0x2146cc4c298d4e 0x19342f68b87170a)) (q (w 0x222411d8891043a 0x6400e87789973 0x35f62c8853099ef 0x36026ccc1170695) (w 0x35c43e86d10d32 0xd2c3b28733029e 0x7ac1108549022e 0xe243ff838310e2))) (q (q (w 0x221436b8db31112 0x36ce177886d1ba6 0x36ce6d98bdb1101 0x36ca6dbc2411369) (w 0x7e42224db38c76 0x36fe6d98dce9b7b 0x18c1788cad0fb1 0x1ef43a5827b1826)) (q (w 0x32b610f82210d9a 0x1bbc362869f1259 0x289430b864d111a 0xdfc4328cd5195a) (w 0xf941f7887107a2 0x1ffc2a682ef10da 0x225c6e988851102 0x28141ad4a259b66)))))) (q (q (q (q (q (w 0x16442898ca11b02 0x1ab437b887d1112 0x289469c87190fa2 0x225c44082ef10da) (w 0x2adc422435b9b66 0xbbc436822106b6 0x115a1adcdd3110a 0x15ac07789a70032)) (q (w 0x2a4c289857d1942 0x1ab4199887d1112 0x22041ad889f06ba 0x36fc6d988971122) (w 0x16c563849a86b7 0x160441281df02a6 0x21f4444846d08be 0x22142a686ad1a76))) (q (q (w 0x1e2c3998dbf1ba6 0x45c1a587650f32 0x36cc44b87ff06b6 0xd6e11082ef10da) (w 0x1ea21aecdb1113d 0x22343d4c8890bb6 0x1b3430886170c32 0x2e2422f8dcc904b)) (q (w 0x151c4408a2590fa 0x22144d587b3104a 0x1afc57e4ab79ba6 0x1c7c0324cad8cd6) (w 0x304c33482f70f5a 0x17ec2fe846f04f6 0x32b444680658c2e 0x1ef43d9874b14b6)))) (q (q (q (w 0x307c4408547104a 0xf941f6889f108a 0x21c455b8d391516 0x5241c2838110ca) (w 0x14000822106b6 0x374c442829f043e 0xbbc4368db3112e 0x4110806486b7)) (q (w 0x1d2c14f821f000a 0x63d98a5b0f7a 0x143c4f381ed0fb1 0x36ec344400589da) (w 0x1984296863f000a 0x296c11085fb0bfa 0x163dd87990f66 0x1430886131971))) (q (q (w 0x45c3ff800110ca 0xfb44228c1f1102 0x227c1ad8dd3110a 0x1ef438c834b07ca) (w 0xbbc4368db3112e 0xc5461740018442 0x8741e8844316fe 0x21f2002c35b1122)) (q (w 0x36ec432888913b6 0x1b3441286110c26 0x307c440854700cb 0x21c41f68001108a) (w 0xbbc43683e5000a 0x36cc44b8dd3110a 0x33da000c89f0db2 0x15f4650856b134e))))) (q (w 0x151c440887d0a26 0x87e6e988851122 0x40328d3f1a71 0x36cc44b889f043e) (w 0xc2ef10da 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1139510219983609891),(1,1491011),(2,9335178507319499989027),(3,1044962120297414791),(4,1148541613997547665),(5,163423802475829895813851561988),(9,1053962173398220933),(12,1053962173398220935),(14,1053962173398220947),(15,702641815212294172),(16,8412530502476195242009),(18,139103590383803),(19,515044718053547161499015979150),(44,7932847631706153353351),(50,13872766761489503289379),(68,11806208975238779363353),(69,1031441426750316677),(77,26125523834744210752942738446213621525698821931025),(78,74357719601440902302064809),(79,1148536116774953113),(88,14093884482798926438455),(98,1860096054491144230),(100,2398355985748178763798),(104,11806208975237504303121),(113,140204511650014),(114,626468390599008423199957573777),(120,828750302903738501),(127,1148557009710604447),(142,1744450650320982405170890815881220),(161,963870386419859607),(162,954848893111279751),(165,76473671809121789301661864),(183,122105418783587037975224354),(187,1108007568553951367),(188,238048428613670),(190,3210026235790281138205),(191,11806208975238779346969),(196,123709487833223),(198,720660063086346375),(200,7563957791726800871560),(202,16711688345),(210,1071984270166999255),(267,77078097852481246535712930),(271,9408978987811519275043),(278,345768262003079605576786357421379933159574),(279,9076843046385531347110),(280,10773348927599370608644),(290,810742502202318980),(291,11806208974138932191257),(292,1026915284316102788),(293,1026919682362613892),(294,1026919682631049348),(298,10847144907794660253702),(308,819750800968704134),(309,1035927981531660455),(310,1035923583082487942),(311,1035927981531652230),(313,8634103167071704154212),(336,14499618255385133416482),(343,8412562077158187901096),(348,1148553159809392795),(350,631423777164673906712887156893),(354,1139511872942645421),(375,12282404899),(384,8633945523490613641361),(390,9076843046387410460847),(391,1053948428160475298),(403,837769598330101906),(417,7895918079571503816727),(418,19647332212727234408218646),(429,139100637536291),(430,103372528959937787094917142),(431,855785096552431766),(435,240188780625111979652970348552),(460,9408839382824302059682),(465,981889732597473426),(467,226507516346456),(468,136904768495769),(482,70729281719419661156851857),(509,8633945526239057166495),(510,9408893426020367302818),(525,1144019871287656606),(526,70730204155725630730969234),(527,1035950524204638342),(530,215421214167891416913954471967),(544,4746561748935957752424567479206047),(550,1044961021927227590),(552,887298196832829572),(553,896305396087570564),(554,950348591616016516),(555,124804368744580),(558,1044949476517675141),(565,1026937276964839556),(569,1468220762757849094),(570,1468229558850871302),(578,999917328669024391),(580,1035945575865442438),(593,1062977069368484009),(594,4685936917165254303785),(595,15053020595190753755202),(597,923326993851793540),(599,932334193106534532),(602,986377388634980484),(604,119860593524899),(608,127557107761288),(610,130857454641328),(614,887303695062114436),(616,76473782516606729610182818),(619,1148555359436914878),(655,981902380739747986),(668,127557308375089),(670,122060220711062),(673,123709488226454),(689,968373436022988947),(708,138553499222172),(711,3088737),(735,127008492937429),(745,84628054184646193696636945),(750,127008023158934),(752,1121518367436087431),(753,16711999717),(755,576939604692820297115325735060),(782,1139538264443338916),(785,136905708331192),(788,9076766473646993891463),(812,1396185707164459033),(814,8449626711987856973988),(815,1135037413527748780),(818,2941239),(819,1648378493358686254),(820,1648386740299874350),(830,1144045712428351662),(833,8818611126460476784800),(882,139654890217658),(897,140203706269886),(898,7896021713497137275014),(900,14499438098204019703812),(901,13208337187766832390185),(902,1121500773102297238),(903,14352044302795457003554),(904,14942159955973048942596),(905,15089733908562725355524),(906,7748447747163028619411),(907,188574767759422),(908,3547447),(909,227052842434582),(912,12986944725439729631263),(913,9335183033459317022882),(914,76170185763930494244798588),(915,140202833731774),(916,31133566412661804285370376),(919,3449113),(920,2109588490735310590562870363340808),(921,3514649),(922,3547417),(923,3416349),(924,16711688373),(925,3514655),(926,3547423),(927,981902380337037398),(929,3252519),(931,3449129),(932,3481897),(933,3547433),(934,14942340130748496445506),(935,3006791),(936,14610298719827390726178),(937,14905446625006743552034),(939,11252811141231138619396),(940,9408911464059450671280),(942,3416373),(943,1108009767845642418),(944,3137847),(947,217896187293743957622208512008),(948,129202415255684),(953,3547457),(954,3252569),(955,3318087),(956,80273342496803),(957,36573843362444225194147860),(958,12950091770787864870978),(959,14610298737421724516418),(960,80273342496875),(961,756685010740740136),(962,1860038329056813078),(963,1148557008569802909),(964,1053966022494265479),(965,3514711),(966,125908511531215),(967,1026900988382969956),(968,53199193175658590463164552),(969,954852191243387012),(972,3514721),(973,864771401797632064),(975,9408893446911222489250),(976,3449191),(977,3481959),(980,1044962115263954979),(981,1134987379439861884),(983,123709957988512),(984,1143994578694602878),(986,3449209),(987,127558718603469),(991,963850593599782998),(992,819735405523927094),(993,3416445),(994,1116972980930379896),(995,4685968444013859766304),(996,4990042272347147856988088550359193),(998,1062977069301235887),(999,1062977070778040533),(1005,657604719426961424),(1008,869294795519344656),(1010,140202162692303),(1011,4685909892269961912351),(1030,684627416702812184),(1048,11806353092076257116189),(1049,869295344739147911),(1064,1253443),(1065,711649014467035166),(1082,20251647521559262446026768),(1083,1035908187637710950),(1084,69217792390006045798506643),(1085,116558031536260),(1098,1008886589873487968),(1109,810728206269186100),(1122,828755250907390102),(1123,631425893227580086235621040293),(1135,1004416529646256264),(1136,569517405582540486678446145689),(1147,16711606425),(1148,38884340957047103400135936313234882695),(1160,125908377272456),(1162,125909182619784),(1163,9335011874132817518745),(1164,68915560935102388437680265),(1165,68915560935102387431063700),(1166,1117012568181407864),(1167,9408965508355497320607),(1168,125909181988997),(1169,7933032305682778628231),(1170,9408663734191356371094),(1171,7268841412844082880644),(1172,1396163717603188767),(1174,1108003719927292039),(1176,8560329705973257527462),(1177,6936800029964349284500),(1178,8560329705973257527465),(1223,11806208974138932191261),(1224,1008923978503233625),(1225,828761848849604741),(1226,9076653869361651949718),(1227,6936804533563372576901),(1228,1720444882482815007),(1229,6383316631413488566420),(1230,118211392823431),(1231,3579060201952221798408),(1232,127008022642835),(1233,7121289988699581522068),(1234,1071986467646464175),(1236,3383639),(1237,3383607),(1238,1144034165945630846),(1239,154485544902678),(1240,26598655675502555197259796),(1241,1720444883153903647),(1242,9335097462319832473764),(1243,210560637919254),(1244,140203706269907),(1245,2040039),(1246,1265563178243907606),(1247,8302039248048467902494),(1248,1396163717401862175),(1249,125908511531156),(1250,3383679),(1251,56826191963905616159858828),(1252,689133764974657566),(1253,959366237774938265),(1254,117112082432133),(1255,117112082702469),(1256,138003004956805),(1257,1121523860832256040),(1258,1067452076055625780),(1259,130306355986532),(1260,833250047998459944),(1262,9150310206077084893214),(1263,1544788004810981408),(1264,136904768807096),(1265,16711999672),(1266,833250051756556328),(1267,106389936675054051826204704),(1268,1544791853705510950),(1269,16711614633),(1270,9408668240540568117398),(1271,125909182128261),(1272,1139538264443338948),(1273,1139538264443338965),(1274,833250047998476328),(1275,1108007568822427798),(1276,1445708813008830496),(1277,127008023134358),(1278,833265441161150488),(1279,140204713017532),(1280,9408668240540769443990),(1281,6863004042621361627236),(1282,122060220391559),(1283,1720444882952658999),(1284,16711590057),(1285,127558449938568),(1286,2629943),(1287,2039992),(1288,84122639171612),(1289,1112492474403037332),(1290,8633945523490613698722),(1291,869298094524932256),(1292,136905774579798),(1293,756688860037414952),(1294,136904768422071),(1295,16711606441),(1296,1116976830227611700),(1297,139104060145843),(1298,968373435955617827),(1299,1143998427991883828),(1300,2150158270771006118241827568320546),(1301,16711868600),(1302,74356870835014338048499847),(1303,16711614647),(1304,846777897163399315),(1305,959370087072440467),(1306,136905707946153),(1307,869299194305118377),(1308,968383332164452484),(1309,6936804533563641110676),(1310,9408708773486836048025),(1311,631420148985217471730276384918),(1312,69824827285535),(1313,623990997887383082222459519124),(1314,38386973864497125079121951),(1315,86321931657268),(1316,1053947328648847525),(1317,571988448998597585581366231172),(1318,9334881264245931221140),(1319,7010591510958125162646),(1320,9408893424920318804130),(1321,8560158546095726952584),(1322,1044936279962443912),(1323,36573843362462369485029408),(1324,1121518367436062870),(1325,3383655),(1326,1139541563179573456),(1327,522466313918402277334697787524),(1328,101166412488840),(1329,1139541563179573424),(1330,9408668240540568174742),(1331,17114800312),(1332,1148541613997547673),(1333,1040432680804884615),(1334,1144045712428294318),(1335,1071984268623323333),(1336,8634089650774794084512),(1337,1062977070777917636),(1338,1589822351414583318),(1339,869294244422164616),(1340,7932928714643804045462),(1341,968375085894385718),(1342,8560158546095726968968),(1343,869295894495019144),(1344,1400655222401368096),(1345,720660063086346385),(1346,70126147164355531113824388),(1347,1121512867863363608),(1348,1121498015665127448),(1349,1396185707835744294),(1350,4685765761687045324832),(1351,257511175503540295367743766536),(1352,1400679964231917606),(1353,1044961022799683748),(1354,9076816018191838306482),(1355,711652310518341665),(1356,4686017978110256078873),(1357,1148557009711120606),(1358,572008833883758630),(1359,8449437548707872874653),(1360,9335106447525834768546),(1361,828762948898160788),(1362,12618144956902229598278),(1363,9335097462319832735940),(1364,194072325898302),(1365,9408893443614701092999),(1366,42207978918347550889745713414492307604),(1367,9224412492627606724791),(1368,188569935462422),(1369,8633900483645847994530),(1370,572008834085085222),(1372,70729281719431206230294685),(1373,130857454665901),(1374,11474298200596664598550),(1375,76171108339870595209101516),(1376,16712007911),(1377,1148555905367113890),(1378,4685909895569033642016),(1379,1585381974309797920),(1380,14647012050793696116740),(1381,869298094524981415),(1382,76171108339870595208839340),(1383,67102393593621030745907350),(1384,84628054184646193696653329),(1385,10330856773201741160468),(1386,846777897297813668),(1387,8633945525140149616802),(1388,8633927506343123763357),(1389,1589840494832894014),(1390,828761849185280148),(1391,1121499673590669476),(1392,1265564827511291936),(1393,29319698112917294421278728),(1394,11437260579115939127321),(1395,864776896871931929),(1396,11437553313091718209561),(1397,12986944728738331598873),(1398,3247018808627060588566),(1399,70126147096801536703266948),(1400,1585389670891192352),(1401,7895855029175781105673),(1402,11806479192865823260701),(1403,163285597749336),(1404,11437274089914821238809),(1405,4685909892270431715360),(1406,1148557009711120574),(1407,9187442420738211446838),(1408,6715326459403781218327),(1409,8560320698775009263749),(1410,136904768413877),(1411,936857587298738309),(1412,62870636653085369849487502),(1413,7674624745369370738828),(1414,138553766936629),(1415,9371909852130196578344),(1416,9224480046622218576019),(1417,63475173286816934754680979),(1418,64383048328718116948459667),(1419,9408947493956987871391),(1420,8523260544995784310824),(1421,7674606730971398152334),(1422,136904768299161),(1423,1121531562716111001),(1424,1108007568553975958),(1425,1108009767241474203),(1426,828755250907390100),(1427,11806208974137992675345),(1428,1121531562716209305),(1429,623979815286658158755778363540),(1430,118211795779732),(1431,1720444882482896927),(1432,113260906135695),(1433,579414276066945884368210755729),(1434,7822122132367738052740),(1435,62870636662092569238446216),(1436,1144019871287582878),(1437,963857191877664901),(1438,77077839598069161934553250),(1439,9076811512392852299974),(1440,1108009218089869510),(1441,118210789040275),(1442,9150553435095270719608),(1443,13208332683068297371689),(1444,5172593863207279797479064707793044),(1445,9408965501208202059959),(1446,869298644079460476),(1447,11474018942780788867080),(1448,9408965512753745215647),(1449,1148557009912316094),(1450,9076694401758298259591),(1451,74357719601440902503391407),(1452,571997213710776280842255786116),(1453,102265051635858),(1454,6789154008234084974727),(1455,6789217068524942598277),(1456,314470019275912681901095575593),(1457,869299194036609184),(1458,1013428127618302111),(1459,123709488226464),(1460,16712122537),(1461,71937838568131166416920721),(1462,76473192036147686804832416),(1463,8523251547150365376687),(1464,103366442524835),(1465,75564874335441879278280861),(1466,9408708773487305965734),(1467,68009752068147399820951688),(1468,846777897163235461),(1469,16913170553),(1470,1144037465621381278),(1471,139105000005820),(1472,5132029054578151165235470724776096),(1473,959382182505652377),(1474,1022420481855627428),(1475,1022418282630906004),(1476,968391031027835033),(1477,9408965512751396298927),(1478,130857253478576),(1479,1860056469454905366),(1480,9408911461862038323366),(1481,1013430327111630998),(1482,74355727132375417770549383),(1483,8523224525002509566087),(1484,67102393539577835217404049),(1485,7121289989799294664879),(1486,5172633476381584306014609172873350),(1487,9298023808193663434908),(1488,8449437547608159715461),(1489,9076874545743393079471),(1490,631425893227562073486848860322),(1491,9076626847213997645974),(1492,5132071146352543551689834926194838),(1493,8523251547150365401238),(1494,963870386419851397),(1495,8744801651410431770822),(1496,67102172214685994126139542),(1497,631420148985217473379543826582),(1498,1148524020133961878),(1499,8781650092015765151889),(1500,959372835784401053),(1501,64383048355751810078883987),(1502,127008693616775),(1503,6494006103054195196039),(1504,9187334333803909259399),(1505,9335106449725394895010),(1506,1135011022027219100),(1507,9076870068535266418886),(1508,959382179284066437),(1509,7121271975399778410646),(1510,9408947485158747242658),(1511,1148518522441425049),(1512,869295895300382880),(1513,1130533264211607716),(1514,631423777607526361175199858847),(1515,1720444882482872351),(1516,125355601207437),(1517,16712007895),(1518,136904768676024),(1519,11437373174605322436639),(1520,631425591623309979134427627668),(1521,828761848245551251),(1522,8449437547607555735699),(1523,1697892797807820832),(1524,123708347064456),(1525,15302557817),(1526,1148547662855143593),(1527,631425893670432554441829171358),(1528,1144014365272825887),(1529,529893651406141811864989008023),(1530,6789226077374068719749),(1531,810733703222796349),(1532,138553766936697),(1533,16913301625),(1534,15302295673),(1535,9408947490108965576873),(1536,7121271975400449630368),(1537,4361173682034490242070852326752391),(1538,7047444454062500708488),(1539,846777897163571333),(1540,1148557009710989502),(1541,7822234725107067043972),(1542,84628054144112147782762501),(1543,13208364209916567019561),(1544,77078245219249011094184093),(1546,127558449922184),(1547,968373436358566035),(1548,7121289989799294664863),(1549,1396149973036507155),(1550,2109588490735310581555671108583432),(1552,125908376780947),(1553,869298094457921700),(1554,77078356106882335416688802),(1555,1026918033095172228),(1556,950360688592978068),(1557,936862535100989575),(1558,136354073288824),(1560,1002751380351690879196421210116),(1561,981897982156210240),(1562,1108007568553951255),(1563,959366236432547868),(1564,125358687854678),(1565,9408708775685859303569),(1566,7637744768020833730696),(1567,435807185773826451725500874887),(1568,9076667383459068944534),(1569,564563528550763975474693677192),(1570,130857454657712),(1571,140201759989950),(1572,227057674731582),(1573,968387732626989206),(1574,138555109081189),(1575,70730204196258027511496836),(1576,4624854909797813294788254985568404),(1577,1044962121103302852),(1578,118211594346631),(1579,16711868585),(1580,869298644079050780),(1581,9408708775685859303581),(1582,9371954918370355814558),(1583,1400689309610598431),(1584,869298094457921684),(1585,9408979023552425943199),(1586,4685909874125201203225),(1587,999917329071923359),(1588,136354743689336),(1589,9298127387684947132540),(1590,1333122667058061320),(1591,1139516820879220884),(1592,154489504727128),(1593,1148545463832150192),(1594,1139516820879220900),(1595,9408708775686396371120),(1596,64382642513860942950875268),(1597,1071986469256954001),(1598,1071986469189845137),(1599,9076870068535266394327),(1600,999917325984645255),(1601,108312969494662),(1602,68916630846242718391238756),(1603,9335119979764321132676),(1604,74356870862035935812698271),(1605,118210788319255),(1606,999917329071923350),(1607,631425893670486614129830699170),(1608,1139536064345309212),(1609,1396146123605008409),(1610,76170591758968490734878868),(1611,140204712624301),(1612,140204712566957),(1613,15100510243),(1614,7637744768021773295756),(1615,959345893788844048),(1616,118211795656837),(1617,1108003719927685279),(1618,129660762420795607546511374),(1619,74961333834901890245099640),(1620,176475777458198),(1621,314463368375831114154378469384),(1622,140204712976574),(1623,869299194304913553),(1624,1139548160718766257),(1625,1945608371244236832),(1626,117112082899092),(1627,609136625549358428175966994566),(1629,127556637565063),(1630,15436906723),(1631,127557309087877),(1632,8560316187478465282246),(1633,16712122552),(1634,255035295425001063863829135382),(1635,1396151622303997977),(1636,959382182505652371),(1637,2109625634075198725154377962881032),(1638,140204712763580),(1639,936857587298787463),(1640,2040054),(1641,2040023),(1643,122060220588167),(1644,8523395679379461947524),(1645,136905708019893),(1646,77078319213415630957715663),(1647,7674633752569565028492),(1648,1148555360443162783),(1649,579420320474669516182225436829),(1650,7674638256168252850309),(1651,17114800360),(1652,74355948497810652570968233),(1653,7859200287893102149796),(1654,4746640984655217755168260771561623),(1655,981886983952621719),(1656,959375034069352613),(1657,123708950970527),(1658,1035945575395221638),(1660,828761847977156741),(1661,77078356124919273377595554),(1662,6198822165229935296552),(1663,1026929028479910053),(1664,8560320698775009042565),(1665,74355727132375417971966087),(1666,3579091737048976195606),(1667,631425893670486598186979205282),(1668,6789122479188067098757),(1669,7785255666367503343748),(1670,136905708314808),(1671,6789122482486937452679),(1672,631420149317281386354324029600),(1673,828750302635262087),(1674,70126147029240945290018964),(1675,564556275180358766082617671812),(1676,68915560935102388437680260),(1677,1044961022799421613),(1678,1062977070912282788),(1679,70126220762173494038659208),(1680,52896666541324006669254792),(1681,1108003720128938134),(1682,7859128219301800099880),(1683,1035923583082487959),(1684,8301827550826086908040),(1685,53198824209243672341971077),(1686,1720444884026662999),(1687,1035925232349929606),(1688,569509848836932696514374058118),(1689,129757943177392),(1690,3579078226250094084118),(1691,15101313184),(1692,170428463505443),(1693,12617969311017995788313),(1694,869298094323605664),(1696,9224480049372071608498),(1697,129757943029936),(1698,7268863942938726662278),(1699,1396185707835744278),(1700,84628054238689389493559318),(1701,84628386437726844896854036),(1702,125908376821907),(1703,206723823378520),(1704,828762947488784519),(1705,12655038445049581412407),(1706,140202632265903),(1707,119860996194508),(1708,631420148874509976893289373841),(1709,954862637073735814),(1710,8449455565305607004329),(1711,8560329682881969725576),(1712,1044949475913965721),(1713,74357461130824696754151574),(1714,1013431975841890449),(1715,9076870068535266394319),(1716,1148545463832297679),(1717,7859141737249454194841),(1718,16712122597),(1719,959374484917608601),(1720,68009715161149554038136982),(1721,64382236699012565851865222),(1722,8523251547150365376678),(1723,8818588628804915822788),(1724,125358017388693),(1725,1040449725517054102),(1726,1540353674013499414),(1727,9408911461862038323398),(1728,125908377288852),(1729,1148545463832068262),(1730,828755250437603476),(1731,26599578080260235085398036),(1732,887308094182588581),(1733,584377824689863841435209760933),(1734,71335183677961894706446504),(1735,1044962121572974728),(1736,140201625632927),(1737,1139548160517480621),(1738,9334917296341484306460),(1739,8560118008751278293128),(1740,1396163716931960857),(1741,9187325324955051303060),(1742,1040457421293019305),(1743,1108003719927685270),(1744,2089209),(1745,711647912471830561),(1746,981897982155882520),(1747,959366236768223379),(1748,1396163717401862169),(1749,1860034479021023257),(1750,12987052816779059060768),(1751,6789194545579406041221),(1752,12618144956902229598230),(1753,139104932503587),(1754,1445725305213296671),(1755,9335097462319832539309),(1756,16711606453),(1758,7121298999747529662617),(1761,57128534157826009028919432),(1763,74356059178275094828277929),(1764,16644022307),(1765,7859141737249454235781),(1769,16980385827),(1773,70124486754712069675851909)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2728370,get4 s2728370 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2728370 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b3430886ad0f51 0x34e44d587b3053f 0x44468cad07ca 0x36cc44b889f043e) (w 0x1de2000c2ef10da 0x1774650812d0246 0x153444087ff10fa 0x36cc44b829f0a8e)) (q (w 0x2a2a10fcdd3110a 0x1c8c221429f8442 0xd6c448821d000a 0xf9469c400587a2) (w 0x1c6414f8871000a 0xbbc436821f0f7a 0x28943ff421d8002 0x1942a3854d1102))) (q (q (w 0x34e4032c9ab0f66 0xbbc436800507ca 0x36cc44b8dd3110a 0xa7a002c21d111a) (w 0x2234002887100ca 0xbbc4368001043a 0x36cc44b8dd3110a 0x162ed8c7e8003)) (q (w 0x2f6a032c3891455 0x1644381421d8c6a 0x2a4c1998d80843f 0x282a14fc6151112) (w 0x17f4636846d00b6 0x1a6435c888d053e 0x219443e86d10d2e 0x1d8c3d18749070e)))) (q (q (q (w 0xe243ff81170696 0x21b45078cd31102 0xa7e31d822105de 0x35aa1adc2211b31) (w 0x2ad2296c6d50d36 0x1c8e44f871f8b2e 0xbbc436822119ce 0x221431d8cd31102)) (q (w 0x1ce4438429f853e 0x96c117429f853e 0x96e28b8bba845f 0x2d8a177c1f90881) (w 0x34445e88ad707fa 0x226c14f8dc88883 0x1acc43440018002 0x74c390429f8002))) (q (q (w 0x1ea63388c448ef3 0x1b523d6c2350539 0x326a3ecc6bd06f6 0x1adc1ae429f853e) (w 0x1d943c586d10a92 0x21b43ff835b022e 0xa7c4428377071e 0x1c8c436435b8dae)) (q (w 0x221411086bd0d6e 0x1b441ad8871053e 0xe2c6de42218c76 0xd6e3398bc2853f) (w 0x36b21aec2fd166d 0x2d5a391c59703d6 0x13b44f347ff8d8e 0x21163578896904b))))) (q (q (q (q (w 0x88600088690442 0x8861108cd31101 0x19f2432c1231341 0x137e345869309be) (w 0x21b632985050d25 0x21c610685110bb1 0x443482211089 0x886428880a8003)) (q (w 0x2f02405c4c91af1 0x144c52c484586e2 0x21a607d8d5a90a3 0x30ea43ec36d17e9) (w 0x1afc5ff48818632 0x22263648a2c910b 0x21e2446c6271abd 0xe242964879870a))) (q (q (w 0x8be313822e8a5b 0x96a448c6d917c1 0x12cc66e425b8036 0x225e0068b588967) (w 0x2d8244dc6c3191d 0xdc4116489f8c2a 0x182434b860c845b 0x183619088788c13)) (q (w 0x225a43cc615181d 0x1af4116489780e6 0x1fbc30987f0845b 0x22ec03987c48fdf) (w 0x150453d8a5e8fe3 0x31d24d0cb430d92 0x37461849a78466 0x7420e40dd8002)))) (q (q (q (w 0x94c02e827a883b 0x1954188869284a7 0x279e128834a93b7 0x35aa505c58111f5) (w 0x1a6434d8b830bce 0x179e1c480fb0da6 0x360412486ed0679 0x1f8c27189db0d12)) (q (w 0x16c03180d7093e 0x1c6c3958153029e 0x273c48184f504a2 0x1a6434d86b91866) (w 0x229c368857d0ad6 0x23fc2a48a0b15ce 0x2f6c47e81170ae6 0x18ec58288dd1012))) (q (q (w 0x1b5a505c8fb1412 0x18ec5058a258712 0x28b63618c629417 0x417c88750ead) (w 0x54608b81508eaf 0x1aa2139c96b04e5 0x14c243ac6d90d86 0x48c3d84a59821a)) (q (w 0x40c63c4a5f825a 0x8c615b823094f7 0x35aa55bc0f71a11 0x5a2582c0fb1a2e) (w 0x1a9c4e74b37841e 0x11225abc3811b96 0x12d42c54b59862a 0x16644ab4b618956)))))) (q (q (q (q (q (w 0x165c4314b638b3a 0x14c25b1cb6310ae 0xa4a5ddc1190b3e 0x14c53f4bc184b2) (w 0x1494228808502ca 0xce45b886a70642 0x5a25e8c38101f6 0xa6a5f0c43d0516)) (q (w 0x3ec1c08be1010a 0xacc1748acc97eb 0x2fd44e9897f17ff 0x88c11d863f17c2) (w 0x9c41c0842301f6 0x2f441e183d1079a 0x2f0415949d396ae 0x2d8425b806f142a))) (q (q (w 0x89c3538321192a 0xf3c4e9833b142b 0x2f441e683d10786 0x274e5ab838101f6) (w 0xf441e183cf1429 0x3ec19f833b079a 0x2ffa50acb570702 0x2d8428b8c95096e)) (q (w 0x88c5ab83d10786 0xa1c14082330476 0xa140b2805314ee 0xa1e1c080fb142a) (w 0xce46a28b890e09 0x5940fc8053050e 0xe0407d828502d2 0x11440378a7f142a)))) (q (q (q (w 0xce419086a70a4a 0x28541118b570702 0xf445fd428581f6 0x2854142823b13a6) (w 0x1f5c0f18822850b 0x7340eb87d4850f 0x191c59e41d7850e 0xd7a143c6bf0c1e)) (q (w 0x24ca1e1c40106e6 0x32a421344b7863a 0x14c640442787de 0x11c025853c9267) (w 0x1b1423e8b4093a7 0xfdc08c834c942b 0x2c1e2308b06967b 0x2d0628384fb0025))) (q (q (w 0x1c4a384c0010e11 0x456447138002 0x1c4600087109593 0x26a3a9c0010ea5) (w 0x43a8409b8002 0x1c3e000870e8ea3 0x472150c0010541 0x4514411d8002)) (q (w 0x5be000816e9453 0x170a000c0010015 0x13b4349400b8aa6 0xfcc0444b5785e2) (w 0xfcc2ce86f68113 0x23a430988ea96c3 0x15042708b7c9783 0x1630f800496fb))))) (q (q (q (q (w 0x10a25e8c62b0fb1 0x2d845f0c7d10ee6 0x2fd60ec8b6187e6 0x2ffe16582bf0d19) (w 0x2a6a3a0c7110e81 0x1ae44bd4c0f8d6e 0x6444a4c138d6e 0x307e4af801d0026)) (q (w 0x30be32985010d11 0x5ba253c713094d 0x1c4e214842d07ce 0x3692618c5471549) (w 0x85c57e855309ce 0x30941e889ff099e 0x85e64c881b1002 0x1adc61dc6ad1039))) (q (q (w 0x1b645bf8815042e 0x7343fe421787a2 0x1b2409a853e988b 0x1b6c2c34c638a36) (w 0xd6c57e4c6d8dde 0x31e6261849886b7 0x31fe0e781db1045 0x2e9a640c0df1069)) (q (w 0x4bc6464c8f86de 0x326e1c08cf8991b 0x1dfa65cc36d15a9 0x2aca3bfc5950b26) (w 0x2ace1af8a3f04ae 0x335607b836f1741 0x263a168c2d10129 0x28361f68349141a)))) (q (q (q (w 0x372a66ec6c71ac5 0x187c3e74cf786da 0x1bba684c6490c8a 0x25aa325c6450c96) (w 0x1b1c04e4d099a12 0x344630d8606813b 0x345e07d8d131ae5 0x235269cc6ab1305)) (q (w 0x31c0b44d3f8d5e 0x9445724d5b82ce 0x192432287ce95cb 0x358e31786d69abf) (w 0x54a6b9cd5f1281 0x18c46b94d79839e 0x366635d8d0c9ae7 0x1da26b9cd7312d5))) (q (q (w 0x1ab44bf476981d2 0x36ee128827c9b67 0x23526dec6ad1ae5 0x35cc1c18dbf8d6a) (w 0xd8469383629b83 0x310469383609b8b 0x36f44bf4c41863a 0x273c5824d27941e)) (q (w 0x349c6e08db2960b 0x2d343254d279ae6 0x357a6b9c2ad1306 0x45c38d4db38c72) (w 0x370608b85349b7b 0x260e4c185811079 0x37262f68d890bd5 0x2d726e5c11f02c5))))))) (q (q (q (q (q (q (w 0x3a40b24b5d80a6 0x1ab44b540e98246 0x165c6a985349b9b 0x3126624876a9b9f) (w 0x280c2f64dd18856 0x191415882ad12d6 0x191c04e42b18c92 0x5e43de409d8c92)) (q (w 0x1ab415888d482f3 0x26a469d42b18d5e 0x3e43b44a038f66 0xde4093835e8ed3) (w 0xedc1dc89829ba7 0x375618e83609307 0x357e3098d5f12d5 0x375e1588ce712fd))) (q (q (w 0x206a6ecc3870dad 0x37644bf4ddd963a 0x260c2134dd98562 0x241c17881171282) (w 0x37646df44279a4e 0x25442138ddc9307 0xa2447786d50d76 0x260c4b585ed0fb2)) (q (w 0x375c4c38dd911aa 0x192432282b112fe 0x1f6635e86d0884f 0x2a2a477c50f0d11) (w 0x1ef438c896b84a2 0x109c477831a9307 0x19141568647054e 0x7ac21542ad9a4e)))) (q (q (q (w 0x18c46e6897e884f 0xcda156c2ad0c76 0x15c31448ef8d36 0x261e22f8dcc8c53) (w 0x1a2a540ca811b51 0x2a2e15686450c8e 0x45c1f789b70df1 0x17e454e4dbf8b2e)) (q (w 0x36fc2a485971b9e 0x2a2a6dfc11707de 0x3d40b14a8b8c76 0x27e64fc842c9b9b) (w 0xfbc08b89b7140d 0x332e1f78cca9b9f 0x241a6ebc50b12bd 0xcc1224d279a4e))) (q (q (w 0x37062cb8dc09bb3 0x1bca620c36b1881 0x2c522cdc59b0cc6 0x198e28b83250262) (w 0x79c4af85110fe5 0x15346eb4b1583d6 0x1a3a6ebca8b12fe 0xab432286470a16)) (q (w 0x1eec3cc85d09bbb 0x37744af8ddf8d9a 0x18442768b151bae 0x1914323868b0d1e) (w 0x25fc40d8d27055a 0xfa437a481b9516 0xac66a782b0962b 0xd2a693c36d1329))))) (q (q (q (q (w 0x257a01ec117007a 0x7942e8495f9bba 0x192c27683dd107a 0xab432286470d1e) (w 0x1b343dd879911aa 0x257c545897f0a8e 0x20f604080be8c97 0xab4322864718f9)) (q (w 0x25fc3258d3898fb 0x35ca325c9071516 0x25fc46a864b0d56 0xf9410f464b9516) (w 0x25fc357864a843f 0x2f9c366464b9516 0x25044c38b8891ab 0x25fc32589511036))) (q (q (w 0x2a2c4bf8d3f1516 0x261e27684988c97 0x37323b4c7691035 0xc945894be7840a) (w 0x34e60f680d09627 0x342269fc0510375 0x25046af89750c32 0x192c3088a8b12fe)) (q (w 0x1fcc0f685d09a13 0x191c3468c7d09da 0x1eec3cc82ad0c8a 0x25046af89750562) (w 0x257c2a3864b0c22 0x2a2c4bf8d091172 0x7e40a342b192a2 0x1da40078b2502ca)))) (q (q (q (w 0x36cc535829d049a 0x27415682a7010a 0x2a2c4bf8d5f12ea 0xa141c5864b0c22) (w 0x257c2e382b1120e 0x206c4a08d091172 0x25046af8975034a 0x2a2c4bf864b0c22)) (q (w 0x9b204ec6470c92 0x51e0e0804f05ce 0x6960fa8925082a 0x20b442189251045) (w 0x6962d981a4854f 0x2fc27280a10911 0x105438142ad8936 0x13961e88d948563))) (q (q (w 0x31bc63a8033020d 0x21841b58bca8c8b 0x8c413e464791e6 0x31bc4b7423184f6) (w 0x17e41a6464991d2 0xaf41e98bcc8c97 0x1fec2bd881e857b 0x2f3c42c43d39026)) (q (w 0x189428584968ed3 0x206e03887aa8fe7 0x22e632686310d25 0x241e079836f1499) (w 0x29923b4c76911cd 0xf44225492586de 0x207c10b88209283 0x2ed44794217900a)))))) (q (q (q (q (q (w 0x2745d44951931a 0x25d6133860a92bf 0xfe41ff82250565 0x25fe04e836306ca) (w 0x299640f836f11e5 0x360a535c31d1249 0x83c4a04a8b8c4a 0x176c6bf49418702)) (q (w 0x21ca5d4c61b0cd6 0x1b0c57e8cfb0806 0x21cc5284bcb813a 0x17ca63ec09d0806) (w 0x17c2684c64d0c62 0xe0419f4d4f8dda 0x35ce027826c9abf 0x35fe113822506c1))) (q (q (w 0x34426cac05b04f9 0x344635f85db0cd6 0x4846d9c12b0f55 0x2e8456e82231766) (w 0x2634532831d1546 0x236440f896f11e6 0x1da44094dcd813a 0x375e30d85ea8ed3)) (q (w 0xe041078b490889 0x176c6eb4ddd813a 0x233c46889d51baf 0xff604e83fc9bc3) (w 0x23e2159c09d0565 0x27453848f9813a 0xfee04e83fa94e3 0x2b32463c09d118d)))) (q (q (q (w 0x27456c4acd813a 0x2b5e04e8ad695b3 0x292255fc09d157d 0x2745284a49813a) (w 0x2f0e04e8bc294a3 0x2f52550c09d1541 0x2745564bd5813a 0x2e9604e8ba4955b)) (q (w 0x2cca5d9c09d1765 0x27451f4b33813a 0x4e04e8012947f 0xc025c0c09d1701) (w 0x27400c4301813a 0x7604e801c8033 0x392555c09d1555 0x27444d40e5813a))) (q (q (w 0x134604e84d09137 0x2d22671c09d19c5 0x2746834b49813a 0xc3e04e830e9a0f) (w 0x1102676c09d19d9 0x2746124441813a 0x1e7e04e879e984b 0x2ae25b6c09d16d9)) (q (w 0x2746274ab9813a 0xf1604e83c4989f 0x356267dc09d19f5 0x2743c44d59813a) (w 0x2d0604e8b408f13 0x1072177c09d05dd 0x2741ad441d813a 0x27604e8ab286b7))))) (q (q (q (q (w 0x2592559c11f0f55 0x22aa3b4c8cd0ed2 0x4dc1af4de38026 0x208c5e788429bcb) (w 0xfac3a94de7905a 0xf445b88b809bd3 0x4c00e87c09bd7 0x37be00e87aa9bdb)) (q (w 0x13fc27987890026 0x13fc27989ac9be3 0x7400c887689ff 0x189c6c14df38026) (w 0x21431f8c149b07 0x7400c8de29beb 0x37de32885ec9bc7 0x18cc11b86510be5))) (q (q (w 0xcfc18a88c69bf3 0xc5451e48c787a2 0x28da51ec38b1096 0x743c14a37984a) (w 0x2dc451b47838026 0xf4469e4a3787a2 0x2f0c18a8c009a7b 0x33845ea4c01942e)) (q (w 0x37ee20b8d5499c3 0x338434d83391542 0xaca670c6d91932 0x2e9425b4dfd882e) (w 0x1a6c18f8bee974b 0x8cc07f8bd497df 0xce419f869b17de 0x6a45f940ff974a)))) (q (q (q (w 0xacc19183ab06c2 0x345204ec6c3013a 0x646f741a98c72 0xefc4144bef8026) (w 0x4dc098878e97e7 0x37be0428be89a2b 0x17ca6ffc1e70fa9 0xcea700c6330c9a)) (q (w 0x34ca701c2270446 0x18fc14d4e058c7e 0x29446744e07862e 0x294456c8a3a99d3) (w 0x9744924a3b8826 0xbfc18582b2924b 0x382e31f82971c13 0xaca65cc23b1971))) (q (q (w 0x2022706c4110816 0xc1c04e4e0f842e 0x276201844305f6 0x5542e7805b130d) (w 0x138427186fc930f 0x139c2e14e118912 0x2a82709cc0915fa 0x30bc377869305c6)) (q (w 0x7a617c6530a02 0x3856009801d0032 0x20320d4c23b0351 0x385e3fd80eb01fa) (w 0x1a42492c31d1249 0x23ca70cc50b0c7e 0x2f0c2214db39b66 0x38761928cdc9c37)))))))) (q (q (q (q (q (q (q (w 0x189c335830b0d15 0x1e0e00c87829c3f 0xaca6f6c0191bd9 0xc7466e4e2187f2) (w 0x337435289349c47 0x31d444e4cdd8c5a 0x4c43cd4e258446 0x95c208835f026e)) (q (w 0x21cc43e84b71542 0x379612e8de49c4f 0x294e11d863914a5 0xa7c225830707f5) (w 0xc1e1ff8e20853f 0x388609881371129 0x293a6e9ce0d1ba5 0xb7c1494e298822))) (q (q (w 0x16c46f14e2b9542 0x2b3c1594e2d8b4e 0x292c66e4acf9c1a 0x337627685ce9497) (w 0x38be09381fb02c5 0x38c609b81310f89 0xd8414982c114a1 0x25fc5564e338d86)) (q (w 0x2b5a4bfc31d15ba 0x370c4774e359b8e 0xcd47154dc38466 0x3409581069c57) (w 0x2a845954e37818e 0xc7471a4e398672 0x278631589e09c6b 0x381a11bc2371369)))) (q (q (q (w 0x19bc3034e078106 0x38f62b4891c9c77 0x38fe27d85071239 0x2b0e1598ac31821) (w 0x34ea608c63f1b2d 0x96414d49e993d2 0x45c0a74d9785fe 0x390e2d8891c9c83)) (q (w 0xbfc722c6750d1d 0x2472723caa10dda 0x1ac61f4e498b72 0x193431985ec987f) (w 0x26d64da82b29c97 0x26d229bc46d0a6d 0xb745508d5d170a 0x34124dac299053a))) (q (q (w 0x5940b48109038a 0x1e3c08f885a9abb 0x3cc56c833e9c9b 0x393e02b826e81e7) (w 0x26d611d8a551369 0xcfc18f82330565 0xc2461f4e518672 0x30fe0e98d048613)) (q (w 0x380c0d48be508a1 0x2f962cc8c3e8353 0x30fe41583d71185 0x2d4269fc0551a7d) (w 0x38944394b518db2 0x1e403784569ca7 0x183431989b51c96 0x1afc54d460d8476))))) (q (q (q (q (w 0x15e471e49b58cee 0x193c22d85f29c7b 0x16942d7891c9cab 0x39662ed8e4a9caf) (w 0x1c0a724c5c11c91 0x3824339829b05ca 0xe1407f83cb1542 0x396e2078e0881ff)) (q (w 0x28d272ec23b11dd 0x5ac0d14a358d6e 0x159c2bb8de29cbf 0x398e236852e9cc3) (w 0x1222559c1251565 0x399624e84a109b6 0x17ca733c6610c11 0x39a631c823d08c6))) (q (q (w 0x114a735c6970bdd 0xb741374b5596aa 0x39be14e82991cdb 0x39c609881370f55) (w 0x37d2739c6370da9 0x37be2858def14e2 0x27aa6fac5010d25 0x7440a74e758722)) (q (w 0x88c11282949cef 0x11c423784a69cf3 0x11c62368e6688df 0x129e2b385771239) (w 0x37a2316c62d1a3d 0x105c57e4d1f87ce 0x2d626f4c6bf0cf2 0x7e414f83d507f6)))) (q (q (q (w 0xc8c71d82b2853f 0x1b1c70683690d4a 0x1954183844296b3 0x27271dc373062a) (w 0x2761b98c010db2 0x11aa156c0830559 0xa341488e4b10da 0x142c5f48cbf092e)) (q (w 0x399e0888e7690db 0x14c273bc2231c95 0x11b45764ab19562 0x2bb63038605049e) (w 0x1b6437f84e71811 0x2b460f48ad09cf7 0x39822e9c1e90ba5 0x3712730c20119e6))) (q (q (w 0x230273ec3611596 0x182273fc38306ee 0x11ac24d4e818cda 0x19541fe4e838092) (w 0x3a1e16480bc9d0b 0xfea1aec08306b9 0x3a2637784430caa 0x1a42505ca0b1185)) (q (w 0x30b41878e8b8cda 0x226436d86dd123a 0x17b422d8d891b26 0x187c2ed864d0bd6) (w 0x364e16e86089b13 0x19ac6568e850d15 0x90c2f74e858f3e 0x14c3054e8d88c6)))))) (q (q (q (q (q (w 0x3a46330868a9d1f 0xc3c22d8d430839 0x10762f685eb0db6 0x219c30c861d1115) (w 0x350e30882230452 0x2dfc012869d0839 0x21452a441d8c9a 0x396611d8e5894ab)) (q (w 0x3a4e400838b14a9 0x3a56400841d1029 0x3a1274bc41d10b5 0xc1c6ba4e858c4a) (w 0xdfc18e825f134e 0x1076318841c9d33 0xc1a548ca910695 0x142c45c49a7934e))) (q (q (w 0x3a6e20e89589173 0xc3a74ec41d12e1 0x19b46194e9f804a 0x13245bf868b0db6) (w 0x37242f582c7057e 0x240c32685db0bda 0x9c430c86171202 0x11e47404dc98c22)) (q (w 0x387e32a8e1e9d03 0x3a2a553c45b154d 0x13d43444e8b89ea 0x30cc751c66f1d43) (w 0x2dfc01286db0566 0x364a752c64d10e6 0x19bc344868b0916 0x17ac22d8ea51542)))) (q (q (q (w 0x185c48185db1b6e 0x122e326861110e6 0x359a6c9c40f0565 0xb743454d678cda) (w 0x3a9e27a8de29d4b 0x3a92754c6750d11 0x36345bf4ea585d2 0x18bc32686950d2e)) (q (w 0x3aae0ee88389b1b 0x37f2238c24f08e1 0xc341594dfd881e 0x3472756c69d0dba) (w 0x79c60e4d1d8c36 0x1740a94c1d80c6 0x36563a58d9480bb 0x1caa1efc39b07bd))) (q (q (w 0x19e43ff4eaf9b56 0x34c2b0851e9d63 0x34e1918aaf0756 0xb42018c0310999) (w 0xc7467b42d189a6 0x163628004899b 0x388a269c31d19a9 0x18c472a451f86da)) (q (w 0x2abe3128e808ac3 0x28da463c37f118d 0x8a473b4a3786fe 0xc36363830c99ab) (w 0x1de267bc6251acd 0x152c0a847798a92 0x359e30b8dba82a3 0x37026ddc6e71bc1))))) (q (q (q (q (w 0xdfc71a4dc18a92 0x294e1bf8a529bc3 0x2ae2561cad91585 0xe2c14f4ab98412) (w 0x30061b98c00853f 0x3942306c3850c19 0xd044d04e2396e2 0x389e6378e269343)) (q (w 0x2e9251dc36d1475 0x113c2374ba586da 0x11be7018aac889f 0x38aa15ec4090579) (w 0x380c71c43318662 0x2f962a48be4955b 0x26a245c48b1b91 0x7c4184409b8392))) (q (q (w 0xc261b68e268393 0x21b25f2c11117c9 0x103c268486d8c7e 0x37260fd8cf2881f) (w 0x1a42713c2251541 0x392a715c4f50cea 0x18d44b84e358476 0x1af41bb86d29c73)) (q (w 0x390e2d38e429ca3 0x19c43d48e5b0e05 0x27c631889f09cab 0x257a72dc071093d) (w 0xc745bf83370482 0x38345cc8ace9cef 0x2e663a78666959f 0x3a061a386650bf9)))) (q (q (q (w 0x1b646f4840f1959 0x3ace0ee814e9bd3 0x6f275ac71b0e55 0xb741344eb782ea) (w 0x3ae63128aaf1d16 0x1fea1bac37516d9 0x4a75dc1e503d6 0xaca75ec00d1d72)) (q (w 0x154c3814ebf8cea 0x30bc345858705be 0x19cc3c3864d0c62 0x1e1e36c8b7f1542) (w 0x109c617cdab0ed5 0xd76287835c884f 0x2a8470482570535 0x388a760c4b70796))) (q (q (w 0x185c4ad4ec39542 0x185c4bd4ec59162 0x11c437c4ec7917e 0x26a42cb8aa502f2) (w 0x1a22238c7b3138a 0x2dfc2858aa10ce6 0x1e1e32686d90f0e 0xd8a764c3ef08e1)) (q (w 0x3472765c6970d4a 0x114a6c5c5db1b16 0x387c5284ecd8902 0x8a44424e1f995a) (w 0x184c4bd4e1f9c3e 0x184c4684ecf92e2 0xf9437c4ed1919e 0x1824352866106d2))))))) (q (q (q (q (q (q (w 0x14c423681090c16 0x1b1c4d489c5154a 0xa045f64ed38b2e 0xa063268d1d1a22) (w 0x249e1bc89271495 0x2132525c1370f61 0x205a5f6c86f1bd2 0x3b0a6f4c8150c26)) (q (w 0x223a446c085111a 0x2e4276ac88b0c26 0x89411488a10cd6 0x3b5e3088a549723) (w 0x6400e801308ad 0x8ec37685f29db3 0x1b444c54edb9972 0x3b7e35a896c9dbb))) (q (q (w 0x189436386d111ae 0x23c41c989e29dc3 0x53a770c4231dc2 0x3b8e08689bd937a) (w 0x22aa772c6d112d9 0x27ca773c1370262 0x26ec4a185db0c3e 0x15f43c149f39dc2)) (q (w 0x39444614ee18ad6 0x362476f4ee99182 0x26ec4f9890911ae 0x31c6638815493e7) (w 0x23226c4c6af1185 0x1abc5fe8dbb08be 0x3bae2fa8dbb8d5a 0x3bb62cc81111379)))) (q (q (q (w 0x3bac4f94eef8a8e 0x209c2c0887a93e7 0x3bc600d8011002e 0x1e3a779c6af1191) (w 0x8941b24ef58d6a 0x1abc4024ef7844e 0x3bee35a893a9df3 0x5d40da8b410171)) (q (w 0x3bf605381c082eb 0x15dc6ab4eff8b62 0x187c5494f018ace 0x1abc4664f038bb6) (w 0x15ac2be891c9e0b 0x4445ac885e9e0f 0x361c44c825f0212 0x18846ce823708da))) (q (q (w 0x24244b681eb0bb6 0x15244f986b517a2 0x188616f82b2846f 0x27cc11b8a1f12c1) (w 0x8dc50f88d6846f 0x29d42e7423793e6 0x15f46f64a758b2e 0x18ac5604b598ad6)) (q (w 0x8dc6c3c8f11583 0x15cc4a1423793e6 0x222784cbd11b3b 0x3c246c34db59b6a) (w 0xa4a11bc9f3046e 0x36bc292802d1906 0x4c471886a7062a 0x20cc20083c306c2))))) (q (q (q (q (w 0xb612f86c706e6 0x13b418a8e3b0d25 0x149c04e898b14ea 0x29f21e1cbd11132) (w 0xf0c1eb82150106 0x226412f83731802 0x2f444a1802d12c2 0x217c08881d30c4e)) (q (w 0x250c4b08549005a 0x2f444a1857317a2 0xf0e1c689e0805b 0x27cc11b802d11e2) (w 0x15ac2be8e14805b 0x20e43918842846f 0x8f458144018b02 0x3bac0164a758bb6))) (q (q (w 0x29f62bd8834805b 0x114c49a4b038ae6 0x7d40ba493588ae 0xeec3a94175811a) (w 0xb477c41f58762 0x2f4450f881c97a3 0xb64f9802d100e 0x242227dc4fb1aad)) (q (w 0x176c57649f39582 0x1ad437a8ee50cc2 0x25843e886b90c56 0x351c6a583ef0e32) (w 0x45c3c24aed822e 0x361e7598b0297a3 0x251c42a86b916a1 0x24a41f285731286)))) (q (q (q (w 0x361c39589ab1b52 0x24e25a8c11713e6 0x3acc6a588390b02 0x35f45a94d87822e) (w 0xcac15b842c96a7 0x2c0c57642b7876a 0xb408b8eb31dd6 0x2bb45a88d8695db)) (q (w 0x34ea576c02d1dd6 0x1d443a182550086 0x25f44b081eb056e 0x1cb43ae82710bea) (w 0xf9c39987711352 0x2d441a58da907d6 0x2bb439589ab1a8e 0x10e0168eeb022e))) (q (q (w 0x2d4c08b8d471db9 0xf9402186b90c56 0x1cac4d589a91b52 0xb4775811715da) (w 0x9562cb8bd08087 0x10e775804313e5 0xade38c87d10ded 0x20fa3a1c3c31b39)) (q (w 0x53c0ef89f38b02 0x1d0c4b08943022e 0x2bb412a872a95db 0x53a3a1c74312c2) (w 0x39ec0ef83e51d5e 0x20fc2b98f0712c2 0x1d0c4c586bf0b02 0x45c02183c31286)))))) (q (q (q (q (q (w 0x2582021c02d1dd6 0x10c2a483c39b3a 0x235a021c9bb1dd6 0x10e77580431582) (w 0x351c1f28cad1315 0x352c39589ab1b52 0x24246ce89610a92 0xd041c989e3022e)) (q (w 0x1d0e0218eeb005a 0x1afc560ce7b1e0d 0x36a41f28db11316 0x45c39589ab1352) (w 0x217a576c5491286 0x74c3fa883f078a 0x2bb40a78ad103be 0xe546ce89610a92))) (q (q (w 0x45c1a088991176 0x1d0c01680431dd6 0x1abc40e402d9376 0x26ec0168043900a) (w 0x6400e8450805b 0xe5623484650972 0x20b21e2c25f1da5 0x1abc4f947438b02)) (q (w 0x2352016c02d01be 0x1abc4a14aed83d6 0x3bac46b402d805a 0x45402e4b51805a) (w 0x4563ca8cdc80bb 0x2d4e08b85491b61 0x14c25a8c9bb16a1 0x54a5e8c5971aa6)))) (q (q (q (w 0x45c5804cdd8e56 0xb64dd802c9603 0x378a6a9c5c1181d 0x10a6bec56b0afa) (w 0x3872021c9bb16a2 0x37426c3c3790242 0x36be2cf83f30396 0x2f0a70ec0a10171)) (q (w 0x38ee224844b05ca 0x2c1634c869b1609 0x117c3188a731b01 0x92419e4a738c9a) (w 0xe3c1c488c29d5f 0x179e2f386d69d67 0x53a769c2510e35 0x3b9608b82511d6a))) (q (q (w 0x3bae2048d911dc1 0x1b645bf856b04e5 0x1ab44454f098afa 0x3c3627a868e9e17) (w 0x298e3088a631781 0x15ac37687590b85 0x18945c84f0f8e06 0xe2c0428a7e9723)) (q (w 0x77c06f89bc9e23 0x186c6c54f13822e 0x4647694f158c9a 0x3b960ef8ee49da7) (w 0x2e447424f1781be 0x2af44944b918de2 0x28dc7574abd8232 0x23a2742c9ff0caa))))) (q (q (q (q (w 0x19cc7874eaf8d5a 0x21ac18782b307fa 0x3c3e1e883d5078e 0x3c3c36c8b7f17f9) (w 0x3a1278cc5270b8e 0x1cac4e7814f01ae 0x216c45981d31da6 0xe047078b010d5a)) (q (w 0x1a6c78c8a370296 0x1b9c1fe8e130d32 0x19542b586d916fe 0x149c2e38f0f13fe) (w 0x3c3c5bf8f0b0682 0x3a1636c85270b8e 0x3a1478cc6ad12cd 0x3c3c36c8b7f1722))) (q (q (w 0x216a742c5270b8e 0x1b0c7574f1b8d5a 0xff278ec6d916fe 0x3c74709840310de) (w 0x27fc2b586551d0a 0x384e2e385271e1e 0x3a1618a837f0885 0xf4445086ad1d39)) (q (w 0x18c43444e9d91b6 0x19343398c471e1f 0x3c762be856b1866 0x3c7416f86310d15) (w 0x19cc35689010c9a 0x3c7643988c31542 0x3c745bf86ad1201 0x16e46fd4f1d8db2)))) (q (q (q (w 0xf1c4358de30566 0x10246c883d107aa 0x3c7c3568f089e3f 0x3c26204857d1b22) (w 0xcda78fc11715a1 0x17c2790c37f0466 0x3c8e1208ceb99d6 0x3a241fd86a11e41)) (q (w 0xf4418a837f1d0a 0x7e41c08b809d13 0xb1474f82489e43 0x3c9e4d589289e4b) (w 0x3ca615182a50841 0xc7460c8c071e49 0xf44744836b18ea 0xf541fe835a9e4b))) (q (q (w 0xd6c64b83fc86b7 0xb0434743d58d6e 0x1062795c4dd0caa 0x354a20cc2a3054a) (w 0x1a745bf4d538ce2 0x3cbe6c686d09e5b 0x179a798c56b1b49 0x18bc67345e78712)) (q (w 0x3cd633288789e67 0x15f460f86751e19 0xf1c5e1830f0ad6 0x221c74d864d110e) (w 0xc3c7224e9b8bbe 0x2a6a1e3c3c71786 0x19c43618cfb1e56 0x3cae2d280e29e1b))))))))) (q (q (q (q (q (q (q (q (w 0x258479bc6ad12b1 0x268e07d89a29e73 0x1fb26fdc5c11bf5 0xbc417b868f09fa) (w 0x3cf635688b29e77 0x26f62cf81c71379 0x3cfe4d58ae512ed 0x36427a0c6ad12e1)) (q (w 0x15f460f4f438812 0x1f345e14f458ad6 0xdfc19b4f47862a 0x3d26111822707a2) (w 0x39761e8837f1cb9 0x2f0a4f4c25113d1 0x19f43474f4b84ae 0x3d3e25c84549e9b))) (q (q (w 0xdd263bc37318ed 0x16bc4da4375841e 0x26a42368d3a936b 0x54c127872b0c12) (w 0xf1a3b3c1170ece 0x83c6f74d3b89f2 0x3c267848e129bdf 0x364e6c88dfb1b25)) (q (w 0xa8c7a8c305004d 0x1de40e687fa9ea7 0x77c4164f558b96 0x1c4e0fa8712905b) (w 0xfac7abc2f30855 0x1abc70947138e26 0x384e45388bf1dd6 0x3bae1948f091e39)))) (q (q (q (w 0x3c7640081df104d 0x20142c081df1055 0x3d6e3578f089eb3 0x14c27aec90112e2) (w 0x1c5e1fb81190e2e 0x3d7e3dd87990b95 0x9dc66e4f618b2e 0x3d843668ab104aa)) (q (w 0x216c7908815022e 0x165c459888b0e2e 0x216c777881484ef 0x1924792891701ae) (w 0x222c373827711d2 0x37ac1c0881484ef 0x20ec13b81c503be 0x3d7435788cf0b02))) (q (q (w 0x9de79b86ad1202 0x1b646c88dfb081d 0x228c4248ee1081f 0x1c82324c867117e) (w 0x2e6423a472183b2 0x30c42fc82d909b2 0xfbc08d86f9068e 0x324208dc5971b62)) (q (w 0x1e5439042d983ca 0x216c47484d99e4e 0x9cc338840f19f6 0x1abc4678c990ad6) (w 0x9dc356888b0afa 0x26a44e2811a9563 0x1d3c23a411b9356 0x341416d86670082))))) (q (q (q (q (w 0x185c3e386f715f6 0x13544e287b50d9a 0x172c13987950f2e 0x25c42cb856b0afa) (w 0x1ab445982d91562 0xfc47ab404184ee 0x1060208f3684ef 0x10602085471e6d)) (q (w 0x3a4216cc5471c25 0x18441e887c71d3e 0x1ed435786cd1146 0x219c32685cb0f2e) (w 0x29c27e883c85b7 0x200c3ee88490632 0x7140ef81e3039a 0xb642cb8ee105b6))) (q (q (w 0x10445385811052 0x3c2446d42d98a8e 0xb6e2a386af1186 0x243223ac5471dd5) (w 0xb6c19484751d3a 0x199e2768f0e88eb 0x9e05e82cd004d 0xf4443583c71bc5)) (q (w 0x88c675886a8e9f 0x1bcc330868f1d3e 0x1d3c5bf869d0d42 0x1d3e2be856b0c9a) (w 0x1a743508f230565 0x3d4c5508b7f004a 0x7343f1884f014e 0x230c4178c3303c6)))) (q (q (q (w 0x13b4357874f10e6 0x15f42e585c9038a 0x27143cc85810ad6 0x193436687b30f76) (w 0x11d623a85970a8e 0x19341e88d8b11a1 0x122c6a186af083a 0xb6423a86110c2e)) (q (w 0xf9455442d98082 0x209434744758b96 0x295c3dd82f10f32 0x1e52245c5470d9a) (w 0x3c3439088a51e4e 0x219c45f86491dc2 0xbc41f287588c93 0x234430b8a5711aa))) (q (q (w 0x236c6f18f150ce2 0x122a390c3ad0c9a 0x19cc30888d5043e 0x12e422b8aa10bd6) (w 0x26b400c8013003a 0xeb42a3864d072a 0x19c44508aa0843f 0x2b1c347448b8cea)) (q (w 0x295c3dd82f10f32 0x1824763474f8d9a 0xb7c16e84db188e 0x350c34586891542) (w 0x87c245874f0c22 0x15f42b5864d0e42 0x151c3578649075a 0x8dc2078822843f)))))) (q (q (q (q (q (w 0x794421882b1de2 0x1742245c58103b2 0x1b343dd87990cce 0x3a8c76346498a8e) (w 0xacc33a86490c22 0x26b446d8ceb0482 0x27fc34e86a11142 0x122c10f8b7f004a)) (q (w 0x1abc2be856b0c9a 0x184474886f2843f 0xbc44e287b50d9a 0x36b44fc87950f2e) (w 0x9a324c5970a8e 0x2a8405584fd060a 0x3bc411b8823193e 0x7640f281ed1056))) (q (q (w 0x1b9c1d68649038a 0x1f3a013c57d0b02 0x1e5c3da86cd0c22 0x19262cb85471b5a) (w 0x29c1208f530565 0x208c64f8ceb09fa 0x7b44158ef1046e 0x19240e281d903ca)) (q (w 0x2dfc012869d0d42 0x15f4357821f004e 0x193437382d90b02 0x3a6c02040278082) (w 0x5f442c421f804e 0x3c3447383ad081e 0x3d1441c8f05110e 0x10432689ff0b02)))) (q (q (q (w 0x5f6013821f11fe 0x29ca16cc3050565 0x19262a5881301f6 0x3d4a333c6111d41) (w 0x7140f087ed09fa 0x1b343de8773085a 0x36bc42c80ab0cce 0x2a8433a8f3b0c92)) (q (w 0x15f47a288391e0a 0x10432683ad0b02 0x87c47f88b1110e 0x1a2e013817d12ca) (w 0x199e762866d0ccd 0xfbc4738e2106d1 0x13f47a846f387ca 0x10ac0e281e10fda))) (q (q (w 0x216412780ab0de6 0x271479d8b2f04f2 0x1ecc33a87730e96 0x90436682b30f7a) (w 0x33ac324822b0486 0x20e433386af119a 0x1a842c0857d1e8a 0x2dfc01286950d3a)) (q (w 0x23fc0be89650d16 0x9c44388b1043e 0x3902013c0410c9a 0x78c3e9404183be) (w 0x139461f40ab8ff6 0x7422b8d4e82fb 0x15ac00c8013072a 0x29c0df421f8afa))))) (q (q (q (q (w 0x13f604084a089cb 0x21aa324cd6f1345 0xe0468b466796e2 0x1bce0308c0c8d17) (w 0x1c861dd82f50859 0x9a2c9c5931b59 0xa145fe474f8b8e 0x127a3acc74f0b8e)) (q (w 0x26a4042863f1cc6 0x173c276874f0f66 0x151c36687bb0f32 0x151c77588c28f2f) (w 0x122c48647b58916 0x1d643cb86af0f6a 0x11642b58c328917 0x143c58d84a1014e))) (q (q (w 0x160441781e30fc6 0x46c42780850c7e 0x122c38b8797038a 0x151c36687b30e9e) (w 0x160441141e38eb2 0x1e5e2c088428917 0x1b323dac0fb1d81 0x1f3e2a387c79ebe)) (q (w 0x35446ad80f90f35 0x27d446e8085164a 0x49c462482584e2 0x794245874306f2) (w 0x1f3c0e2882503b2 0x78e3ac874f03c6 0x1d66319845f1ac1 0x38522e4c5c909da)))) (q (q (q (w 0x1d64281856b09ee 0x17243a745038faa 0x151c36687bb0f32 0x21ac14f41e383c6) (w 0x24022e4c2851096 0x28f446d4825850a 0x2d5c52b483d850a 0x1b645bf83ad0ba2)) (q (w 0x163c36648d58c9a 0x30ca2c7c63311aa 0x3ec67048d58afa 0x27644618873109e) (w 0x9c42e386af107a 0x16642cb85910e9e 0x3ec07f483d83c6 0x211c42580850c7e))) (q (q (w 0x3fc72a8de293b3 0x29824fac63f010a 0x148c4fa886b070a 0x15ac2e884ed0942) (w 0x15f44ec80850c7e 0x160441549d98846 0x28f6592838513eb 0x16642c889d90e9d)) (q (w 0x1b343dd879903c6 0x27663578547107a 0x7140f28a111479 0x1d3c41e86af13b2) (w 0x276607c87b0907b 0x4943d882391821 0xe147618165023e 0x21435788db144e))))))) (q (q (q (q (q (q (w 0x149c41e8b631142 0x78e0f185970e9e 0x21bc72a856b1bd9 0x20f62be863f145a) (w 0x28f63fe81df0915 0x234a530c1171a91 0x1742482c905118e 0x19c2e5877f09e2)) (q (w 0x36456487090e3a 0x231c4fa40678046 0x1c762c0882e8e13 0xf448280670e12) (w 0x9c40a7815301ae 0x1c2608b83410006 0x160422383130fa9 0x5f451e871d0812))) (q (q (w 0x7140ef81d303d2 0x1c6439a87990e12 0x383c36687bd0f76 0x1d3c2a386e70d5e) (w 0x3cc20bec6f103c6 0x2014400857d081e 0x1b343d98f270ffa 0x1abc2a381e302fa)) (q (w 0x1c2635689688627 0x1d3c13880670b1e 0x1cd40a987bb0f32 0x163e2a386cd0f7a) (w 0x122c6c88581046d 0x163c0008c1b07ca 0xf40118f270006 0x352c0a987b30e32)))) (q (q (q (w 0x151c36687bd0e6a 0xd043578313022e 0x16043fd400182fa 0x5f400081eb03ca) (w 0x3a24402400183c6 0x151c38b87fd0d5e 0x165c40088090e9e 0x5f60f180011042)) (q (w 0x36a418a83e5088d 0x19c42183d703e6 0x165c5b18985121a 0x53c0a9803d0a62) (w 0x1c6439a89a90f32 0x1b343de87b30f76 0x151c293817d022e 0xd04001874f04e2))) (q (q (w 0x2f0c07241f38002 0x18fc2c080ab06ba 0x14c2055c801038a 0x1ecc4d481170a8e) (w 0x8de2a3817d0d9a 0x77c11b85970f2d 0x5f600081f302fa 0x17e440b86271d91)) (q (w 0xfbc0bc86f90a5e 0x43a788210b2e 0x1b343d989c51352 0x5e62a381e302fa) (w 0x261401e80670801 0x45c6a58b5302a6 0x26a43cc817903d6 0x1ecc3dd87190e6a))))) (q (q (q (q (w 0x40be86cd0f7a 0x151c2e383410006 0x126a000c74f04e2 0x205201ec63908be) (w 0x33a455040678d5a 0x1b0c18e836d07b6 0x8ec22f8e0082f3 0x2014356881502fb)) (q (w 0x7ce0f1874f0d5e 0x212a11bc6af11a1 0x1abc46088db145a 0x16642cb85910002) (w 0x28dc46e43138f9e 0x148465e887486bb 0x394c0bc83391972 0x1b9c1ae836d063a))) (q (q (w 0xf444d38e8486bb 0x1b343c287b28803 0x293c713835e8917 0xdb41d68aed07ca) (w 0x20cc07787b08a5f 0x23d448684cd0612 0x20f2184c35d16c6 0x1664426874f0b22)) (q (w 0x18e4549435d8002 0xd761ae87ce8b1f 0x5e457683e51afd 0x1be61b686c3075a) (w 0x35c1198ad3147d 0x1be425b8ad516e2 0xd7437cc36d063a 0xc2436687bd0e6a)))) (q (q (q (w 0xc4c2fa87cf0b2e 0x7cc293874f0002 0x4c4525435d8a8e 0x12bc7068de48eff) (w 0x2b544d680ef0466 0x14bc2b5857d096e 0x23d41b684cd0efe 0xc241ae8b631142)) (q (w 0x151c29387cf0b2e 0xc4c0f980010e9e 0x2fb447a435d8bea 0x23ac3e785970b32) (w 0x12de1ae83130002 0x2c641198c7d1ae9 0x5e404e8ad51206 0x394c18e836d04e2))) (q (q (w 0x1cd437c409d8dce 0x24320bcc6cd0f7a 0xc24729809d1d32 0x1dfc28f409d8dce) (w 0x2740bc8b6312f6 0x12dc26687cf0b2e 0x78c3a785470a4e 0xd7418981f30002)) (q (w 0x77c0008742813b 0x2db2000c1f3013a 0x285a0bcc1c51e3a 0x7141b9817907ae) (w 0x7ac0f1874f0e3a 0x40f9809d03be 0x1bc42a38f5a8003 0x5e635788da813b)))))) (q (q (q (q (q (w 0x393a0f1c5470e2d 0x21453f849d05d2 0x18445e08a6308be 0x7ce1c583150bea) (w 0x2f0c0428ea514fd 0x78c42d8e970c9a 0x1d3c1c5829f03e6 0x78e00086130c22)) (q (w 0x128c7a385011e61 0x78c6f48e950c9a 0x184474986130bea 0x2740bc874f0002) (w 0x1e6c2b5801883c7 0x353407c84f50a02 0x20244808a730eb2 0x4309874f03c6))) (q (q (w 0x78c2cb82da83c7 0xb6e021881683c7 0x23ac42e871712f5 0x2eec35785c88613) (w 0xc4e3a785470b8e 0x5e41898e8b16b1 0xc242e587951352 0xc5473c829f16c6)) (q (w 0x430885470a4e 0x2743a782db0716 0x3b3424e409d83c6 0x29d40428d4d08be) (w 0x27604e8d8883c7 0x3d1c280856b1bc5 0x3b444ea841d0946 0x184c30886e710d6)))) (q (q (q (w 0x5245a8874f0d5e 0x2d4411b809d0002 0x2766c4809d0292 0x3b442b58ea70eb1) (w 0x42fa874f0d5e 0x2ff214fcef90afa 0xa063a782370502 0x78e781822303c5)) (q (w 0x1d62140c29f0501 0x236c2cb811b022a 0x151c35788c11da2 0x42fa809d0e9e) (w 0x4566dd82811df2 0x378c1ef86971cf5 0x16042b58df90bd6 0x3b444ea8b7f08be))) (q (q (w 0x1b9c36c857d0d5e 0x27421186110e9e 0x184c08a814916a2 0x36fc46d411b8002) (w 0x27408d86af1182 0x5245a88237022a 0x1bc4775409d822a 0x209440a41158a8e)) (q (w 0x20241e88b848237 0x46c306823b1c6a 0x170a08dc27113fa 0x15ac17f8e2b0362) (w 0x3b0c0b4816501fe 0x222c07d8385010a 0x108c3088527102a 0x1d3c00086130236))))) (q (q (q (q (w 0x1c5c72640ff8b8e 0x365c4b882390b2e 0x3b0c07f81651822 0x23a407d8385010a) (w 0x151c0be88151116 0x430986110e9e 0x165c38b8e9681ff 0x222c4b883d11d12)) (q (w 0x1d3c2a3817d1202 0x107208dc0010c22 0x23745e0823787a2 0x17d408a811b10de) (w 0x109a140c0010c26 0x1ea442d82f107da 0x222c2b58273081e 0x9ce2be80010c22))) (q (q (w 0x391c33884dd1535 0x33545bf821f0d2e 0x87e36c823b1c6a 0x1d3c10f827311d1) (w 0xa0407f80010c26 0x151c5e8897084e7 0x1d3c0be81170c26 0x9cc07f82810002)) (q (w 0x5f45e04273813a 0x43a785f504e6 0xa14481417d813a 0x29544464273902e) (w 0x2eec403429f81f6 0x1ff42e587951352 0x20247078e890b2e 0x27f4139829f1002)))) (q (q (q (w 0x9c42a385c70dce 0xca400086110e9e 0x2172139c17d013a 0x25ec74485970e2e) (w 0x46a184c903111e 0x2c04682411b8d5a 0x237447a8e890b2e 0x454139811b10de)) (q (w 0x46e04e874f0a8e 0x36b2139cf270f65 0xe1414f43138f2a 0x205c3068f18853f) (w 0x1d3c14f806686bb 0xd7472c80010c22 0xd760be809d0e9e 0x87e3a7821f1e31))) (q (q (w 0x151c10f8bd112f5 0x36ac189421f822e 0x32b407183e50b22 0x45c5e840e38db2) (w 0x1ab472c89708627 0x151c10f80e30626 0x396447440e38e9e 0xd7407188eb0d5a)) (q (w 0x2743a7817d0236 0xe2c71d8f10813b 0x184c48040e3862a 0x1abc768411b9206) (w 0x13d4619417d8002 0x1d64071857d0ad6 0x143c0eb40e399aa 0x202405584a30b02)))))))) (q (q (q (q (q (q (q (w 0x1934000861101c6 0x38e3a781c502fa 0x128c2c0850f0fa9 0xc5c28782ac843f) (w 0x117c10f884f0fc6 0x38c0ef81d303d2 0x1d3c293817d0c9a 0x38e0e280010c22)) (q (w 0x38c08a82810611 0x38e04e874f0a8e 0x7cc40385811059 0x1d3c07188dd11d6) (w 0x1fea071c09d0002 0xa7c40480ab188a 0x2ff2055c6110b02 0x10c308811583c6))) (q (q (w 0x1d3c000809d0156 0x222c74440ab81c6 0x3964356885b1202 0x2ac0a48b5103a6) (w 0x2ae04e874f01c6 0x2c6c24f805119e9 0x37a43f780850a1e 0x160428140518c22)) (q (w 0x1440f28ef90e9e 0x2740e281eb03da 0x2ac293874f0002 0x3fc306881681c7) (w 0x1d3c293805101c6 0x7b40f581c50002 0x1d3a028c09d0156 0x10c0008611022a)))) (q (q (q (w 0x184414f40e380a2 0x1440718e5900ce 0x43a780ab03d6 0x15f400c4051813a) (w 0x15ac24e84db0912 0x27622f80850eb2 0x3b5408d840117f9 0x2ae02880010e9e)) (q (w 0xc1c1b08f4b0839 0x1a946c48cd506e6 0x37e476d85eb0d2e 0x1d3c055864d08be) (w 0x2ae02880010c22 0x2abc788856b11a9 0x1e542e540e384be 0x77c2cb83c501ff))) (q (q (w 0x10044178809121a 0x38c02185811ca6 0x430885470dce 0x1d3c02880ab1c3e) (w 0x17ac49380428157 0x176c53a8e5919aa 0x1ed45fe40e38c9a 0x18443a78379010a)) (q (w 0x4560008ed500a2 0xc7443a85211749 0x293c0db8bb08237 0x3bc09880d51d86) (w 0x383206ac31d06da 0x1e3c6f280731b86 0xdb4703821b01aa 0x35634c8581099a))))) (q (q (q (q (w 0x95c12e8c851d85 0xd920bec4cd06da 0x216c0be80d51a2a 0x1ab418e84cd06da) (w 0x2ff408d8ecf1532 0x32f476a81151bd2 0x144000874f0b8e 0x115a06ac0ab0846)) (q (w 0x15ac786801d0032 0x45632689ff0afa 0x1a5c765828306d1 0x212c7068ee70d4a) (w 0x5e435788051532 0x37e468485eb022a 0x149c22f809d1cd2 0x2ac02880010c22))) (q (q (w 0x1d3c06a8cd50c9a 0x382412b8294813b 0x8ec65c83cb1542 0x35466a809d06da) (w 0x14400086110e9e 0x16046e98218813b 0x18b407c8235164a 0x225c0428e07126a)) (q (w 0x10c1bc8d871dae 0x108c00086110b8e 0x14404e825f0156 0x3ab465840d58e9e) (w 0x182414d8ec10662 0x4dc02a80471672 0x147c70f86c7126a 0x97c1b6831d1aea)))) (q (q (q (w 0x8bc24785248237 0x145c0778ec11d86 0x13341b686c70236 0x430880d51e16) (w 0x14404e80ab0846 0x1d3c04e80e30e9e 0x602880010c22 0x3cda013c573004d)) (q (w 0x351a028c5730002 0x3740fa409d822e 0x128402584968157 0x38e513882081ab) (w 0x1c5a08dc13706d1 0x152c72041798b3e 0x6de081880c82fb 0x78e27a85010025))) (q (q (w 0x117c700823b1e09 0x280c36640018002 0x15cc00041f38a96 0x1e3a000c02700a2) (w 0x99c08d40278d5a 0x46e7a4887280a3 0x97c1b686c71ba9 0x7940f687d4843f)) (q (w 0x22fc1f788a4845f 0xbf43c88292846b 0x44046823901e6 0xa061c2807f0406) (w 0x14ea141c12f13f5 0x15cc49f429f8b56 0x2e84081893e855b 0xc7409a813d0f02)))))) (q (q (q (q (q (w 0xdc46cc802085fb 0xcc635788d28613 0xd763c0846119d9 0x2e821bcc6ab1301) (w 0xf6c5c2438b8206 0xc745d982410d52 0x234c4b486d90a26 0x1abc3568981127e)) (q (w 0x261436488930d56 0x1abc17e88d2878b 0x253c47683c50e12 0xbf4515897c85fb) (w 0x743c042fd929e 0x25a21e2c0190026 0x18d41b888d30d6a 0xde44be43df97b6))) (q (q (w 0x23b44a782fd07be 0x16ec2da801286f3 0x21d42be889b022a 0x234c4b48513063a) (w 0x224c35786ad127e 0x23b417e83df12fa 0x4564a7898506f2 0x25f217ec33112f9)) (q (w 0x144c29d43798d56 0xbf2207c93f07bf 0xd424e42fd86de 0x22dc6c280851342) (w 0x17ec23686110c2e 0x123e09786430c02 0xbf4251c37d1455 0x1abc4be42fd91da)))) (q (q (q (w 0x177449f44b78946 0x1f2c3d0848f12e6 0xd941f2824f0dea 0x1b24321831d132a) (w 0x123e251897d025e 0xbf424784b711a5 0x11dc20742fd91da 0x103e476894f0d92)) (q (w 0xd72247c66d178d 0x144c59083df0bc2 0x1b24631893f1126 0x23b44a7898106f2) (w 0x24fa156c2ad081e 0x16a42d183c50ae2 0x1e02156c94f055a 0x22da1aec135027a))) (q (q (w 0xc264a78a1f0612 0x15ac1ae8c4f0a81 0x1b244498ca10afa 0x1aac4c0893f0a26) (w 0x20644a7830912fa 0xab4198830992ba 0x23b44a7811505fa 0x1ad46b689688663)) (q (w 0x234c198897d0d92 0x45417e82ad0612 0x25ba08ac8ed129e 0xab64b18945122a) (w 0x181c302805704d1 0x1a5434d8b7285fb 0x23ec00088fc8613 0x79c0e887d68663))))) (q (q (q (q (w 0x213c0e787e286bb 0x4779437986ba 0x103e08889bc878b 0x220c251c00110f5) (w 0x12de00d8011002e 0x140e600836b1701 0x2324774800111ad 0x14be72889428a3f)) (q (w 0x140c28f85731df5 0x34ea2e1c3410846 0x3c042e4cb7f0c9a 0x22e22e1c5730b86) (w 0x170e2e186dd061e 0x170c2818efb0a3d 0x147e2b984230682 0x21fc0008e511131))) (q (q (w 0x15cc5f5852e8b87 0x15cc1e2852e8bc3 0xf440638e76878b 0xf14637864506d6) (w 0x147c10485730bc2 0x3a7c22143c58b86 0x31d41e88241060e 0x147e3738e2506d6)) (q (w 0x175449b8c630c89 0x147c281857b0ae6 0x140e1e286e71c4a 0x14ea28fc6b51295) (w 0x1ad4464452f88ee 0x15cc43f45c39276 0x140c2b985c28bc3 0x14ec34f85c88a07)))) (q (q (q (w 0x1b2478085a908ee 0x140c1e285e1126e 0x389420043c58ae6 0x138c34744018dce) (w 0x14be2d4852e8a07 0x335c6318cbf08a9 0x1b2427984770a5e 0x18c6bc45c38b52)) (q (w 0x114462787f28b93 0x6400e80131be6 0xf1443f83748bc3 0x18644a543758ae6) (w 0x355a1e2c8af12a6 0x16a46b246018ae6 0xa7e360829e8c1b 0x18b62b385770c01))) (q (q (w 0x1802321c20f16ce 0x11aa300c4af0ace 0x274c24c849f0c62 0x1e2400c85a90ae6) (w 0x18062b38c4f0c02 0x2d9c2a18201027d 0xdd430080170972 0x18062bb85670c86)) (q (w 0x4fa322c01d0026 0x37c5a746dd801a 0x238c42a8b030cb2 0x171237cc5731192) (w 0x156e29e85410ab6 0x1c2609e813508a1 0x8e0a98023029d 0x250a38bc3ef0191))))))) (q (q (q (q (q (q (w 0x15542c5471d8a9a 0x2043ef45558a4a 0x2ea402b8d108e87 0xb4e16983468e9f) (w 0x1d6634d86a70a75 0x1dfe22984550a75 0x1e3a3c0c6ab0f55 0x1e26356887b08be)) (q (w 0xeb41df8a110671 0x312421447978652 0x1f3e1dc8bf48f6b 0x11243f1c323061d) (w 0x79c59347ef9b8a 0x209600089389033 0x20b61bf8ad71c45 0x11f411282290c15))) (q (q (w 0x2322305c8830d8a 0x3572419c8cb0002 0x18bc54245218a42 0x217618a8e78907b) (w 0xcea43ac6b51155 0x5c113838910d2 0x5c43a82278446 0x227243ac01b0022)) (q (w 0x21d444c488d8d66 0x17b4326888c90eb 0x88c43a888b0c5e 0x226411388ab0452) (w 0x89e00d8011002e 0x193468e48759002 0x16863be85a0911b 0x182a3bec3ef0de9)))) (q (q (q (w 0x1aac44e84a30c4a 0x223c00b80110036 0x223e355889c8c17 0x4400d80170946) (w 0x1e245c144a390ea 0x21ec28986af10d6 0x5c008801b0f7e 0x224e36c8b7e8f13)) (q (w 0x8a4111864d0be1 0x21d42518788912f 0x18c454944a39002 0x21d611482230f13) (w 0x199a44dc7190695 0xe04333c86b07a2 0xe344f5486b90d6 0x231e1008b649157))) (q (q (w 0x234e2b885650971 0x112a46ac3b90191 0x2c7a222c4451492 0x18ae35c80430c56) (w 0x5da475c5a902ed 0x101c1f048ed8b46 0x2b421f0c39b0546 0x3e42924903821e)) (q (w 0x48c0458456920b 0x1a8c34b853f02ee 0x2ed40298b748117 0x2492493c31d06d6) (w 0x4ac3df49258256 0x3ec19c49358242 0x29ec6c08abe929f 0x1b5c34c86bd0726))))) (q (q (q (q (w 0x1b9c21188a10da2 0x26b423d84e30c76 0x25762b2857109fe 0x330a4b4c1ed164d) (w 0x26161c489739426 0x268629286991985 0xcb41c48d19006e 0x1a646864985930a)) (q (w 0x39d41c489851b02 0x261646d8947144e 0x269e4c58a0911b5 0xcbc19a8cf11341) (w 0x123a4d0c98b058e 0x270c010448f8906 0x27563588970937b 0xa8c15f82cb09bd))) (q (q (w 0x1b3c2928cf109bf 0xccc66886990d72 0x188a367c94711b6 0x26ac4f3897b1826) (w 0x25cc06b814f0e56 0x236c4c581170a92 0x177c71c4623917e 0x27d64ab802117ba)) (q (w 0x27d43118a2f11e9 0x268436788bf1042 0x262c46d8985134e 0x12546214623928e) (w 0x14946c083010926 0xce436a86a7063e 0x1fe41c181011426 0x77c0f4890d1086)))) (q (q (q (w 0x228431181c503d6 0x26144d389a11042 0xc064a3898b11b6 0x15cc6c089d51319) (w 0x283c19986d10d32 0x236c18089650c76 0x92a180c9471316 0x257424b8cbf08be)) (q (w 0x26342b284ff0c76 0x33ca249c3290ae6 0x94464988630402 0x26ec4d588f512f6) (w 0x2434195875b1ca2 0x263406f84930782 0x15d42b989ad1086 0x22fc11585710aca))) (q (q (w 0x152478b43c19042 0x1af450c8c1311ea 0x208445f884319a2 0x26321e0c3c112ca) (w 0x262c1e085810d66 0x124e22f8aee8783 0x17aa24ac62f09bd 0x360227fc62f0c9e)) (q (w 0x178c24a44938926 0x92e19482450496 0x128224ac5b713ed 0x1a64668462383c6) (w 0x92c01b80f90a4a 0x262a125c98b0782 0x9321e0c24b1cea 0xdc6c0824d89be)))))) (q (q (q (q (w 0x1b3e34c83290a4a 0x936194845f0499 0x130c082856d1359 0x1274250801508f6) (w 0x1b3c019824d1cca 0x1ae44f5828f051a 0x9365b483290d76 0x26b2020c5490081)) (q (w 0x1ad44b8428f8b6e 0x92c1e0824c8d73 0x92e4c589470602 0x15ac2be878d1359) (w 0x92c4a386ab131a 0x261c645814e849b 0x32da180c54d03be 0x15b400943c19d1e))) (q (q (w 0x120c59f46cf8afe 0xdc59648a18d8a 0x92c1268f4092bb 0x31c066819c849b) (w 0x6162ac8184930b 0x126a4c3c5171991 0x261a4d0c48100da 0x143c4d049a788be)) (q (w 0x4355898c9343 0x92c4a3824d12ae 0xc616480308497 0x1fca126c5a313ed) (w 0x1ad446d42c988fa 0x25c4410852d13ab 0x1a5c50c8a930a92 0x251c125863b0daa)))) (q (q (w 0x2416230890493eb 0xa0c47083250f62 0x2762141c51318aa 0xa0c0428d8501d2) (w 0xa0e2898c55025e 0x130410c84f5051d 0x11fc49980f51cb6 0x297c3d888c51b0a)) (q (w 0x3d604280e90c7e 0x342308d8f1cdd 0xa7418a831701ea 0xa0c31f80850532) (w 0x1eb 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,139102516093015),(1,1491011),(2,130857387729111),(3,1044962120297414791),(4,1148541613997547665),(5,1008928926440472734),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(16,8412530502476195242009),(17,10330573015638421454853),(18,139103590383803),(19,1026900988382969977),(22,76473081297118850762317849),(24,108312969576589),(30,8449568166842102784136),(32,84628386433217747979804692),(33,1139537711398584407),(40,74357461157846294518292615),(44,7932847631706153353351),(46,84628054391816724827807751),(50,136903627546777),(51,125354527105048),(68,11806488200064943775769),(69,8449631224934608576665),(77,389300641935232441916208542080267184160785),(78,11437553330685716389913),(79,1148536116774953113),(85,2150098845719558013830939430526982),(88,14093884482798926438455),(98,1860096054491144230),(100,2398355985748178763798),(104,11806208975237504303121),(105,5071174397523272421231499501068471),(106,127557309071495),(110,14942159953224739758086),(113,1143996227424518168),(114,76473118249173589580570769),(116,7933059319581075726472),(120,828750302903738501),(121,55617266207344130883035289),(122,5152286701452746084062726219571326),(127,1855536379099545632),(138,7181353014),(141,1139510222869782592),(142,212945636025492529259076435972),(161,963870386419859607),(162,954848893111279751),(163,569519520464782982939780833430),(165,76473671809121789301661864),(168,84629271876933285769805832),(183,14905446628855839596585),(186,557121078272726585324201902213),(187,1108007568553951367),(188,572005537026596895),(190,84629271876933286239608852),(191,11806208975238779346969),(194,102265185853586),(196,123709487833223),(198,720660063086346375),(200,7563957791726800871560),(202,16711688345),(210,5172583969358076896419974768468118),(212,69217792390001096586739844),(219,64381978300462753186365464),(228,6383334645262242160775),(235,711654512695975969),(241,14631444613),(249,4464580488032411901977),(250,14905446628856040898589),(267,7121127828872801714200),(270,16711983319),(271,1040435979809628329),(272,548888),(275,10939998328),(278,5152348602382944499075917903282326),(279,702640713217089569),(280,6004316231099598000573751083728900),(282,9371765736939972976680),(283,1139536612759609506),(290,810742502202318980),(291,11806208974138932191257),(292,1026915284316102788),(293,17047003262),(294,1108009218089869462),(297,89464348038143194538647559),(298,124826276785102732720005145),(301,959367887847751827),(308,819750800968704134),(309,1035927981531660455),(310,1035923583082487942),(311,1035927981531652230),(313,1697904892637011999),(315,11806488200064071442464),(320,6678482549341814923397),(322,8265100717857529208985),(323,631419243840446821342454792354),(335,1148541614467727558),(336,1769972931565568044),(339,440756830163169145189180882972),(342,1134981881210372192),(343,8412562077158187901096),(344,1148548761762848927),(345,102266259734690),(347,170982581715006),(348,1148553159809392795),(350,77078097798422106008182941),(354,1139511872942645421),(356,127008694264004),(360,130302598054029),(361,1396149973036703791),(364,837766849014022289),(365,9334863232799689334808),(375,477901681466873220910678270105),(382,609138438975003871658447847592),(384,58491711421599386827939324010782990356),(387,869299743725289634),(388,9113547359708362563741),(390,1044962122311065775),(391,106115355779234),(393,38386973837479376276873241),(403,837769598330101906),(408,1139528366354800704),(417,7895918079571503816727),(418,19647332212727234408218646),(429,9408979023550479835298),(430,711647910324084761),(431,855785096552431766),(435,240188780625111979652970348552),(442,139103321989303),(444,864777999537676313),(453,8449568153646822473861),(458,1031444175731146949),(460,9408839382824302059682),(465,981889732597473426),(467,226507516346456),(468,136904768495769),(480,609136625549358428175966994583),(481,139104864895072),(482,9150611998933997396054),(483,76473265890690621108625570),(489,684615319523917848),(490,9408979025199747293346),(495,1108007568553976006),(496,9408974489714014150812),(509,869299742987010207),(510,1148524020670759074),(512,1139516820879220905),(519,38386641791551661135831060),(524,864796144030818462),(525,1144019871287656606),(526,1139536612759666850),(527,1035950524204638342),(530,215421214167891416913954471967),(531,29319661151891647279530009),(544,9408708773487171616928),(546,7121289991448763343008),(550,1044961021927227590),(551,262474421489161483201370275844),(552,887298196832829572),(553,896305396087570564),(554,950348591616016516),(555,124804368744580),(558,1044949476517675141),(565,1026937276964839556),(567,628947895979257966596365402260),(568,7647042894575060158912772199399479),(569,1468220762757849094),(570,7047228246642347671584),(578,999917328669024391),(580,1035945575865442438),(581,4464580491881910820886),(583,9076843046387612049615),(585,70126147105799939059515524),(586,1108005919286091926),(593,1335320),(594,4685936917165254303785),(595,1139547060267761784),(597,923326993851793540),(599,932334193106534532),(601,9408974512256620175567),(602,986377388634980484),(603,139102583545977),(604,119860593524899),(610,130857454641328),(614,959367338091946117),(616,9335178503470605254818),(617,1031424932129742981),(619,1148555359436914878),(620,3579064714899979952159),(623,1144041864137384101),(626,67103020796430335752749201),(637,8302016734450324963473),(638,1044949475913834641),(639,1121522216464916676),(641,1062963875161890992),(655,125358687567925),(656,4320675711890617249279151058911319),(662,9187523500931043066009),(663,1108009217821393103),(667,1540340480276619286),(668,127557308375089),(670,122060220711062),(673,123709488226454),(682,76170591736445543856177300),(685,628947897159989211547749826710),(688,15369609380),(689,968373436022988947),(708,138553499222172),(711,1031448573777354916),(713,12987052816778857734176),(717,1720444883556900943),(720,2150173131189928875084353894891550),(735,127008492937429),(737,8560302678328783331490),(740,84628054184645643940839441),(745,84628386437713650757304337),(750,127008023158934),(752,68010121102126211715580006),(753,16711999717),(755,1121513417351692441),(768,9335065929423644672132),(772,1071984270166769830),(773,10939736166),(774,1013428127551193233),(782,1139538264443338916),(784,860289795288826018),(785,1044954973471834245),(788,1108003719927357575),(789,9335174024609922359383),(790,16980385998),(801,1139534415212847257),(802,76472860107361394691244225),(803,623980117149097099099533393950),(804,7859195787042723635353),(805,93695846661227923003334678),(812,1396185707164459033),(814,8449626711987856973988),(815,1135037413527748780),(817,959367336615452819),(818,2941239),(819,1139516820946182196),(820,1648386740299874350),(830,1144045712428351662),(833,8818611126460476784800),(837,7859182273494592520345),(860,139653278580789),(871,117111814070405),(878,6715326495144419672197),(882,139654890217658),(889,84628054184646193965113349),(892,42041399359523367897932466827806556168),(897,140203706269886),(898,7896021713497137275014),(900,7932987261437885997188),(901,13208337187766832390185),(902,1121500773102297238),(903,1751958533056086060),(904,1823994134176776196),(905,1000352269719158940293994381341),(906,7748447747163028619411),(907,4685765761687045275670),(908,3547447),(909,227052842434582),(910,1117009262330716185),(911,4685909891719199383590),(912,11806208965891655467037),(913,106390158144070976665034777),(914,76170185763930494244798588),(915,140202833731774),(916,31133566412661804285370376),(919,3449113),(920,2109588490735310590562870363340808),(921,3514649),(922,3547417),(923,3416349),(924,16711688373),(925,3514655),(926,3547423),(927,981902380337037398),(928,1319590975911280644),(929,810732054760554512),(931,3449129),(932,3481897),(933,3547433),(934,14942340130748496445506),(935,140203236565127),(936,1783483730447679532),(937,1819512527466643500),(939,1176501089039917271056484411686916),(940,122060220711091),(942,3416373),(943,1108009767845642418),(944,3137847),(947,39549238965584192134316546891953938440),(948,67704494910301063121977368),(953,3547457),(954,3252569),(955,3318087),(956,1585320400987086873),(957,36573843362444225194147860),(958,1720444884026400823),(959,74357129229031411410845828),(960,1134987379439861881),(961,981897982156013608),(962,1860038329056813078),(963,77078356097894928780533922),(964,125909249728676),(965,3514711),(966,125908511531215),(967,1026900988382969956),(968,53199193175658590463164552),(969,954852191243387012),(971,55617266225352479594782781),(972,3514721),(973,864771401797632064),(975,1148544911525945506),(976,3449191),(977,3481959),(980,140203303493808),(981,1134987379439861884),(982,70124486732196270763475077),(983,123709957988512),(984,1143994578694602878),(986,4685896368825488080928),(987,127558718603469),(991,963850593599782998),(992,819735405523927094),(993,3416445),(994,1116972980930379896),(995,4464580493531580923936),(996,4990042272347147856988088550359193),(998,1062977069301235887),(999,4686035998006323879967),(1004,16712007863),(1005,657604719426961424),(1008,869294795519344656),(1009,869295345410384034),(1010,140202162692303),(1011,4685909892269961912351),(1015,40878426302497288905804129493987901600),(1016,9150242661430939549736),(1017,127008694124740),(1023,8781695141208258961583),(1029,15302434965),(1030,684627416702812184),(1036,11806208974137992618001),(1037,9297848144166145523836),(1042,1139533859148005463),(1046,7121258459653295325332),(1048,11806353092076257116189),(1049,1139528365549494324),(1054,75264081897717705106325636),(1058,1121500773102297223),(1064,1121518367436087446),(1065,711649014467035166),(1070,1044941228771451043),(1074,127008022667411),(1076,99516071190662),(1077,1139516819536814132),(1078,76472897032373089697472681),(1080,123709957546129),(1082,15369674915),(1083,1035908187637710950),(1084,13208364209366676987945),(1085,116558031536260),(1086,824258248953725061),(1088,1148524020469325969),(1090,1148544913740587177),(1092,7932928714643804070023),(1094,139103724937380),(1095,16912769145),(1096,77078282130749907755303060),(1097,140204712960188),(1098,1008886589873487968),(1099,139103590449315),(1101,238047958712342),(1103,314470019239010186554421731369),(1104,1040455223410835663),(1109,16711688361),(1116,139103590686896),(1123,1013428127618572447),(1129,123709354000547),(1130,37781330218940160975044630),(1135,1004416529646256264),(1141,9076811512392852299911),(1142,9076811514592211124359),(1143,1112492474403037348),(1147,16711606425),(1148,4422080338314117699579800034803847),(1153,693275741697813286195451600913),(1154,117112082473093),(1155,1139511323186667673),(1160,125908377272456),(1162,125909182619784),(1163,9335011874132817518745),(1164,68915560935102388437680265),(1165,68915560935102387431063700),(1166,1117012568181407864),(1167,9408965508355497320607),(1168,125909181988997),(1169,7933032305682778628231),(1170,9408663735840825090183),(1171,1148524020133961863),(1172,1396163717603188767),(1174,1108003719927292039),(1176,8560329705973257527462),(1178,7896030706402270937174),(1184,9335065917328211706009),(1191,7859159753297432559769),(1192,76169447894168094276288566),(1198,968391028947189893),(1199,626473526762809314453939830934),(1204,11806353092076122742801),(1205,11437553339481809412137),(1209,1121499673657778324),(1210,74357498236005667501957255),(1215,628947895684105556716598509716),(1217,13909417045358889328681),(1218,6936696433976968110220),(1219,117111143178387),(1223,11806208974138932191261),(1224,1008923978503233625),(1225,828761848849604741),(1226,9076653869361651949718),(1227,6936804533563372576901),(1228,1720444882482815007),(1229,6383316631413488566420),(1230,118211392823431),(1231,3579060201952221798408),(1232,1044962120297488519),(1233,7859182273494592667801),(1234,1071986467646464175),(1235,125908377051283),(1236,3383639),(1237,3383607),(1238,1144034165945630846),(1239,154485544902678),(1240,26598655675502555197259796),(1241,1720444883153903647),(1242,1148557008704381135),(1243,210560637919254),(1244,140203706269907),(1245,2040039),(1246,532378598870995937969970683929),(1247,8302039248048467902494),(1248,1396163717401862175),(1249,125908511531156),(1250,3383679),(1251,56826191963905616159858828),(1252,689133764974657566),(1253,959366237774938265),(1254,117112082432133),(1255,117112082702469),(1256,138003004956805),(1257,122060220211335),(1258,139650057355365),(1259,130306355986532),(1261,1139538263033618577),(1262,9150310206077084893214),(1263,1544788004810981408),(1264,136904701313193),(1265,16711999672),(1266,833250051756556328),(1267,1396172513025007638),(1268,257522661258232982507327135769),(1269,16711614633),(1270,9408668240540568117398),(1271,125909182128261),(1272,139103590695108),(1273,1139547059461750812),(1274,9372067486915193741401),(1275,1108007568822427798),(1276,29319919509893120245760032),(1279,140204713017532),(1280,9408668240540769443990),(1282,122060220391559),(1283,1720444882952658999),(1284,16711590057),(1285,1139547607807819828),(1286,2398346975798534316054),(1287,2039992),(1288,84122639171612),(1289,1112492474403037332),(1290,127008694296791),(1293,756688860037414952),(1294,136904768422071),(1295,16711606441),(1296,1116976830227611700),(1297,139104060145843),(1298,136904768397465),(1300,262470492037476332793191841836),(1303,16711614647),(1304,846777897163399315),(1305,959370087072440467),(1306,140204444156073),(1307,1148557006153883817),(1308,968383332164452484),(1309,631407152995754114171500994708),(1311,77075810226508334890238102),(1312,69824827285535),(1313,623990997887383082222459519124),(1314,38386973864497125079121951),(1315,86321931657268),(1316,105015844151461),(1318,9334881264245931221140),(1320,1148522920622260386),(1321,1031430429688012936),(1323,36573843362462369485029408),(1324,12617996333166656430099),(1325,3383655),(1326,1139541563179573456),(1327,9371914347487110922366),(1328,693273021577825671729526317081),(1330,9297992278594801811480),(1331,17114800312),(1332,1148541613997547673),(1333,9408663735840623763606),(1334,1144045712428294318),(1335,1071984268623323333),(1336,1013424278723928224),(1337,139103590588564),(1339,869294244422164616),(1340,7932928714643804045462),(1341,7859209291242790887558),(1342,139103322144796),(1343,869295894495019144),(1344,26296534932603932728623129),(1345,720660063086346385),(1347,1121512867863363608),(1348,1121498015665127448),(1349,140203236311206),(1350,4685765761687045324832),(1351,257511175503540295367743766536),(1352,4058752127205888016406),(1353,1044961022799683748),(1354,9076816018191838306482),(1355,711652310518341665),(1356,4686017978110256078873),(1357,1148557009711120606),(1358,572008833883758630),(1359,8449437548707872874653),(1360,1139514621721690274),(1361,828762948898160788),(1362,12618144956902229598278),(1363,1139538264443338957),(1364,194072325898302),(1365,1148541615004549255),(1366,475426708082689692630238068884),(1367,15503843494),(1369,9297875169613139968124),(1370,572008834085085222),(1371,6789217058628868120709),(1372,8301904129064732737693),(1373,130857454665901),(1374,28413003779752413337411615),(1375,9298230997419579539660),(1376,77078356169961868734480504),(1377,77075699505508196780597405),(1378,4685909895569033642016),(1380,1787965337157812228),(1381,869298094524981415),(1382,9298230997419579277484),(1383,4503148070054836992469201363058833),(1384,84628386437713650757320721),(1386,846777897297813668),(1387,869298644079460514),(1388,851279847053607069),(1389,1589840494832894014),(1390,828761849185280148),(1391,1121499673590669476),(1392,1265564827511291936),(1393,29319698112917294421278728),(1394,93695551328666361425813529),(1395,864776896871931929),(1396,11437553313091718209561),(1397,12986944728738331598873),(1398,299612925157436709689281183769),(1399,70126147096801536703266948),(1400,1585389670891192352),(1401,7895855029175781105673),(1402,11806479192865823260701),(1403,163285597749336),(1404,11437274089914821238809),(1405,4685909892270431715360),(1406,1148557009711120574),(1407,9187442420738211446838),(1408,819741999438700567),(1409,16980385820),(1410,74659582035868850941395097),(1411,959381083127947397),(1412,62870636653085369849487502),(1413,7674624745369370738828),(1414,138553766936629),(1415,9371909852130196578344),(1416,9224480046622218576019),(1417,63475357754257671850197139),(1418,1720444884026400827),(1419,9408947493956987871391),(1422,136904768299161),(1423,1121531562716111001),(1424,1108007568553975958),(1425,1108009767241474203),(1426,828755250907390100),(1428,1121531562716209305),(1429,623979815286658158755778363540),(1430,118211795779732),(1431,1720444882482896927),(1432,113260906135695),(1433,58337681387915715420618897),(1434,7822122132367738052740),(1435,8301904129062719357064),(1437,963857191877664901),(1438,11437553330685045162015),(1440,1013429776952729733),(1441,118210789040275),(1442,9150553435095270719608),(1443,13208332683068297371689),(1444,631407757753825344061393076372),(1445,9408965501208202059959),(1446,869298644079460476),(1449,12618144956902162227225),(1450,609126650177158998776142250116),(1453,102265051635858),(1454,828754151395762311),(1455,6789217068524942598277),(1456,4685909879624235745311),(1457,1144031963700273247),(1458,1013428127618302111),(1459,123709488226464),(1461,71937838568131166416920721),(1463,8523251547150365376687),(1466,9408708773487305965734),(1467,68009752068147399820951688),(1468,846777897163235461),(1469,16913170553),(1470,628947897160025245293376422038),(1471,139105000005820),(1473,959382182505652377),(1474,1022420481855627428),(1475,1022418282630906004),(1476,968391031027835033),(1477,9408965512751396298927),(1478,130857253478576),(1479,1860056469454905366),(1480,140204712976577),(1481,1013430327111630998),(1482,74355727132375417770549383),(1483,8523224525002509566087),(1485,7121289989799294664879),(1486,5172633476381584306014609172873350),(1487,9298023808193663434908),(1488,8449437547608159715461),(1489,9076874545743393079471),(1491,9076626847213997645974),(1492,140203236565190),(1493,8523251547150365401238),(1494,963870386419851397),(1495,8744801651410431770822),(1497,77075810226509984157679766),(1498,1148524020133961878),(1499,8781650092015765151889),(1500,959372835784401053),(1502,127008693616775),(1503,6494006103054195196039),(1505,1139516821281816738),(1506,1135011022027219100),(1508,959382179284066437),(1509,9408979019151762096192),(1510,9408947485158747242658),(1511,1148518522441425049),(1513,1130533264211607716),(1514,77078097798411661318832287),(1515,1720444882482872351),(1516,125355601207437),(1517,16712007895),(1518,136904768676024),(1519,11437373174605322436639),(1520,1724914395572043808),(1521,828761848245551251),(1522,53332152672281),(1523,7859182271293958594710),(1524,123708347064456),(1525,15302557817),(1527,1135026966690889852),(1528,1144014365272825887),(1529,6198808639032118452264),(1531,810733703222796349),(1532,138553766936697),(1533,16913301625),(1534,15302295673),(1535,1071984268623061157),(1537,4361173682034490242070852326752391),(1538,7047444454062500708488),(1539,846777897163571333),(1540,1148557009710989502),(1541,7822234725107067043972),(1543,1148557009912447198),(1546,127558449922184),(1547,968373436358566035),(1548,7121289989799294664863),(1550,2109588495873503591855074194915345),(1551,1008926177124515936),(1552,125908376780947),(1553,869298094457921700),(1554,9408978994413287415970),(1555,1026918033095172228),(1556,950360688592978068),(1557,936862535100989575),(1558,136354073288824),(1559,1445703313302937625),(1562,1108007568553951255),(1563,959366236432547868),(1564,125358687854678),(1565,136349643218968),(1566,7637744768020833730696),(1568,609136019684333933426464112808),(1571,140201759989950),(1572,176480139853886),(1573,968387732626989206),(1574,138555109081189),(1575,8043748802220791185540),(1576,4624854909797813294788254985568404),(1577,1044962121103302852),(1578,118211594346631),(1579,16711868585),(1580,869298644079050780),(1581,9408708775685859303581),(1582,9371954918370355814558),(1583,1400689309610598431),(1584,869298094457921684),(1585,122060220588179),(1586,4685909874125201203225),(1587,999917329071923359),(1588,136354743689336),(1589,9298127387684947132540),(1590,76473265962750964663812252),(1591,1139516820879220884),(1592,36573843362444225194131464),(1593,1148545463832150192),(1594,1139516820879220900),(1595,9408708775686329204905),(1596,112713231007880),(1597,1071986469256954001),(1599,711654505246302225),(1600,954848886466486293),(1601,108312969494662),(1603,9335119979764321132676),(1604,74356870862035935812698271),(1606,999917329071923353),(1607,9076622342514455814294),(1610,76170591758968490734878868),(1611,140204712624301),(1612,140204712566957),(1613,869294244623491205),(1614,7637744768021773295756),(1616,118211795656837),(1617,1108003719927685279),(1618,129660762420795607546511374),(1619,74961333834901890245099640),(1620,176475777458198),(1621,314463368375831114154378469384),(1623,869299194304913553),(1625,1945608371244236832),(1626,117112082899092),(1628,1031427681043259561),(1629,127556637565063),(1630,15436906723),(1631,127557309087877),(1632,8560316187478465282246),(1633,16712122552),(1634,255035295425001063863829135382),(1635,1396151622303997977),(1637,2576123542324171682469133957726216),(1638,140204712763580),(1639,936857587298787463),(1640,2040054),(1641,2040023),(1644,8523395679379461947524),(1645,136905708019893),(1647,7674633752569565028492),(1648,631425892784817696069005861012),(1649,64382089111547529435299997),(1650,7674638256168252850309),(1651,17114800360),(1655,981886983952621719),(1656,959375034069352613),(1657,123708950970527),(1659,135255434215631),(1660,828761847977156741),(1662,6198822165229935296552),(1663,1026929028479910053),(1664,8560320698775009042565),(1665,74355727132375417971966087),(1666,3579091737048976195606),(1667,77078356160925530475372706),(1668,139103590449316),(1669,7785255666367503343748),(1670,136905708314808),(1671,6789122482486937452679),(1673,828750302635262087),(1675,7859159753297432412313),(1676,68915560935102388437680260),(1677,1044961022799421613),(1679,14905446628856175190060),(1680,52896666541324006669254792),(1681,1108003720128938134),(1682,7859128219301800099880),(1683,9076653868811761819798),(1684,8301827550826086908040),(1685,53198824209243672341971077),(1686,1720444884026662999),(1687,1035925232349929606),(1688,569509848836932696514374058118),(1689,129757943177392),(1690,3579078226250094084118),(1691,15101313184),(1692,11806353092076256960529),(1694,1139516820744904864),(1695,8191250673024489439367),(1696,9224480049372071608498),(1698,7268863942938726662278),(1699,1396185707835744278),(1701,84628386437726844896854036),(1702,125908376821907),(1704,828762947488784519),(1705,1148557009912193183),(1706,140202632265903),(1707,119860996194508),(1708,77075699519013497903227025),(1711,7121289988698641997972),(1713,16711983288),(1715,89464975227449398050234376),(1716,1148545463832297679),(1717,7859141737249454194841),(1718,16712122597),(1720,68009715161149554038136982),(1721,1035923583082487951),(1722,8523251547150365376678),(1723,8818588628804915822788),(1725,1040449725517054102),(1726,1139527817538994228),(1727,1107989974287311011),(1728,125908377288852),(1729,1148544911861424294),(1730,828755250437603476),(1734,9335174033409303806120),(1737,1148531715977003167),(1738,15975497418159247663142),(1740,136904567349432),(1741,9187325324955051303060),(1742,139104865755256),(1743,1108003719927685270),(1744,2089209),(1745,711647912471830561),(1746,981897982155882520),(1747,959366236768223379),(1749,1860034479021023257),(1752,12618144956902229598230),(1753,76167972019532010070442038),(1754,4685864843627962032153),(1755,9335097462319832539309),(1756,16711606453),(1758,1860034478551121945),(1759,38387195238940657437827097),(1760,103367843486942513972305945),(1762,609136019573626447386241253544),(1763,74356059178275094828277929),(1764,123708950962329),(1765,6789122482486937550995),(1766,623966514704295407736429379608),(1767,4685896380920317272089),(1768,4685896368825487982624),(1771,129757876101316),(1772,810742502202318997),(1773,70124486754712069675851909),(1774,631417429234187251788138356884),(1775,4464580493531178205216),(1776,74356059200793093166407842),(1777,981897982156111924),(1778,7010591510957722427527),(1779,54709649410832983379918876),(1782,981897982156128310),(1783,123708011520153),(1784,1135030815786934396),(1785,1035947774888738918),(1786,129757943013552),(1787,1044961022799356068),(1790,1148522919883980959),(1791,5756032705080064180249),(1793,101167217795220),(1794,129757473013929),(1796,102266461036706),(1797,6862949995027451101320),(1798,860288145685758111),(1800,77078245480481431196590214),(1802,981897982155915292),(1803,6678405983748827086872),(1804,130856984641705),(1805,76471679389622843269824674),(1806,62870046294216368882516103),(1808,8264965591174996852832),(1812,6789226074075533926550),(1814,8302039248048468779060),(1815,8301863596116719902868),(1816,9150409306713055330424),(1817,42372976196676532995588376372647837832),(1818,1139536614974202025),(1819,7822243731756700311687),(1822,1117016416471720056),(1823,9150598490336890331256),(1825,9150598493085333971064),(1826,1062963875161702575),(1828,9408956492908697215096),(1829,1139536614974103716),(1832,16711688375),(1835,9408956494009484279928),(1837,1044949476048052359),(1838,9335165016312028504233),(1839,86443915016481287933517846),(1840,9335065917328144457780),(1842,8560325195776425787526),(1843,84628054391829918900232212),(1845,1112516666678870180),(1846,1035927981732978822),(1848,9297983259302731743356),(1849,1121531562514907305),(1850,16711491737),(1854,4990042273254063605149242020479144),(1855,1121502422502916148),(1856,3837386676580274069542),(1857,4706083592785844875714312574918788),(1858,869299194305093801),(1859,62870636653088118829883534),(1860,9334921795542260662431),(1862,1044961022799421573),(1871,9335083931727190958242),(1875,981899631423553588),(1876,1062977069368598703),(1877,8264843959344669401113),(1879,125356540370998),(1880,9408884439714383716527),(1881,1121498022309003316),(1882,154485075001366),(1883,67103463518288104782012566),(1884,1040445325591249030),(1885,702645111263600673),(1886,8523377658934980837509),(1887,1076474122878681250),(1890,8486511172590022500448),(1897,15237474523478155927583),(1900,124809201172684),(1902,1144049560852611192),(1903,136354743648309),(1904,1139527817538895912),(1905,28413003779731519931842579),(1906,2089328376143321430151086058184724),(1910,29319698144442492215566356),(1913,14228553849),(1914,1026900988382969909),(1915,1107986675685154966),(1917,15302557749),(1918,67103020796430335752716433),(1919,68009715161141307633746065),(1920,139103322144974),(1921,127008962683044),(1923,1139547059462455416),(1925,15302156409),(1926,9408979002109734609058),(1928,106114214838425),(1929,240188780625143517496624783385),(1933,125354929758238),(1935,693275741697957409080779939857),(1939,1860034479222349855),(1940,1144019320927789214),(1941,1148555359436939483),(1942,139103590703292),(1943,9335174025162966597800),(1945,17114800357),(1946,11474370266437979136041),(1947,125359358943328),(1948,136354744500320),(1950,125355600846888),(1951,8377249254085287559378848803184665),(1952,139653278580857),(1953,140201625657503),(1954,1139533865322922080),(1958,76775497444674020832575662),(1959,65894242622850078675615876),(1962,871556941372119783321308422175),(1964,76472417214332197889540129),(1967,1697910392141578272)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2728370 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x154c27a85011359 0x117c35c42838932 0x38c23f853d0506 0x297c07481650f62) (w 0x2ff2071c821128e 0x1c43d8825b1a9a 0x144c07a890501c6 0x15342a3882112ae)) (q (w 0x251c12589f51316 0x153476e40e38b8e 0x26b42a9808b1042 0x2a4c34b85610f1a) (w 0x22e4a3824b0c62 0x22c4ab85471db9 0x251c3188a930d2e 0xe244ea408b8496))) (q (q (w 0x151c2a4898b1042 0x3a6045897101c6 0x208207ac08b0d71 0xe1c1c2898b0a9a) (w 0xa3e356898a8507 0x22fc01088210712 0x3a407a88db0506 0x22e071808b12e2)) (q (w 0x18d46c086a30bdd 0x18bc79740e388be 0x3d60ea80d081d3 0x1502141c6571be9) (w 0x12c42c544c18246 0x18d422648c58952 0x313c23b8012889b 0x13742618de291c3)))) (q (q (q (w 0x15946f149338aa6 0x15c471685d909f2 0x2c724eac8c903f6 0x1d8459e46378c6e) (w 0x236c4658b2f0ec3 0x18bc4258ce717b6 0x18dc451825113aa 0x178c46888f71182)) (q (w 0xea631783a91186 0x23622f1cda111b5 0x233c46485730d62 0x23dc46043a98752) (w 0x275666988ca8c6f 0x31e24eccaa90b99 0x31424f49f58912 0x332c215805b0ed6))) (q (q (w 0x378c27a869105e2 0x20ac33081e50ad6 0x165c2be8581113e 0x3acc6d0863b11b6) (w 0x236446483a9119a 0x1b2c4f282510c2a 0x227c1f785e2913f 0x1e543bc45e39d66)) (q (w 0x23842a047799b56 0x144c2be8b210b6e 0x1af4668489f8276 0x233a4fec39313f7) (w 0x334c07488cb0bc6 0x52454488d911a2 0x172a074c9bb13fa 0x165c6de87951eb2))))) (q (q (q (q (w 0x236c73088cd0a92 0x26ec46882511b42 0x232c46c88a31192 0xe3c4028e7f19a6) (w 0x167c15b45e381d2 0x178c42583f715d2 0x23441288cd31196 0x39fc1c789bb100a)) (q (w 0x228c6d088db01d2 0x15cc46c40e9941e 0x36fc46142b79192 0x27ac73a838d100a) (w 0x287c4608da111b6 0x334c465862b11a2 0xadc46680e911b2 0xade006810481d3))) (q (q (w 0x378a2f1c7a10bf5 0x2b922fdc4f90a0a 0x39fc50e462b9e6a 0x2aec6ec47a19182) (w 0x23243308a931b02 0x2ba438c87d10df6 0x13fa37dc3f70b3e 0x80469b89bf08b6)) (q (w 0x201428586fb1096 0x1a6434b87a10752 0x18ec3d082511ada 0x334c46588d11146) (w 0x80469b44ff9156 0x1c6459e884b137e 0x2afc33088790f4a 0x233c28588c90ae2)))) (q (q (q (w 0x228c3d0825109fe 0x334c465863b1156 0x13fe46880e90dce 0x19f237dc6ab11b1) (w 0x17623d0c6890606 0x1f8c22149bf988e 0x27f66d088d68fc7 0x1984696889b0fa1)) (q (w 0x1f7c18c850f0d22 0x36f4395863b15a2 0x228c4dd88d104a2 0x45c4fe88db071a) (w 0xe3c40285491cfe 0xe3e46b89d511ae 0x1f2a3d0c7a10d25 0x235a2f1c6f50bc6))) (q (q (w 0x1bda1c7c38f141e 0x26ec27f47cb936e 0x236c46b838f119a 0x2f0c74f438f93fa) (w 0x157435444ff8606 0x123e362848e8abb 0x1bea3efc64f1bad 0x226e5fe878d1afa)) (q (w 0x151609d86c90a89 0x228e27a8d7d1191 0x2912468c6c507bd 0x228c37d49b78b3a) (w 0x23342b288c89147 0x1b422fdc8cd0bf6 0x235c35b86fd0d0a 0x1a162ab89331146)))))) (q (q (q (q (q (w 0x27662ce83f313b1 0x2fdc501c56d1191 0x212c09d88c10e2e 0x1aec4fb810913b2) (w 0x1a1446d893309da 0x17ec0f588d701d2 0x285e451838f1186 0x15242cb81eb1a09)) (q (w 0x2cc501821a9433 0x286408481bd0386 0x212c4e286f707ca 0x15242e687e70f2a) (w 0x7ac50b88cb0b2e 0x171c49984ed0292 0x15641c788c30bf6 0x2ce451868511b6))) (q (q (w 0x271440280b10c6d 0x276442541bd8f2a 0x18de35d89f70252 0x232c2cb81bd0b99) (w 0x27da0dec8050c6e 0x20aa2e6c6bb0252 0x2cc0de81e51406 0x24cc276868511b6)) (q (w 0xe3c46188d70bf6 0x1aec1ef40b39146 0x130c0598ea6837b 0x17ee3288dd68167) (w 0x235c419878d1af9 0x18de46486e701d2 0x3172328c07b1a15 0x1b0454d46858952)))) (q (q (q (w 0x235c31b8bfc8fcf 0x1f9a31bc6e701d2 0x123a3f3c6710b76 0x28440af448f8c36) (w 0x20ce05985d89057 0xf2243c4871af5 0x1bea01ec07308f6 0x3e45e446378c6e)) (q (w 0x1bee35888ce81f3 0x212e669889b11ad 0x2bb215bc015056d 0x1c646a3489b87de) (w 0x34e2451c6cd0f7a 0x80c04b493387de 0x10aa4ecc0bb017e 0x1c242ee49f787de))) (q (q (w 0x4b40c64a0388c2 0x4ac090887a831b 0xe6c1608620942f 0x204406f88368c43) (w 0x24a45978dcc9433 0x1dac4d589c50d5a 0x11ec53d8d809253 0x28766b6844d0d32)) (q (w 0x6843d5816b1b4d 0x13ac0a180990146 0x19842368b07037a 0x1e8c39d88790bfa) (w 0x2be408787630eca 0x844430890b07da 0x175c2ea81c503fe 0x9442b8856517de))))) (q (q (q (q (w 0x22f430a8db911e6 0x179c40f89bb12f2 0x1c0c4c640a39412 0x13ac1a681b307de) (w 0x21e44aa8661022e 0x11b44d58a5b037a 0x84c13e87290e8a 0x1854128842305ee)) (q (w 0x50e40f87f700c6 0x28c0a187391215 0x282447988bd0bce 0x175c2ea85751b72) (w 0x25e42b8856517de 0x1ad446c40a39376 0x12044ba40a38146 0x33dc5f741438d8e))) (q (q (w 0x2c442f584cf0aae 0x3a343d586c708be 0x1d7a0b5c5db0286 0x5ac4a241a18a3a) (w 0xd5438a416b8c3e 0xda20dec31d0672 0x1b1c13287ff05da 0x138c3db801c85db)) (q (w 0x14742ed89310ebf 0xe6c1a883388f6f 0x33dc00e4351863a 0xe6e2f785ed0996) (w 0x1b1c0698bab065e 0x146c28b869f0bb6 0x181a069c51d019e 0x32c06983510f6e)))) (q (q (q (w 0x181a065c5db0d8e 0x1aa437189310ebe 0x1b1c2ed831d0196 0x2eac199839a81a7) (w 0xe9406981bd018e 0x1aa459183a10dc6 0xc742ed86c70196 0x34e35589428197)) (q (w 0xcf456f80ef02d6 0x9046db85ed059e 0xc742ed82650566 0x37da0b5c0cb0036) (w 0xbb41b282b30666 0x32c00d831d018e 0x6f636385db02d6 0x9042f682cf0679))) (q (q (w 0x2a9c36d801c84cb 0xbb406786a90dca 0x6f413282b31d62 0x5ac498860709c6) (w 0x176c363801b0196 0x176c0a140cb863a 0x176c74680cb10f6 0x99c7468452819f)) (q (w 0x1b1c3038605044a 0x125a0b5c0cb0bb6 0x117c22985eb0d02 0x21d40b581431d1a) (w 0x32e06585db019e 0x33e12184670be1 0xa1a065c61f0195 0x1b1c02841438dc2))))))) (q (q (q (q (q (q (w 0x5ae120865c80a3 0x2e5a0dec1d11045 0x28fc23742258256 0x2162132c31d15ba) (w 0x17aa133c7ed03aa 0x15b415b4287872a 0x1e0a176c5150a4a 0x22f2197c5650ae2)) (q (w 0x3bc0db43518d56 0xe5622f85fa836f 0x114c22886250939 0x116428084a08737) (w 0xbc445c8bea8743 0x30ba1d2c1dd13ee 0xe94581446787de 0x3a0a1d2c00108ce))) (q (q (w 0x107475e8aaf08f2 0x159c27c8eb90c4a 0x21fc69e85771e02 0x52402183d10682) (w 0x5e442a44678002 0x251c233820108df 0x119e000854b1722 0xe944a389b51e01)) (q (w 0xe96000846711f6 0x2b22233c2110c19 0x3c2a28ec6f300ba 0x18c42f645f190ea) (w 0x17ee11482230c9a 0x371a2f8c5f110fd 0x15c448e460586e6 0x5cc0df46078aca)))) (q (q (q (w 0x89e305822682e7 0x24d2305c5731e89 0x16b4633460d825e 0x17362db85cc8cbb) (w 0x3bfa0dbc0fb036d 0x146447646a983fe 0x1b6e31289a08a33 0x3222260c51b0981)) (q (w 0x1a740a146e58d92 0x1d7e2a48f1e8287 0x2b3a3dbce0312fd 0x18c43c347ff83e2) (w 0x178625c85e08f0f 0x3072132ce0304c9 0x16647aa48ed85ee 0xb4e1fa82d29263))) (q (q (w 0x9521fac54d1135 0x142c63942558a92 0x24d61078d369137 0x3caa3efc45b0fbd) (w 0x29445e649758dbe 0x17c4528497f8d86 0x25bc30c88bc9343 0x289e5378abe936b)) (q (w 0x13aa515c79f18e5 0x116c2f04a2d89f2 0x17d4164848f142a 0x24f430b88ac8593) (w 0x28561518b9e8bc3 0x23a251ec6b512b1 0xd8251fc1171ca2 0x357a522c36b060e))))) (q (q (q (q (w 0x16ac0bb4a4b81ee 0x2f843be4a4f8d82 0x34252ac1dd07de 0x449e40d183c2) (w 0x22f400088ac94bf 0x1b7c3ef8bee94c7 0x25542d6886094df 0x19f253ac09d0cb2)) (q (w 0x3814273865f0546 0x2fa42268291157e 0x18f42b8850b1376 0x16443788537150b) (w 0x27ac54dc7650f16 0x2c32553c117128a 0x262455383931ac6 0x29d41a084230d5e))) (q (q (w 0x22f253ac81f11b2 0xa342c74aa793d6 0x34dc051896f055a 0x339c34b898d14ea) (w 0x242c1c889450da2 0x334c4aa8387071a 0x171c553837b11e6 0x3602051c8bd0c7a)) (q (w 0x25144b782ad02ba 0x171c66886990d6a 0x576507838911b2 0x177c43c8661157d) (w 0x2a9e2b28bee94eb 0x1e8c53a896f143a 0x9442b8834d0ec6 0x142c4c6897907de)))) (q (q (q (w 0x45c6d089bb0c76 0x283c1c9881f113a 0x9c40ae83410846 0x334c4aa415d8146) (w 0x1324660415d82ba 0x79c3984a1d892e 0x5744a24a7580c6 0x1ad466d80e882bb)) (q (w 0x5744858d6d12de 0x117c014883c9553 0x25bc4a282ad1b02 0x283c1c188d90d6a) (w 0x171c55486970d32 0x57448580a304e2 0x5761b882648147 0x28e05189fb11e5))) (q (q (w 0x2cb2156c0630fed 0x26245fd894508d2 0x273c4a243838146 0x2fec4e1894488d3) (w 0x90c35187889553 0x117c4c387ab139e 0x2ac648a89448f13 0x1e2455dc6af11b1)) (q (w 0x26244a28ab10096 0x28c4c48bfb0146 0x2ac65fd89888f13 0x18c424b4ac78146) (w 0x2b1c22f85651be2 0xe9a3c4c9450f12 0xd2e1a58ac79356 0x2632564c3150529)))))) (q (q (q (q (q (w 0xf942c885970e02 0x1c644d483490a62 0x1a7436687bd0f66 0x8ec31c858f1cd6) (w 0x117c1a58251117a 0x258c3578bfb11b2 0x8ec5644acf928a 0x8ec46c4ac986fe)) (q (w 0xd2a569c6af17f6 0x7dc0b4434b822e 0x7ec0b44ae98fee 0x23641218bfa95db) (w 0xeb44b48ae895f3 0x1dcc45e8af9067e 0x2ba607b83290f7a 0x2de43fb83ad12d1))) (q (q (w 0x1dcc45e8ae900ea 0x32844aa4ae98f7a 0x1eb257cc547128a 0x8f414e47ad80fa) (w 0x143c1568366847b 0x1ec40d42ad89da 0x2a3e17b8a8e9633 0x2c6e36f85b90e01)) (q (w 0x21f458ec1211b65 0x143c18b868c9643 0x2314559867d0432 0x32d448d8b250cbe) (w 0x1a6434d82330472 0x25cc58f852d142a 0xa1431e8a351486 0x25141c289e10146)))) (q (q (q (w 0x28d659088f293c3 0xe14521ca4317f5 0x2cda58fc9e11312 0x2c7c1c28285010a) (w 0x35343d54b1f928a 0x251448c838b00e2 0x3e440d4b2182ca 0x59459086a70642)) (q (w 0x262240dcb1f128a 0x36045fd4b218bce 0x18942444b23928a 0x55c2908b22964f) (w 0x21842cc8b210a8e 0x251458f881b03f2 0x2d7a290c20f12c6 0x2acc40dc0f90d4e))) (q (q (w 0x2c7658e88f29643 0x96c67c8d130f55 0x2c7c4a285211647 0x1eac4d382448a43) (w 0x1b6c1ca8f0300ee 0x185c4bc89b508be 0x277c6e046db917a 0x77c35f898d0b2e)) (q (w 0x155c19088411a82 0x3a3447987ab0ada 0x145423685db0196 0x26346fe84d6934f) (w 0x22742cc859710c2 0x117c36d84a093bf 0x251428789b50c22 0x14540198d808db7))))) (q (q (q (q (w 0x13d42408bef0f56 0x353458c84a1093a 0x2ce63ef845f1e06 0x21044ef80df0559) (w 0x23642b685570aa6 0x152c1ca8f030486 0x13d45f7850b12c6 0x1bfa156c9450fbe)) (q (w 0x9544c686bf14de 0x1d7c3b3872b07ca 0xab412280cb11e6 0x13d4340896303d2) (w 0x375c1ca8f030a16 0x1b6c3fb806308be 0x251459c881f0a96 0x26d445e861712f2))) (q (q (w 0x247c19342ad8c22 0x218400785b9162e 0x14544cf82451a82 0x29bc5f7846d134e) (w 0x1afc3a78ba90cd6 0xe5478185db1ad2 0x1b6c3fb80630fbe 0x251459c881f0a96)) (q (w 0x26d445e861712f2 0x95439543278c22 0x14546a0474f8ebe 0xacc5f783230dc6) (w 0x2274363830d19ee 0xc363ef83950bb6 0x1fdc193874f1319 0x23cc59c881f0db6)))) (q (q (q (w 0x185c4bc8945061a 0xc9e30889b5117a 0x258c2b28c5317dd 0x117c3ef82ad064e) (w 0x25e44da8611128a 0xf02156c8bd0c2e 0x11f42ed85dd061a 0x2554193c9450d8a)) (q (w 0x26d430b8979055a 0x2512156c8bd0c22 0x1d1413d430d861a 0x93c24d805b0e36) (w 0xe9a1cacaaf09ea 0x2fbc2b2896304aa 0x207c2a58117072a 0x117c59c87df0456))) (q (q (w 0xc9c4aa89451e06 0x2ea44c6830d11e6 0x2aea186c2ad117a 0x152c2b28963134e) (w 0x2ce43ef881f17de 0x11e42408955128a 0x308a186c30d08fa 0x48c3d54327969a)) (q (w 0x151c3664123825a 0x8344c48963055a 0x263c1d68d1712e6 0x26ac3fb876b0f66) (w 0xfb41a2834d05ee 0x2c7c45e89450396 0x9cc3664395830e 0xc32139c2ad0a8e)))))))) (q (q (q (q (q (q (q (w 0xe9e5fd830d8c36 0x9444bc89e31312 0x2acc4308109072a 0x48c4aa8b1f117a) (w 0xcf21cacb1d030e 0x1eac38289870062 0x144469480c1009a 0x10ac1d687f705e2)) (q (w 0x32a44b1898f01a2 0x56c1c4898904e6 0x251445e839502b2 0x72c0918955163e) (w 0x2c74559886107da 0x2a0a018c1870212 0x24a406887f7041a 0x299419488bd07da))) (q (q (w 0x3061c0890b0292 0x15942b88dc917dd 0x30601880c0872b 0x28c4c489ef17f5) (w 0xb7e16f831a8783 0x1a3c34885e50cbd 0x26e420c852505be 0x16bc33888710e06)) (q (w 0xf0406042df89f2 0x28c4c4838501f6 0xe04485839510c2 0x3064b185751082) (w 0x48a1e0c2511d01 0xf04236853d0706 0x22842d4838392f2 0xfb406089550a26)))) (q (q (q (w 0x242c45e82ad10c2 0x29941c08385072a 0x28c4c480fb0292 0x258c2b2857117de) (w 0x3ec1a082de8183 0x67c2b2857117de 0x4ac5958b9c85bf 0x23cc3618265063a)) (q (w 0x3ec448889d05be 0xb7e06089630aea 0x7ec5768b2102c5 0xe56060896301f6) (w 0xb7c1078b49137d 0x2fbc07d889d0b5e 0x3044b185650ae2 0x2c8a16fc39510c2))) (q (q (w 0x126e060842b81f6 0x144c450838311e5 0x3d44948955191a 0x175448587f707e6) (w 0x263424d820f041a 0x52445e82ad05be 0x28c4c480fb0652 0x258c2b2857117de)) (q (w 0x290a07ac39510c2 0x2c940518989041e 0x258c2ba80c101ea 0x272c21540c181f6) (w 0x5ec0b88c9481eb 0x58458c85170e2a 0x58606085c701f6 0x11b40b8c1e30931))))) (q (q (q (q (w 0x14543d989a90a66 0x11844e789550d9a 0x56c559812915f2 0xab406081610212) (w 0x3d41c489891396 0x9cc554895482c3 0x242c4c4816110c2 0x3d453283810712)) (q (w 0x30407d81491396 0x58607d8aa881eb 0x5946c2825b1631 0x5844aa417b81f6) (w 0xe0448580c104e6 0x29941c283891312 0x586430814902f6 0x26241568af914ad))) (q (q (w 0x130c05d82f113c6 0x15544858dc5015a 0x148410c8b2b142a 0x14940cc88c50d32) (w 0x35ac64183ad17b2 0x4ac2698c0712aa 0x2c74097831d0242 0x171c07d88f3146a)) (q (w 0x55c0ac81c50182 0x3512056c0f502c2 0x10a45c4812d075a 0x3ec1398ca912aa) (w 0x242c1f681090182 0x2e2423081228177 0xd12139c1610247 0x80c12887f705ee)))) (q (q (q (w 0xc44f1884112f2 0x2ec4c48273175a 0x71407d890b07da 0x5840ac810910c2) (w 0x22f4056834101ea 0x148409189548063 0x56407d803114ee 0xc607a816102ae)) (q (w 0x48c4aa854709b1 0xc4142890b02c2 0x2b443080c10b8e 0x3ec0cc8972815b) (w 0xc4056898913c2 0x3d407d816102b2 0x23144fa85548063 0x3042e3846113c6))) (q (q (w 0x2acc0ab8159024a 0xc40f780fb0252 0x2ba436640ad81ea 0x2b44c482ad15f2) (w 0x3ec0ac8ab3163e 0x7e448581ef0182 0x30a2056c0f50062 0x2ee07d80f90056)) (q (w 0x377a07cc0ad02f5 0x164c51441238a8e 0xfac09184f109de 0x1eec3b987991a72) (w 0x1b341dd83b10f7a 0x2624156854714ae 0x24bc4c080f90712 0xbdc42081c50182)))))) (q (q (q (q (q (w 0x7bc07d8b1f117a 0x7dc3fb81f91216 0x5ea091c0f50062 0x2b40a4812314ca) (w 0x22f415683c08247 0x25e41f780f9070a 0x14f436288f308da 0x154c24a8989191a)) (q (w 0x27c64a898d0b9a 0x2b409189550a26 0xc40f781f91216 0x3042e380fb01ea) (w 0xc7453c4031928a 0x2b6232816a813f 0x1c4406e810b0ef5 0x1cd437987730e26))) (q (q (w 0x3060ee86cd0f7a 0x1d54638805f05f1 0x7d4387871101ba 0x1dcc38c89f705a6) (w 0xec41dd81130216 0x1b341fa88a30f7a 0x251206ec54d03d6 0x37207acad31526)) (q (w 0x153445181130182 0x1cc2001c3410006 0x212c46440c185ee 0x3e62858a6881bb) (w 0x373a091c63713f9 0x2e8c6e241598b2e 0x5ae54d834882c3 0x7142ba8bf70e2d)))) (q (q (q (w 0x45c1f7816b1066 0x283c46d88c10726 0x334446489fd0d7a 0xe3c46180e90dce) (w 0x5ae1d488050d96 0x2afa0bdc31105b1 0x5ac4ea41f589c6 0x80e03e845c82d7)) (q (w 0xfcc0ec859d1589 0xb4e31e8ce684e7 0xb663e887731265 0xb7e25484b10b09) (w 0x2bba17cc0b30941 0x3a21c1c6a31a02 0x152455243958d62 0x339c46d88cb1352))) (q (q (w 0x3741ca88cf0c5e 0x11321d4c16b119a 0x233c1d4846d0166 0x7ac07f88c9072a) (w 0x339c46d85970a92 0x230c1ca88cf0c5e 0x5ac46686cb071e 0xbe2059c0dd1196)) (q (w 0x3a437d863508be 0xb6405840e99192 0x2c409188da8163 0x230c0b588cd0e86) (w 0x3744658a89071e 0x1b2c059880513ca 0x20c2058ca0f01d2 0x23c58540b387de))))) (q (q (q (q (w 0x3a63a0823081bb 0x2c6058863711ad 0x48e29a8023089d 0x14d20b5c07d0479) (w 0x36f43d942318222 0xb6625c88e0847b 0x301405f84c7012d 0x2b5c1e6862105d6)) (q (w 0x13fc157830e85d7 0xf444a08d3d055f 0xaba17cc20f0702 0x922157c31507a2) (w 0x1a843538b7f139e 0x245c4a7833f1e52 0x112c0fc893701f6 0xf441578443184a))) (q (q (w 0x24da1c7c8830702 0x220c17c838f050a 0xe560ec8f5e871f 0x1a3a1d4c3c70ddd) (w 0x19c427c87030c42 0x159c2bb873f0b5e 0x1b64441864d16fe 0x176c30d82fc878f)) (q (w 0x359a17ec6bf0cd6 0xfae178831915e6 0x28aa215cad70161 0x1cfa22ec50b0c4a) (w 0x2c2232c5670aee 0x16bc39f449b87a2 0x9442f144c78b4a 0x18e456444d987de)))) (q (q (q (w 0x20b4519872489df 0x13fe1bf889d15ae 0x13be00084ef17f5 0x115a290c00117f5) (w 0x3d40b581a901de 0xbec12c85210c72 0x3d6277837f0002 0x13fc290804914a5)) (q (w 0x3d6277800101ea 0x6a62b28df10931 0x258c2cb81df0f8d 0x21041208cf10352) (w 0x207c2a582ad1772 0x249c4c683270062 0x301c3d5804900ae 0x227456b8a33063a))) (q (q (w 0x191a17dcbfb06d6 0xc9e47988611ce2 0x249c4c682fb081e 0x318460380d70f56) (w 0xdac44e8ad71466 0x23cc5dc8841063a 0xbee018881f0a96 0x122a207c54b081d)) (q (w 0x2fec1c583270b3e 0x2dd41af898d0212 0x152c479831d06d6 0x9ea193c031103e) (w 0x30843d5448b95ee 0xc7406b8bfb0716 0x34aa277c8f306d6 0x98c27741fd83fa))))))) (q (q (q (q (q (q (w 0xab447983ff064e 0x93c24544ef85f6 0x96e12d87aa8917 0x7f43fb453586d6) (w 0x122c02d80630a6a 0xc440f88bd0456 0xb741738263055a 0x122e077872483fb)) (q (w 0x98c24581fd0675 0x14d20fec36b063a 0x218420789511676 0xc9c13184ef03fa) (w 0xab42a582fb07fe 0x2ee44208031103e 0x26220fec52711e6 0x7f647981fd1ca2))) (q (q (w 0x31ac245895d0675 0x98e4aa831d027a 0xd943db86290915 0x144c3648263176a) (w 0xdac18e81fd12aa 0x26bc02041fd91e6 0x2ddc1fd4263822e 0x1fdc43080a10a1a)) (q (w 0x5440ed81c700b6 0x98c4b189af02fa 0x5461f2889d022e 0x71c4b1818910c1) (w 0x258a0bec14f03be 0xcdc12080210312 0x227420283fb15ae 0x98e4aa8031103e)))) (q (q (q (w 0x218408781c71361 0x207c0a883e504c6 0x2e4c5f742638062 0x258c23f85430ae2) (w 0x5444aa82630a9a 0x35c080848b1082 0x3462131c031103e 0x144c2348b2d08be)) (q (w 0x301401782ea85f7 0x17240a987f700b6 0xf3c1f2889d135e 0x71c0878431169a) (w 0xbe018881f18b2 0xbc2a582fb12a9 0xcec56e83fb10c2 0x207c45e889d0672))) (q (q (w 0x6a2017c1fd0062 0x2d9c55342eb99e2 0x3ca417583370862 0x15344b18a4f0ae2) (w 0x144c02380550682 0x21040a889550272 0xc440f80d70202 0x7f401782630916)) (q (w 0x26bc0be42eb917a 0x4244aa82eb02fb 0x122c131884102a2 0x7f401780d70202) (w 0xf94018881f117a 0x640568020805f 0xfec2d6849512c6 0x4240878d9f10c2))))) (q (q (q (q (w 0x227406b817702fa 0x149c1f28031103e 0x26f44b140ad9552 0x2b442085750202) (w 0x2b6018881f0a4e 0x45c0a8cac70691 0xc440f80ad12aa 0x15c400c40ad87ca)) (q (w 0x258c4aa851911d6 0x207c056854d0a96 0x11a43d540ad8062 0x1a9c19080ad04c7) (w 0x22f4017869b0d4a 0x98a017c1fd055a 0x2fe2056c6a70642 0x2b612d80ad0716))) (q (q (w 0x159412dc8eb0031 0x144c2b882fb0d36 0x15344b1854b12aa 0x96a131c031103e) (w 0x844599425b8a32 0x1ccc0a680630fee 0x1b144bc8ae50eca 0xfdc13180d704b6)) (q (w 0x15c44c6810f038e 0x144c14f884110c2 0x25542ba818908fe 0x22742a6854b12c6) (w 0xc440f88bd03fa 0x3462017c0ad005e 0x5f402d80d7122a 0x43c0e383f71956)))) (q (q (q (w 0xc440f818910c2 0x26342ba8841001a 0x94434d8513149e 0x7f445e86c512f2) (w 0x5f2131c0ad005e 0x218406b810f07ee 0x5dc12d85ad196a 0x293c420898d04c6)) (q (w 0x7f4018881f0aea 0x5f6289802f015a 0x117c39a87990601 0x1b343de87bb08fe) (w 0x8406b81011082 0xc440f852712c6 0x258c01089c304c7 0x207c45e852702fa))) (q (q (w 0xbc05682ad0062 0x5f608b8ace815b 0xab40be83a712f1 0x25543c48031103e) (w 0xbe0fe802f015a 0x2b62ed861b1a35 0x15942b88b6717dd 0xbae29389bc853f)) (q (w 0x25542a5878902f9 0xbac131848a82fb 0xa7c131c9630a9a 0x207c1d3897902fa) (w 0x22f40fe82ad0062 0xc4131881e853f 0x17544e981a884c7 0x117c2b8848b11c2)))))) (q (q (q (q (q (w 0x98c44e89c30aca 0x22f4156829f17f2 0x5f418689788353 0x7f41568bf90352) (w 0x26220bec031103e 0xac20bec17d0e72 0x449d41a98cd6 0x1a641b7826484c7)) (q (w 0xac61318bfa853f 0x1ba408b84bf0b41 0x1f0c39b8717031e 0x1dac4e28a070eda) (w 0x15441f783bf0852 0x10a43b589c5140e 0x121a175c3ef077e 0x224405842fb825a))) (q (q (w 0x55e0ab881a8603 0xc3618e836f1ad5 0x11ca193c0711a1d 0x1acc058438b8eee) (w 0xf44157844a874f 0x10c639c80b0881f 0x27fa234c59910a9 0xf541ad8afd0d06)) (q (w 0x11ce359894487ab 0x165c789883507ae 0x2b443f443d7926e 0xf9442a872b195e) (w 0x45c3e5817904aa 0xf5e49b83d70b2e 0x251c23986b707a9 0x21fc45688e307ae)))) (q (q (q (w 0xf5650783771156 0xf5e1258a930d71 0x165c3b2878b0a61 0xcc41e4487822e) (w 0x18ec22f8d811526 0x28fc24389e68917 0x122c4dd88e912ce 0xca466886970d32)) (q (w 0x1a5c1eb86b5090f 0xf5431d8ce719a2 0x10c44558a0f06ee 0x12fe35a88b286ef) (w 0x1a5c34c848b06ee 0xca445583d519a2 0x1a64245851f0862 0xca41ea8cd10d2e))) (q (q (w 0xdde66984311156 0xf5649b821d1275 0x1a5c34c848b1295 0x18ec1ea8cd117b6) (w 0xddc2a488ab0d6a 0x203a1bbc4310652 0x35b434b86990916 0x22ac2188329102a)) (q (w 0x10c435a819506ee 0x1a64245881486ef 0xca466886b50d2e 0x13be26787a087ab) (w 0xf5645583d5101d 0x29c420f804b1829 0x339c4a345318a16 0x1a5c1eb45358c76))))) (q (q (q (q (w 0x18ec2a8ccd119ce 0x37b22c2c4310a6a 0x18ec5b389bb09de 0x13be69b85530a16) (w 0x2afa2c9c57111c5 0x73c47186f9089a 0x1a4424f87e100b6 0x139c270884d1602)) (q (w 0x2bfc2c98ded19e6 0x34dc507855309de 0xca421188e70a16 0x394431d85850de2) (w 0x10c41bb819507aa 0x164e35980a289df 0x397c1d5459f8ae6 0x1a5434d873b039e))) (q (q (w 0xc3c6b687650fd2 0x196421983190872 0x21543488abf07ee 0x21fc6ab8cf309ce) (w 0x154c2c88a0f0c76 0x10ce08b8d370a16 0x1b442988d8d1981 0xca42cf84331376)) (q (w 0x34dc28588ab0c76 0x10cc2bb85928867 0x73e0e7814c8867 0x2f6c219859f126d) (w 0x122c49c44338c76 0x25646b686970d32 0x13bc21983290d6a 0x10c41bb83d51156)))) (q (q (q (w 0x19621bbc585032a 0x1524243443398be 0xf5c35a89591296 0x334c4dd8cbd19ce) (w 0x15cc25f863b1ca2 0x10ec36943d79df6 0xf5c2fd8d8d083a 0x122c23943d78652)) (q (w 0xca46b686970d32 0x2c3221cc37707ae 0xddc1eb84390d66 0xdde0ca83d51156) (w 0x10c21eac5971a09 0x18c638437786ee 0x10c623d849687af 0x2c221ccd451659))) (q (q (w 0x16f42a244738d5e 0x122e1b580b0890f 0x5ac10187ad0cbd 0xdcc18a863f1a66) (w 0x37120b5c50b06ea 0x80e5e283e3073a 0x197a1cec7e31cf9 0xc7410143e3899e)) (q (w 0x34cc347862502c2 0x13be2858375087a 0x1516312847d197d 0x142c2e1867d0d21) (w 0x16a41ef858c8b0b 0x19f453684a90962 0x11dc2d484ea87bf 0x164e1ba8bfa8b1b))))))))) (q (q (q (q (q (q (q (q (w 0x10bc16783df0d1d 0x142c1ba830707fe 0x10f43f7442f8d92 0xa8c1ef45a18606) (w 0x142c1ba868f09de 0x10bc2d084490d92 0x5821efcab90d92 0x16ac5a587030d42)) (q (w 0x2a8a0b0c6c90806 0x80c12189210052 0xe741ef82cf0b26 0x4455c86c906ea) (w 0x5ac285854502c2 0xe7631885928407 0xfe41ff830f0b0a 0x5ac00881610406))) (q (q (w 0x11ca0b0c50b0a8a 0x2dea0b0c16106d6 0x152c49b420386ea 0x10be2b8820287bf) (w 0x1fca224c5650025 0x10fc69844ef88f2 0x2e345fd443f886e 0x17641008b3b087e)) (q (w 0x142c20f84e3126a 0x13bc0b58375001a 0x32fa0b5c4610892 0x80c285816b073a) (w 0x2fba0b0c161085e 0x11c1af416b8d56 0x3d423942018092 0xe740fe8472873b)))) (q (q (q (w 0x80c1ba83410d56 0xe76355881e8407 0xdd421fc6ab12a9 0x93447042038406) (w 0x112636481351686 0x4f428c85430031 0x11243c044ef8d92 0x234a224c4ef06ea)) (q (w 0x112443f85130a5e 0x5860b082030d92 0xffc18786571e99 0x80e25483f9060e) (w 0x5821ccc3990161 0x2ee40584161885e 0xffe26880b087f3 0x25544a280f5005d))) (q (q (w 0x181427f8944805f 0xbc364831d1112 0x7f44a240f586d6 0x2c4355834101ea) (w 0x7f6018881e81eb 0x258a217c23f1495 0x189410144498d56 0x80e20185010506)) (q (w 0x189403684af0cf9 0x143c34789db0932 0x245c519821516aa 0x100c32a820318da) (w 0x65c405814b0492 0x10742218b9b1832 0x31bc20782af180e 0x199c20083d118ea))))) (q (q (q (q (w 0x2c41b5831d01ea 0x153440740f582c2 0x58601484ae8297 0x25220cbca5f1299) (w 0x1b2444f4203904a 0xdae35780f48507 0x203a200c2631295 0x16e475b44d191ee)) (q (w 0x13fe6da885489df 0x251a28cc0a312c5 0x13fe407893709fe 0x1acc28c454591f6) (w 0x164e35a80b08b0b 0x2c22d0c41316dd 0x6140ce40218042 0x15e42b480128b87))) (q (q (w 0x173635888e88b93 0x160e2b785831aad 0x302a2fdc6b11201 0x164a302c83501fa) (w 0x197a2c9c6d506e2 0x3bc19e461b859e 0xaec21646298642 0x1ccc3e187710dd2)) (q (w 0x32215dc3bd0e5a 0x10e4058463787da 0x191e35a89008873 0x2b1232bc1291895) (w 0x1a0e2ce83f7039a 0x2c235fc3771011 0x160441b46c79b36 0x29420b81be8da7)))) (q (q (q (w 0x6740478ac2837f 0x1243044417837e 0xd0e08b83428c13 0x22f236dc0131e9d) (w 0x25a371c8a717e6 0x25e05f80b90586 0x172a161c0190db5 0xe1c05846db95b6)) (q (w 0x21b42ea85308dd3 0x2f6c36886970ae6 0x14c6507863d1376 0x382c1d583ad0a89) (w 0x1a545ed8e750bd2 0x305400b86d10d36 0x1cc5f480570c7a 0xddc1698a1f0836))) (q (q (w 0x1a4c14485ec8757 0x642d3855f0756 0x1a5c2858a0f08d6 0x1cc60a800d0da2) (w 0xb8c53642898c7a 0x116c2658a270d26 0x1cc60a8be90512 0x14c4285863d1376)) (q (w 0xee427f428985a6 0x28c50480b11cea 0x18f45ed82d30a62 0x114400e85a711f6) (w 0x34cc33e84cb0552 0x125c65f82911c32 0x26ec144841f17d2 0x283c285837705a6)))))) (q (q (q (q (q (w 0x2e32144c63d17b6 0x139c6608be90522 0xa2428584a909c2 0x34ca144c63d141e) (w 0xaa617182a30cbe 0x142c6608abf14da 0x289c1488c148757 0x19f2148c50b0d22)) (q (w 0x1cc48a82910552 0x2a1420f84e10ae2 0x283c298828917b6 0xa2631e82d31376) (w 0x2824058859f101d 0x190460a42919cea 0x106e16989468553 0x15942b981f51359))) (q (q (w 0x117c320850b17d2 0xb4c154841b08b2 0xe1c0778be283eb 0xe1e2b985188553) (w 0x92c15480b10d66 0x1f403987b1128e 0x7d616985c703ea 0x2a02154c3ef11a9)) (q (w 0xaa428c8b03076e 0x71447183ef022e 0x28240588d37143e 0xb4e45588fb0b8e) (w 0xa241698c57126d 0xe9a0fac1f50522 0x7746ff42899412 0xe1a169c7170523)))) (q (q (q (w 0x7d62e381f50512 0x2ca4732800d0925 0x26ec29286990ca2 0xa266a6845f0c6a) (w 0xa241d3c6b31435 0xa2629388ad10ce 0x2c220dc17b19c9 0x34fc24443cf879e)) (q (w 0x1aec289852e89c3 0x14c62f380b089ff 0x200a2a2cd170161 0x157e06b8a1b0082) (w 0x2c22f4c6ab14c5 0x17a44574641980e 0x1a4e1878c5a8bd3 0x195a37cc5c11df9))) (q (q (w 0x3b841a8465788ee 0x4ce099853c86a3 0xe5237dc4771245 0x189444d43958b3a) (w 0x3cf43c683508e0b 0x368445f43518bd2 0x1c3e08080b08bd3 0x229c37386e30772)) (q (w 0x19cc4d286fe8e27 0x1c5e35988bc8e2b 0x42458783711401 0x53c5758849114a) (w 0x1cbc3cc8e670082 0xddc453876f0ee2 0x2baa020c8af0a92 0xaec514879d0b2a))))) (q (q (q (q (w 0xf9c2af8d350e6a 0xb5442288a5022e 0x104214842d07ca 0x200c4148ebb0a92) (w 0x1c4c50d81011a4a 0x229c45b88a901ae 0xaee05888af06ee 0x1524575857f1051)) (q (w 0x1af40ae42d5915e 0xddc0848117114a 0x26a452c812282bb 0xb543ce87950e6a) (w 0xaec0ae8d35116e 0x26ec45a80b10976 0x15241bb88a703d6 0xf943804123915e))) (q (q (w 0x229c37188910852 0x7ac2bf86b706ee 0x16445878377114e 0x22f425d82bb0246) (w 0x2f3216accd30162 0x5fc1f28d1f056a 0x22942bf88290dc6 0x1adc3a682d506e2)) (q (w 0x48c2c88b0f0b2a 0x7ac2a4815d1a6a 0x229c43388b71152 0xaec05888af06ee) (w 0x48e45e84bb19a6 0x48c0bfc5e71005 0x5fc05841238162 0x364227853282ff)))) (q (q (q (w 0x34d425d88b71052 0x229c0f589bb116a 0x334c457854906ee 0x5740a780230afe) (w 0x1cbc0bf81eb0a92 0x48c3b5876f1352 0x229c45e80b10576 0x334c45784bb06ee)) (q (w 0x48e35888b28047 0x22b445e86b30045 0x5fe1d388bc8047 0x212404483f31891) (w 0x367c2c887830b6e 0x1aec1bb88a710a2 0x167462442d58a26 0x2c2044c08907e6))) (q (q (w 0x4ec69288a50552 0x42404488490272 0x1c4c45381eb05aa 0x8c40185e906ee) (w 0x22645e817f115a 0x3bb209cc70d0161 0x22bc2a488a703d6 0x2c6a154c37701ae)) (q (w 0x2c4020842907ca 0xddc38988a703d6 0x21242b688290d6e 0x1acc06b88ad0552) (w 0x70c15c818285ab 0x2a4020842907ca 0x40469280ef1052 0x1e0c2e086b30162))))))) (q (q (q (q (q (q (w 0x7ac154884905aa 0x35c4568713114e 0xaea020c6b706ee 0x1acc0c785d1097a) (w 0x22bc2a488a703d6 0xddc06b88ad0e26 0x1cd43ce872d0e6e 0x1acc05881011052)) (q (w 0x11d438640a9915a 0x22fc58786b30162 0x42408b8041114a 0x22bc2a480a9029e) (w 0xddc45381eb01ae 0x22f40bf88030112 0x270c09140238046 0x10601188bd115a))) (q (q (w 0x330a044c3210161 0x1b2c4f28289160a 0x200a054c8ad0162 0x17a2054c0a917ca) (w 0x2a41bb88a70f9e 0x36fc2f440a99092 0x58c55b8cfc8203 0x1b2c38b80b113ca)) (q (w 0x8c02088af0152 0x7b43ee81c5117a 0xddc45381eb1006 0x36845878d048153) (w 0x5fe457854902ba 0x5fc40189e5141d 0x2a435986cb0162 0x8e45e80230082)))) (q (q (q (w 0x3bca020c4151635 0x10745f540a987a2 0x3bca0c7c87f02ff 0x71c40781c385f2) (w 0x21fc0e141c790fe 0x1bd432581f28387 0x1c644e2894707ca 0x1ef43d98881195e)) (q (w 0x45c0ed86cd0fd2 0x21540e1880f0a96 0x372431641c3838e 0x70c0cb83a5101e) (w 0x2a429381c710aa 0x70e128834a8153 0x1abc5f582370161 0x37bc40741c790fe))) (q (q (w 0x251a11bc99107be 0x2c451b8e8908de 0x149c11b887f0d5e 0x22b4128823c846f) (w 0x2a453080b11d12 0x1ef439a887f1606 0x1b343d982550406 0x152c0bc88550a4e)) (q (w 0x17e411e40a9927a 0x271405488fb0efa 0x152c36681f30f66 0xf2c23940a9927a) (w 0x80c45c8e09004a 0x23ea0f9c5271b7e 0x184c20081f3046e 0x149c49e80a90bc2))))) (q (q (q (q (w 0xe9410140a990fe 0x21fc1e8817e83e7 0x10e0a480a90086 0x1d943c58b5303e5) (w 0x10c47d83ef0692 0x10e05481170a4e 0x355a054c3810161 0x28458441f38af2)) (q (w 0x13ea11bc8350c0a 0x1a2c058423d8a0e 0xa2609685dc84ab 0xa5e14b83330535) (w 0x2c2154cae70ef5 0x8fc05842b987b2 0x8ce11980b0847f 0x2c215dc3890161))) (q (q (w 0xcec05842d5866e 0xc864c980b085f3 0x2c219bc9950161 0xdc405843398672) (w 0xd261e680b08677 0x2c207dc0fb0161 0xcfc058433d867a 0xd2e4e380b0867f)) (q (w 0x4121b8c9970161 0x3f405841058652 0x3ae07580b081fb 0x2c2073c0e70161) (w 0x3dc05840ef81de 0x40e08180b081ef 0x2c2199c3330161 0xe14058437f86fe)))) (q (q (q (w 0x8e611c80b08703 0x2c21b6c36d0161 0xc74058436f86de 0xcb619680b0863b) (w 0x2c218fc31f0161 0xf2c05843858792 0x8ee11d80b08713 0x2c2120c2410161)) (q (w 0x274405842438486 0xe4e1948392874b 0x2c2122c3290489 0xf740584335866a) (w 0xf261ed80b0874f 0x2c21e5ca4d0161 0x2b7c05843cd95aa 0xf6656c80b087a3))) (q (q (w 0x2c21edcbb50161 0x2f3c05843dd96f2 0x10765c180b087cf 0x2c2227cb890161) (w 0x2b7405842c5858a 0x11ce59580b088df 0x2c223acaa10161 0x2e9c05844bb9766)) (q (w 0x13ee5af80b0897b 0x2c2299cba10161 0x2e1c058455f970a 0x174660b80b08b2b) (w 0x2c22eec87d0161 0x31bc05845e19232 0x17e664c80b08bcf 0x2c2325cc190161)))))) (q (q (q (q (q (w 0x338c058468b939e 0x1c3661b80b08e03 0x2c2389cd070161 0x3144058422d845a) (w 0x1c9667c80b08e2f 0x2c2220c4410161 0x158c058472d953e 0x19603280b08ac7)) (q (w 0x2c2397c8690161 0x35ac05847319bb6 0x1ce648d80b08e67 0x2bba3a0cda70161) (w 0x328405847438652 0x1d3e6ac80b08e9b 0x2c2296c52d0161 0x2adc0584285850a))) (q (q (w 0x1d9e53d80b08eab 0x2c23bbcc9b0161 0x310405844cd899a 0x1e0647780b08efb) (w 0x2c23c1cc8f0161 0x349c05844d389a6 0x1e864af80b08f13 0x2c23d6c9070161)) (q (w 0x29ac05847c39bba 0x1ede3db80b08f8f 0x2c23e5cbab0161 0x378405847cf99c2) (w 0x1f8670b80b08fbb 0x2c23f1cac30161 0x28c405847ef955a 0x201665c80b08fe7)))) (q (q (q (w 0x2c2404ca3b0161 0x284c058481b9bce 0x20c651b80b0905b 0x2c2079c0f30161) (w 0xca46c64833944a 0x212e74680b0908b 0x2c2426ce350161 0x397405848519346)) (q (w 0xb6194802c90cf 0x2c23c3c7870161 0x87c05848699d0a 0xb6e19482da843f) (w 0x2c2436ce890161 0x46c05846498c92 0xa0614080b08237 0x2c23cbc7970161))) (q (q (w 0xca441e48719b72 0x21f66af80b0907b 0x2c2444c94f0161 0x34640584891924a) (w 0x227e4c380b09137 0x2c2451ca330161 0x99405848ab924e 0x33e06780b084cb)) (q (w 0x2c2176c32905d9 0xca415b41b7836e 0x32e06580b0856f 0x2c2460ca450161) (w 0xc4058409f813e 0xe0e19483828063 0x2c2461cc290161 0xc3405840bb8176))))) (q (q (q (q (w 0x7f60fe80b0861b 0x2c2207c40f0161 0xbc058438f871e 0xa7e14f80b0805f) (w 0x2c2314c6290161 0x55c058442f885e 0x181630280b082af 0x124a157c2af0161)) (q (w 0x5f405843298652 0x2b605680b082fb 0x2c220bc4170161 0x8dc058415d82ba) (w 0x2c614b80b0846f 0xa5e4a189bb1279 0x1efa17ec2fd1299 0x202410f44939a26))) (q (q (w 0xc7c1c2833c843f 0x6062ac8180870b 0x105e20b81bf07b1 0x172a464c2511519) (w 0x3b8a465c7350f3a 0x232c28e40d981b2 0x3662a480d91256 0x27147188b2f10bd)) (q (w 0x232e35989888a3b 0x1f12466cccf1a45 0xb642a048cf8d5a 0x14bc12d813f049a) (w 0xb6635788ca84b7 0x262406389c318d1 0x7427f85430ae6 0x381227fc5710aca)))) (q (q (q (w 0x176421d889b062a 0x15cc5fd84fe8877 0x742a180c71386 0x58227fc5710aca) (w 0x586291849913a6 0x15cc4bc86ab12ed 0x150628988a119a6 0x226c19e843b072d)) (q (w 0x142c4b8824b0d6a 0x22ec1fb862a8877 0x2fec478896d10be 0x2fec40e443b8876) (w 0x127c2c6867f0876 0x11c026816117d2 0x15cc09f8017001a 0x1f94669850b09fe))) (q (q (w 0x11dc2d485430f1a 0x144c29786c90d36 0x2734257413f8a82 0x58623b851302c2) (w 0x6240b08573111d 0x13fc28585a9027e 0x4fc0c481611132 0x16a4669850b09fe)) (q (w 0x222c358889c827f 0x1984516804d02c2 0x142c27f8573027e 0x1e3423b85a90a86) (w 0x12142518160809b 0x13fc2d4804d0292 0x5ac303404d8a16 0x15942b88cd3009a)))))))) (q (q (q (q (q (q (q (w 0x15dc470404d8ae6 0x10c5bd413f8ace 0x10c4a24161926e 0x62615d8a0e82d7) (w 0x39d477d88451ad9 0x6264a181891286 0x10ee07b8381067d 0x63a0f9c56903e5)) (q (w 0x33c04a418f8936 0x814105834905a2 0x118c43e80390b2a 0x2a4121877700f6) (w 0x1b7c2da86fc819f 0x22412d42d18d82 0xbe212dc69b0d4e 0x2d9c25344638d36))) (q (q (w 0x193c31885ea894f 0xc5463b445b88b6 0x3261db80c889ff 0x149401982cb0489) (w 0x1a5c34c8e6b0bd6 0xedc36989548a83 0x150436843b78772 0x24dc31a845f0a83)) (q (w 0x13d423d844c8c57 0x17ac3df84cf0032 0x38c35185150486 0x117c44f86351b02) (w 0x39ac36840e3926e 0x18d40718d630666 0x17ca071c93708be 0x3602226c6390476)))) (q (q (q (w 0x3ec267c3390d4e 0x19fe47e80a90c9f 0x2cdc02a8c790aa9 0x36043df865102ca) (w 0x126c22f8d4d019e 0x3ec054867f079e 0x188a067c8fd1106 0xddc47e46238c62)) (q (w 0x39d429889368cff 0x254a28fc9530a3e 0xfbc2f146d386ee 0x358c31582ba8eef) (w 0x254c73a89530a3e 0x185c17e83c48a3f 0x360217ec8af0d96 0x18ae07d83c59186))) (q (q (w 0x18ac1218d4d0925 0x1f7c2aa449381f6 0x185c4a6845f14e6 0xbdc3b7874704fe) (w 0x16c4a487eb12d2 0x5940fd81ef03ee 0x147c06780fb02c6 0x90c4e4864f075a)) (q (w 0x3ec1e288570456 0x8ec2ca858e84ff 0x9fe07d827f115e 0x4246818a0d11c9) (w 0x90c3df43c582ca 0x1a643288837078a 0xcb46a68d810332 0x3ec44183ad0c56))))) (q (q (q (q (w 0x133c13f8493019e 0x2fec067c93701f6 0x9fe28f80a9071e 0xcb628f88fd0d5e) (w 0x23f43578831087d 0x1a443188c38871f 0x15342858948878b 0x1cd448144939022)) (q (w 0x16e42e788570f3a 0x14043f5873f03d2 0x311c2c884ed0a1e 0x252428284c6899f) (w 0x542263c703099e 0x1024203834305fa 0x239424984c707ca 0x25220a8c8af1022))) (q (q (w 0x15344a58955078e 0x1b34203c6ad0d56 0x25341f587490f72 0x220c181879f05fa) (w 0x2042181c8af11ca 0x5441e243eb880e 0x3a20a8c8110606 0x20dc3f586f300c6)) (q (w 0x111c62d8881038a 0x102443c86af0856 0x42c39a874b14b6 0x1ef43d983430226) (w 0xbf412886cd1522 0x19843358673129a 0x22bc18183eb02a2 0x244c44188e5071e)))) (q (q (q (w 0x3a6196881111fa 0x100c33586af0ef9 0x2bf421f410b8d86 0x42e36184030216) (w 0xa8c3398bcb087d 0x42e07488fd0216 0x42c27f86af0fb9 0x23f444180e90d86)) (q (w 0x254a074c8fd0da6 0x1944488410b9872 0x162a089cd4d10ea 0x13d416141518986) (w 0x353428a81130986 0xbf627b8c2a8227 0x114a003c61f000d 0xc0e250849700e2))) (q (q (w 0x115c24e80851079 0x353443a84530f8a 0x44c482845f083a 0x39d42a0432d8c62) (w 0x117c3188113083a 0xcb400c856b1196 0xc0c27a84c3083a 0x353408989050c62)) (q (w 0x75a181c87508be 0xc0a196c1c509c2 0x117c089841d0d5e 0x3b6432682868227) (w 0x27ac16c42878b16 0xc0e3188a93051a 0x254a1a1ccd11195 0x1abc1a1438f8da2)))))) (q (q (q (q (q (w 0xa404383030d2e 0xa1c28a856b1b02 0x130c285850f09ea 0x44c22f849d092e) (w 0x15ac14343038c62 0xd0e3c686310afa 0x2d62ec80b50d21 0x1f401483831b01)) (q (w 0xa2c122402988be 0x18c45ed88ca8517 0xd0e357804d0686 0x39945ff828b0d19) (w 0xb4616803309c6 0x15ac539864d1e0e 0xc0c318845f05b2 0x1abc4a98113103a))) (q (q (w 0x3424465402d8686 0xb6357845f005a 0x18c422f81f50a81 0xcc52e88c48067) (w 0x3994244849109c6 0xc0c1a1802d1376 0x162a016c63108be 0x1a8c039845b122a)) (q (w 0xbb46c08a730652 0x117c016800d056e 0xf2016c6310226 0xb0c3a1845509ea) (w 0x18c422f88750a2e 0x6427a84308067 0x283c35787c4807b 0x2a4c2878087051a)))) (q (q (q (w 0x114c22b849d092e 0x21d40198d8101da 0x15fc2b6803d0226 0xce22f8631005a) (w 0x15b401980290c45 0xa6318845f005a 0xb0c01e884b095d 0x15fc6c0856d0d46)) (q (w 0x227c31888750e1e 0xa1a016c45f0052 0x12ac25784970a16 0x227c318887508a6) (w 0xce016845f0052 0xf601e850101a9 0x3b642586a30d15 0x3b422f803d0065))) (q (q (w 0xab2019c6310052 0xa1e2a68ddf0d56 0x86c27083790892 0x86c355802e8437) (w 0x1524772421b873a 0x25dc4b088bb11e2 0x86c1c7883f103a 0x1594258802d0226)) (q (w 0x13b42ac80d70ad6 0x2d542ed80d50a1e 0x1a946c085f30666 0x3b425a869702ee) (w 0x154c44f88750c62 0xcc28a845f0052 0xa1e19682868437 0x22c476281db07ad))))) (q (q (q (q (w 0x76e14388390fda 0x76c143c54b0925 0x2bea0edc4ed073a 0x25844c5854903be) (w 0x76c1c7883f103a 0x44c10d86810dfa 0x15ac2b284b1005a 0x155c2ac8d8101ae)) (q (w 0x5dc2ed80d50a1e 0x18c407684b50d2e 0xa42a9889f10ea 0x11b4019851508be) (w 0x113434380b083b7 0x1b44025805703b6 0x3b425a80d50d2e 0x14546c0889f10ea))) (q (q (w 0x117c31880290066 0x31fc0eb87ec80af 0x3b12058c1c50376 0x55463887351966) (w 0xe74058828703af 0x2b842e941db89da 0x25843fa85490162 0x76c1c787f1103a)) (q (w 0x16c0398047008a 0x5dc3688057093a 0xb408986970bb6 0x360406b856b0aca) (w 0x13b428a85590aa6 0xcc25a80d50a1e 0xa444f887501da 0x2b8a022c45f0c62)))) (q (q (q (w 0x15e40e80630a92 0x2c623f89d30939 0x22ec4a981df00ad 0x20fc40e89610fea) (w 0xab447688bc80af 0x5f40fe890b0fee 0x5f611585470d56 0x1e2408609000d)) (q (w 0x76e0e2844b15cd 0x22bc3f5806303ad 0xa1c22481db02fa 0x2c402b8007073a) (w 0xcd43438681141e 0x2a4c2f5823b0666 0x354276850f008a 0x12d46c080d70aa6))) (q (q (w 0xcc2b285150ad6 0xa444f802d01da 0x18c4089845f10ea 0xa630b81c2800f) (w 0x11d2016ca510dfd 0x1b417e40339d52 0x15e4d48db0808b 0x3272058c23f0679)) (q (w 0x22ea076c74f011a 0x22920bec35119a6 0x1acc0c5887105d6 0x229c45488b70e6e) (w 0x27ec11a418b86ee 0x229c0c5876d0852 0x22ec37885c706ee 0xb4c452418b86a2))))))) (q (w 0x35c06f815d10e2 0x7ec0ff88030316 0x13e441485d9038a 0x229c197857509aa) (w 0x22ec0be88af06ee 0x6fc19f06a2 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,139102516093015),(1,2576165633193640785307732891901977),(2,130857387729111),(3,1876181),(4,1148541613997547665),(5,1008928926440472734),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(16,8412152194057900466201),(17,1135044006570106920),(18,139103590383803),(19,1026900988382969977),(20,36573806468986316358230041),(22,77078245480485827162505378),(23,76170222711481077169332276),(24,138548733771828),(25,626468995061985794956127911988),(30,127557980160135),(32,1148553159608033439),(33,76472380082136227118506009),(34,113812608000135),(38,15101255893),(40,8523251546600273862791),(43,15237582615368985927702),(44,7932847631706153353351),(46,84628054391816724827807751),(50,136903627317300),(51,125354527105048),(68,12013690932),(69,139646433239129),(75,515044717463179285298995593348),(77,389300641935232441916208542080267184160785),(78,11437553330685716389913),(79,7932928714642998607924),(81,138555177050236),(84,106115288473652),(85,2150098845719558013830939430526982),(86,127008962355252),(88,6936777507566152359988),(89,96718751479049958212427805),(90,71939646569752613035843721),(93,7859141721853539688500),(96,17281748958193625693593963363058196488),(98,1860096054491144230),(100,19647332212729982784610326),(101,127008962437172),(103,8449572657244570042420),(104,11806208975237504278545),(105,16644735101),(106,127557309071495),(108,65967969625543085155113206585120497689),(110,7674624745370176069774),(111,4564091870580567270860124842328104),(113,1121522215658635316),(114,76473118249173589580570769),(115,84122639949876),(116,140202094542912),(117,86321663205428),(118,5172527005074839474195088094044212),(119,117107988783156),(120,828750302903738501),(121,55617007907890002828402740),(122,106115153993780),(123,84122639835188),(124,140202833338521),(125,117108257234996),(126,86321663090740),(127,1855536379099545632),(128,5050735970295884738611137978105881),(129,117107988668468),(130,5756068780064155664437),(133,136354744418390),(137,15369674905),(138,7181353014),(141,1139503625396551732),(142,212945636025492529259076435972),(145,125355600879656),(153,999917328065093779),(156,1121500773102043188),(159,1139534415212896418),(161,77078282306397989200248994),(162,954848893111279751),(163,569519520464782982939780833430),(165,954846692007223385),(168,1135030266031120540),(171,64382088985431893978685492),(172,4685909891719199383577),(176,7896161296495799623705),(181,64077754471082948571881497),(183,14905446628855839596585),(184,981893583572369541),(185,67102393593621030745907342),(186,557121078272726585324201902213),(187,1108007568553951367),(188,572005537026596895),(189,102266460979345),(190,118211795550248),(191,9335007370533525536889),(192,102265185861787),(194,102265185853586),(196,139102449246328),(198,968361891083747463),(199,1139527266910281780),(200,7563957791726800871560),(202,16711688345),(203,1139537163924217958),(208,1108009767845380243),(210,5172583969358076896419974768468118),(212,1148544913472151711),(219,959348643239198744),(222,5829873724570430832665),(223,77077212143019243320066193),(227,139102449574009),(228,6383334645262242160775),(231,84625951183758698876117000),(237,56826302716425999160188953),(241,14631444613),(249,123709286891677),(250,16711950505),(254,138546787024920),(256,855785096552194183),(257,1139533865389334624),(267,7121127828872801714200),(270,16711983319),(271,631419242253896213419093295156),(272,548888),(274,8523224525002509590663),(275,10939998310),(278,5152348602382944499068770406547508),(279,702640713217089569),(280,103366625961301252495368217),(281,95119098552372),(283,35228761065305015953225515453150298140),(284,92919806599220),(285,125905424130100),(286,1013429777154580625),(288,125905692565556),(289,125905155432500),(290,774711505958502453),(291,11806208974138932191257),(292,1026915284316102788),(293,17047003262),(294,1108009218089869462),(297,89464348038143194538647559),(298,7859182273493183176756),(301,557138004968316745645319979060),(305,1139536058171293783),(306,74356022284786945529905204),(307,8264852992934283845665),(308,819750800968704134),(309,1035927981531660455),(310,1035923583082487942),(311,1035927981531652230),(313,572010484896112671),(315,11806488200064071442464),(319,963876433397727284),(320,6235706646177697013812),(321,9335020892327188381855),(322,8265100717856723771444),(324,1040449725718012039),(327,139654620758117),(328,702640711069343769),(331,14228062310),(335,63777921358638847949439028),(336,1769972931565568044),(339,440756830163169145189180882972),(340,3894608917767221163051048939733012),(343,9334921797192064974900),(344,125352446558295),(345,102266259734690),(348,103915459944500),(349,136901614051380),(350,77078097798422106008182941),(354,1139511872674177076),(356,127008962781399),(360,140203706245335),(362,846777896962129972),(365,9334737104521325355032),(367,138553499222223),(375,477901681466873220910678270105),(380,828760198978109492),(381,1040449725516685447),(384,77078282130749906077515828),(387,869299743725289634),(388,9113547359708362563741),(390,959367336950964276),(391,106115355779234),(393,38386973837479376276873241),(398,12282388532),(399,12550823988),(400,828757449729155124),(403,828750303037956231),(408,1139528366354800704),(411,9076653869361651695668),(412,846777896961998900),(413,136901614297140),(414,846774597487591476),(415,846777896022474804),(418,19647332212727234408218646),(420,106115557072948),(421,56825417196149820548546612),(424,117109263638568),(429,9408979023550479835298),(430,711647910324084761),(431,855785096552431766),(435,240188780625111979652970348552),(437,12953510009),(438,101717107875892),(439,101717107744820),(440,6936804526965497307188),(442,139103321989303),(443,2040001),(447,106115288604724),(448,101716168220724),(450,842263300809064500),(451,1121520016568582240),(452,139100906020916),(453,1824005133320118278),(457,7084382990302365024309),(458,13909417042061898031135),(460,9408839382824301903924),(461,8523125425466923597956),(462,138548666638360),(464,127557644689544),(465,981889732597473426),(466,138003004563508),(467,139100905775156),(468,76473782525626025237815458),(469,628949710843934104761715556556),(475,7896165777551680577589),(480,3837386676580274069545),(481,139104864895072),(483,9408979014206778687574),(484,139100905906228),(485,9334881264244320534580),(486,846777897297674292),(487,106115556941876),(488,1121499673590530100),(489,684615319523917848),(490,4685909892270431404054),(492,851275997957562420),(493,1148524020133707828),(494,846777894210412596),(495,963886876610732057),(496,9408974489714014150812),(497,138554371768492),(499,1148518520964980788),(506,314473343821889584590508974105),(508,959372835784204340),(509,869299742987010207),(510,1148524020670759074),(511,9335178503470135394356),(512,1139536064412590180),(519,9334921797191058325556),(523,42373645461717139747662525823989194804),(524,864796144030818462),(525,62871005538427247334113413),(526,959382182505422900),(527,1035950524204638342),(530,215421214167891416913954471967),(531,29319661151891647279530009),(533,869298643609600052),(535,7121289984299857125428),(537,572010482681241625),(540,64987621964039613358063668),(541,6936736970222039244852),(544,9408708773485896532020),(546,7121289991448763343008),(548,138553498476640),(551,968391031027605556),(552,887298196832829572),(553,896305396087570564),(554,950348591616016516),(555,124804368744580),(557,15369781453),(558,1148544913673560226),(561,1112490274037334068),(562,1139534415145844822),(563,1013428127551463569),(564,954849988931477591),(565,1026937276964839556),(567,828760199582089268),(568,7647042894575060158912772199399479),(569,623979815286658157105034461236),(570,1139514621251829812),(578,999917328669024391),(579,7933045821429597528223),(580,1035945575865442438),(581,106115288719412),(583,127008962699471),(586,1108005919286091926),(589,139101174472756),(593,1335320),(594,4685936917165254303785),(595,9335169517714108842104),(597,923326993851793540),(599,932334193106534532),(601,9408974512256620175567),(602,986377388634980484),(603,139102583545977),(604,119860593524899),(605,77075810226505035684167732),(606,9076626847213594787892),(607,125355600289832),(608,1108003719121936531),(610,130857454641328),(614,959367337286344756),(616,136903426236440),(617,1031424930250530868),(619,1148555359436914878),(620,38387453524891682856165417),(623,1144041864137384101),(626,67103020796430335752749201),(631,77077101530108795473338518),(637,6789203547829985910836),(638,1044949475913834641),(641,1062963875161890992),(652,138555176222816),(654,8377249239881553192331087629180993),(655,117658012811350),(656,125358620745815),(662,9187523500929902125108),(663,1108009217821393103),(664,1121513416479154228),(665,8449437545956878884916),(666,16711843966),(667,1540340480276619286),(668,127557308375089),(670,122060220711062),(673,123709488226454),(674,7859159753296023068724),(680,1121523864859295797),(685,628947897159989211547749826710),(686,9076816020391130185906),(687,1022420481855488052),(688,15369609380),(689,968358592548855860),(705,139102449680541),(706,138555175993397),(708,138553499222172),(710,8781663607213365256334),(713,1121531562716225637),(714,1022418281489924148),(717,1720444883556900943),(719,136904298897461),(720,9408879910273146044591),(735,127008492937429),(737,465521675725584822268471689356),(740,123708883837061),(742,125356540403766),(744,968361341596360756),(750,824251650474549300),(752,68915560921586090655162420),(753,4685968447862754230310),(755,1139516820878950452),(756,136900472979496),(760,1335417),(764,140204712501300),(765,125357211492416),(768,9335065929423644672132),(770,954845043611828252),(771,1117016416941883512),(773,139102516789344),(774,824242854582845526),(781,1135037413527748797),(782,1139538264443338916),(784,105016045478050),(788,959370085729984564),(790,16980385998),(795,2398346975798601441302),(800,846777896961876020),(801,1139534415212847257),(802,76472860107361394691244225),(803,125357210992693),(804,7859195787042723405876),(805,7121289989798958981172),(811,118211392823449),(812,1396185707164459033),(814,1013428127954034847),(815,1135037413527748780),(817,959367336615452819),(818,2941239),(819,1139516820946182196),(820,1648386740299874350),(830,1144045712428351662),(831,136903559659584),(833,4685909892268283912221),(834,1144037465621373086),(837,117112082309172),(841,77076142290424057174417565),(852,8301967182756440096913),(860,139653278580789),(863,136899398729752),(867,9187325323304106098740),(871,117111814070405),(877,38387453493361539205808160),(878,6715326495144419672197),(881,9298023796647515365416),(882,7932955736241568268447),(884,136901614182452),(892,77076658808251026444042385),(893,968387732492722311),(896,64382089098034530724585524),(897,140203706269886),(898,140203236532400),(900,7932987261437885997188),(901,13208337187766832390185),(902,959348643239198748),(903,117108525670452),(904,1823994134176776196),(905,77078356160925530475216948),(906,9408965512754483560623),(907,4624854908890749959165362425724980),(908,3547447),(909,227052842434582),(910,1117009262330716185),(911,4685909891719199383590),(912,11806208965891655467037),(913,106390158144070976665034777),(914,828750302635139124),(915,140202833731774),(916,31133566412661804285370376),(918,8449437548707335872564),(919,84122639843380),(920,70124486700667223738982452),(921,7859141735599247138868),(922,3547417),(924,68915560921577844452261940),(925,3514655),(926,3547423),(927,981902380337037398),(928,959351393092788276),(933,3547433),(934,118211795263540),(935,77075551877505264414498868),(936,1783483730447679532),(937,1819512527466643500),(938,6789122479187865673780),(939,1176501089039917271056484411686916),(940,122060220711091),(942,3416373),(943,84628386433217748785111057),(944,14130777965446639697951),(947,7859209280796557885492),(948,67704494910301063121977368),(953,3547457),(954,3252569),(955,38387453524891682856165414),(956,3579060197555785949209),(957,36573843362444225194147860),(959,74357129229031411410845828),(960,1112492474402897972),(961,9076622339214444511284),(962,1860038329056813078),(963,9408979014205905846324),(964,9076653868810956357684),(965,3514711),(967,1026900988382969956),(968,53199193175658590463164552),(969,954852191243387012),(971,55617155432282649463857204),(972,3514721),(973,864771401797632064),(976,626473526762809309505466318900),(977,3481959),(980,140203303493808),(981,1134987379439861884),(982,1139511321576022068),(983,123709957988512),(984,1143994578694602878),(986,4685896368825488080928),(987,76775866172376164510892084),(991,963850593599782998),(992,819735405523927094),(993,631417429234187241342173872180),(994,1116972980930379896),(995,9408663727593414115380),(996,4990042272347147856988088550359193),(997,8523251547150365147188),(998,1062977069301235887),(999,631425892784817685623443980340),(1004,16712007863),(1005,657604719426961424),(1007,15504023757),(1008,5608481308422950846488),(1009,77075441242078467832651828),(1011,140204712845519),(1015,475426708082676179631124676660),(1016,9150242661430939549736),(1017,846777895552704564),(1023,549700692145365843257385468049),(1026,1031427681043161140),(1028,631407152995700067127346233396),(1029,15302434965),(1030,684627416702812184),(1036,11806208974137992618001),(1037,47153752236140336288874524),(1042,1139533859148005463),(1045,55616491349509744580001820),(1046,1112492474402766900),(1049,136904768167988),(1058,9335174033409303707701),(1061,1044961022799028276),(1062,1139536614974103604),(1064,7859182273494391136308),(1065,711649014467035166),(1070,1044941228771451043),(1074,127008022667411),(1075,9335165016312028405812),(1076,869299194304995380),(1077,1139516819536814132),(1078,9334921788944721109044),(1080,16711606324),(1082,15369674915),(1083,1035908187637710950),(1084,13208364209366676987945),(1085,116558031536260),(1086,7121289979352054923316),(1088,1148524020469325969),(1090,1148544913740587177),(1092,7859159753297231028276),(1094,139103724937380),(1096,9408663729242681434164),(1097,140204712960188),(1098,1008886589873487968),(1099,139103590449315),(1103,117111142899764),(1105,959370087072161844),(1109,1148524020133584948),(1116,139103590686896),(1120,609124836751513567388557918260),(1122,138553499181212),(1123,1013428127618572447),(1124,38387195094810625283792928),(1126,74356870965632472479989895),(1127,1116972980930379877),(1128,1040453574143418566),(1135,1004416529646256264),(1136,981902929958592674),(1147,16711606425),(1148,4422080338314117699579800034803847),(1154,117112082473093),(1166,1117012568181407864),(1174,1108003719927292039),(1176,106391228194838840334802975),(1177,96718751479049957876768785),(1205,11437553339481809412137),(1210,140203236532443),(1215,1148539963052490914),(1217,13909417045358889328681),(1218,6936696433976968110220),(1224,1008923978503233625),(1228,1720444882482815007),(1229,6383316631413488566420),(1230,118211392823431),(1232,1148522920622260345),(1236,3383639),(1237,3383607),(1240,26598655675502555197259796),(1241,1720444883153903647),(1243,4685909887870237409311),(1244,140203706269907),(1245,2040039),(1248,1396163717401862175),(1250,3383679),(1257,122060220211335),(1259,130306355986532),(1260,4219246330294658315468693994274948),(1261,1139538263033618577),(1262,9150310206077084893214),(1268,257522661258232982507327135769),(1269,16711614633),(1270,9408668240540568117398),(1272,139103590695108),(1273,1139547059461750812),(1275,11806488200064608370720),(1276,29319919509893120245760032),(1277,2039991),(1281,8523364153084907806882),(1282,122060220391559),(1283,1720444882952658999),(1285,1139547607807819828),(1287,2039992),(1288,84122639171612),(1290,1135012671898640540),(1291,954863736585379972),(1292,7895909108658213396501),(1294,1044960472104304838),(1295,16711606441),(1296,1116976830227611700),(1297,139104060145843),(1299,9298230997419579539653),(1302,8781663611061588770958),(1303,16711614647),(1308,968383332164452484),(1310,125359358738485),(1312,69824827285535),(1315,86321931657268),(1316,105015844151461),(1320,1148522920622260386),(1322,38387453349227657217417241),(1325,3383655),(1326,1139541563179573456),(1327,1139537157682937943),(1331,17114800312),(1338,2109588495873503591856173706559505),(1342,139103322144796),(1343,869295894495019144),(1347,1121512867863363608),(1348,1121498015665127448),(1349,140203236311206),(1350,4685765761687045324832),(1351,257511175503508768520681955336),(1354,9076816018191838306482),(1355,711652310518341665),(1356,4686017978110256078873),(1358,572008833883758630),(1365,1148541615004549255),(1367,15503843494),(1368,138555109965948),(1370,572008834085085222),(1374,28413003779752413337411615),(1375,9298230997419579539660),(1376,77078356169961868734480504),(1378,4685909895569033642016),(1381,869298094524981415),(1382,9298230997419579277484),(1394,93695551328666361425813529),(1397,12986944728738331598873),(1400,1585389670891192352),(1402,11806479192865823260701),(1409,16980385820),(1411,959381083127947397),(1416,9224480046622218576019),(1417,63475357754257671850197139),(1418,1720444884026400827),(1427,1049456374747553926),(1430,118211795779732),(1431,1720444882482896927),(1432,113260906135695),(1434,7822122132367738052740),(1437,963857191877664901),(1440,1013429776952729733),(1441,118210789040275),(1442,9150553435095270719608),(1443,13208332683068297371689),(1449,12618144956902162227225),(1450,609126650177158998776142250116),(1453,102265051635858),(1454,828754151395762311),(1456,4685909879624235745311),(1457,1144031963700273247),(1458,1013428127618302111),(1459,123709488226464),(1461,71937838568131166416920721),(1469,16913170553),(1470,628947897160025245293376422038),(1471,139105000005820),(1477,9408965512751396298927),(1478,130857253478576),(1479,1860056469454905366),(1480,140204712976577),(1482,74355727132375417770549383),(1495,8744801651410431770822),(1499,8781650092015765151889),(1502,127008693616775),(1503,6494006103054195196039),(1513,1130533264211607716),(1514,77078097798411661318832287),(1515,1720444882482872351),(1516,125355601207437),(1517,16712007895),(1518,136904768676024),(1519,11437373174605322436639),(1520,1724914395572043808),(1523,7859182271293958594710),(1525,15302557817),(1528,1144014365272825887),(1533,16913301625),(1537,4361173682034490242070852326752391),(1540,1148557009710989502),(1543,1148557009912447198),(1546,127558449922184),(1551,1008926177124515936),(1555,1026918033095172228),(1557,936862535100989575),(1562,1108007568553951255),(1564,125358687854678),(1565,136349643218968),(1566,7637744768020833730696),(1574,138555109081189),(1578,118211594346631),(1585,122060220588179),(1586,4685909874125201203225),(1588,136354743689336),(1592,36573843362444225194131464),(1597,1071986469256954001),(1600,954848886466486293),(1603,9335119979764321132676),(1610,76170591758968490734878868),(1611,140204712624301),(1614,7637744768021773295756),(1617,1108003719927685279),(1618,129660762420795607546511374),(1619,74961333834901890245099640),(1626,117112082899092),(1629,127556637565063),(1630,15436906723),(1631,127557309087877),(1633,16712122552),(1634,255035295425001063863829135382),(1635,1396151622303997977),(1638,140204712763580),(1640,2040054),(1641,2040023),(1644,8523395679379461947524),(1647,7674633752569565028492),(1650,7674638256168252850309),(1651,17114800360),(1655,981886983952621719),(1656,959375034069352613),(1659,135255434215631),(1663,1026929028479910053),(1665,74355727132375417971966087),(1668,139103590449316),(1670,136905708314808),(1673,828750302635262087),(1680,52896666541324006669254792),(1681,1108003720128938134),(1684,8301827550826086908040),(1687,1035925232349929606),(1689,129757943177392),(1691,15101313184),(1701,84628386437726844896854036),(1704,828762947488784519),(1705,1148557009912193183),(1706,140202632265903),(1707,119860996194508),(1713,16711983288),(1720,68009715161149554038136982),(1721,1035923583082487951),(1722,8523251547150365376678),(1723,8818588628804915822788),(1727,1107989974287311011),(1729,1148544911861424294),(1737,1148531715977003167),(1738,15975497418159247663142),(1740,136904567349432),(1742,139104865755256),(1744,2089209),(1745,711647912471830561),(1746,981897982155882520),(1749,1860034479021023257),(1758,1860034478551121945),(1759,38387195238940657437827097),(1762,609136019573626447386241253544),(1765,6789122482486937550995),(1767,4685896380920317272089),(1768,4685896368825487982624),(1778,7010591510957722427527),(1785,1035947774888738918),(1798,860288145685758111),(1800,77078245480481431196590214),(1802,981897982155915292),(1805,76471679389622843269824674),(1806,62870046294216368882516103),(1808,8264965591174996852832),(1812,6789226074075533926550),(1815,8301863596116719902868),(1816,9150409306713055330424),(1817,42372976196676532995588376372647837832),(1819,7822243731756700311687),(1822,1117016416471720056),(1823,9150598490336890331256),(1825,9150598493085333971064),(1826,1062963875161702575),(1828,9408956492908697215096),(1829,1139536614974103716),(1835,9408956494009484279928),(1837,1044949476048052359),(1843,84628054391829918900232212),(1846,1035927981732978822),(1849,1121531562514907305),(1859,62870636653088118829883534),(1877,8264843959344669401113),(1879,125356540370998),(1882,154485075001366),(1885,702645111263600673),(1887,1076474122878681250),(1897,15237474523478155927583),(1903,136354743648309),(1904,1139527817538895912),(1914,1026900988382969909),(1915,1107986675685154966),(1923,1139547059462455416),(1926,9408979002109734609058),(1928,106114214838425),(1933,125354929758238),(1939,1860034479222349855),(1940,1144019320927789214),(1942,139103590703292),(1945,17114800357),(1947,125359358943328),(1948,136354744500320),(1951,8377249254085287559378848803184665),(1952,139653278580857),(1953,140201625657503)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2728370 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xddc06f85750dc5 0x37e37383511176 0x37c1a885e91175 0x5762b980a281bf) (w 0x37e1a888bb01be 0x62e59783f317c1 0x20a437181cb0bd2 0x37c42485730aea)) (q (w 0xd4445d8377114e 0x3b8206fc17d115e 0x22c40118c0f0ce2 0x70e1a888bb01be) (w 0x22d46df89fb1149 0x229c0be88af1376 0x75e1a888bb06ee 0x33442988845097d))) (q (q (w 0x70c45f81d71006 0x22ec06f88b10046 0x40445a402386a2 0x22ec1bb88a71376) (w 0x37e0be88af06a2 0x229406f85731161 0x139c34440df9006 0x18bc3268ee109ba)) (q (w 0x8e1a888bb0046 0x1af406f86b50a61 0x22ec01188b319a2 0x48c45e402386a2) (w 0xcf2011c0070046 0x8c45640df8486 0x9045e986ee8047 0x126c44b83fb0cb6)))) (q (q (q (w 0x48e02689468203 0x12e400c80130efd 0x16ac3f38577003a 0x48e2b381230d82) (w 0x36720bec573128d 0x108c07441c386ee 0x75c00081c683af 0x48e091817d0386)) (q (w 0x5f62b981c70311 0x203c00083771039 0x14ea0bec17d1022 0x1bbc34a869f0baa) (w 0x134321880e8387 0x159c322417d82fa 0x126431f808683af 0x119c300846b002a))) (q (q (w 0x75c2798477175e 0x3c36e41ff809a 0x26ac32c8854801f 0x127c02d814d0e56) (w 0x53643386391902 0x21c24c85e5093d 0x5428d852f029a 0x824007860103fe)) (q (w 0x119c4638109038a 0x11dc279854316ce 0x48c1a0865303ae 0x536026817d0292) (w 0x1804375801b0751 0x2d9c463800f0386 0xd0423b84f30a86 0x3e0a6817d0292))))) (q (q (q (q (w 0x3e007857703ad 0x5f40918043126d 0xddc4a1400f801e 0x3e2b9800f0087) (w 0x1bba091c5a31239 0x1ce20a6cb7f190e 0x5f607d831d06de 0xf643f986410f89)) (q (w 0x379418e88991c52 0x3f42ee41c386da 0x203a0e1c1c31c62 0x7fe1ce81d78002) (w 0x11442b588e11685 0x20045968cb508c2 0x6dc0ff88110a26 0x6dc2898c54836f))) (q (q (w 0x20720dbc1ff1022 0x201401142098d56 0x185430c82968437 0x1a7437742359276) (w 0x8fe326862f0bda 0x1ad41c98d631275 0x90e13884230682 0x18bc23284f90065)) (q (w 0x8fe441864d047e 0x220c376803308c9 0xbc46ca84a0850f 0x17f4348880b0f4a) (w 0xa1c23684e3067a 0x1b4434d8465143a 0x8fc11a863b0a16 0x147c4dd894d0486)))) (q (q (q (w 0x33fc60a42358d96 0x18ec45c850b13b6 0xbc417b805b0fd6 0x8ac138827904f6) (w 0x28740628744847f 0x23f431d8235047e 0x252c30a8251001e 0x15cc28589bb129a)) (q (w 0x29740128ebe818b 0x8d427c803309be 0x19342b984650486 0x147c44186f1018a) (w 0x3c47e863b0d96 0x8d64dd894d04a2 0x8d44ab83c70189 0x7d60fa8022818b))) (q (q (w 0x1f6447240c5818a 0xe4a062c63b018a 0x18ec36886d70d7a 0x147c211823584e2) (w 0x38c010423f8d96 0x2524365851f1022 0x1b5a071c23f018a 0x8fe011863d0dd2)) (q (w 0x9ee1db824381c6 0x215c6a980b312ad 0x1d744d5876d198e 0x20dc39f832b0eb6) (w 0x16042be856b1432 0x2524115824304f6 0x8c50f88e5018a 0x1b2c28f881101c6)))))) (q (q (q (q (q (w 0x392c34b86d08167 0x1ad437440c58c7a 0x2cc062894b13d6 0x161a059c0e30046) (w 0x24da062c4a90962 0x24da059c67f0166 0xdbc47240e3800e 0x38c61c40cf819e)) (q (w 0x3a607489568487 0x154c416849b0b15 0x83c02589d31a46 0x4b4689816517ce) (w 0x113c26480fb0152 0x9ee14e80228097 0xce2143c3cf067d 0x8ec011428b8936))) (q (q (w 0x39c04482f88477 0xab61a4842e853b 0x2a407d804b0871 0x12c435817e8097) (w 0x1aac018827f0936 0x126c025894282ff 0x1c4a1404b8062 0xb0e0bf896d056f)) (q (w 0xd3a169c12f0f05 0x1ac402542d98cca 0x194161817f04fe 0x344c43d404b84fe) (w 0xab4044825502ff 0x88c05482ef03f2 0x309c0bf885110fa 0x5fe43e80a903f2)))) (q (q (q (w 0x2a4119831505dd 0xc3a12ac87d0446 0x90419c82ef063e 0x21f411180a902fe) (w 0x2a40fc8dcb04aa 0x5fc1ee816882ff 0xce20bfc0a903f2 0x2e2c22141f98d42)) (q (w 0x299a12ac3fd0566 0x22244a1427f8152 0xb0e05486c7055b 0x25dc12882d910f1) (w 0x2a16cc6610cd6 0xb6437e868f09ba 0x8cc1f2896d0046 0x95422182410596))) (q (q (w 0x217c478830f0232 0x20b4025852702fe 0x88c3e180a903f2 0xb0c18e831f10fa) (w 0x1aac018425584fe 0xb0e234893884ff 0x2a4416871304fd 0x95612a887d0446)) (q (w 0x170a16cce730045 0xbae102887d17b2 0xbb642c817911cd 0x23c442f8683107d) (w 0x12c176896485df 0x238c3b089b285db 0x3c44142824f10aa 0x9540bf82ed0096))))) (q (q (q (q (w 0x21540bc88e285fb 0xbac35582ee8607 0x228c4288113063e 0xbb405482fd0606) (w 0x12c12a819502fe 0xbae12a887d0496 0x3d618e80f50559 0xab60ca80a905d6)) (q (w 0x26a07ac0a901e9 0x26dc41f87f509e2 0x814105873d056a 0x15143e88cf1038a) (w 0xfdc08c82850c92 0x217c47889431332 0x151c5b1808b12fa 0x149c05481490442))) (q (q (w 0x26e0ca80f50096 0x259442c8a4111cd 0x21f415680f50136 0x9540ca817f0096) (w 0x1a2c0c789428097 0x10845658f11029a 0xa2c22186a7063e 0x12c01882af0bce)) (q (w 0x2a40fc819502fe 0x12e12a887d0446 0x83c222831f0671 0x12e054887d0096) (w 0x26e025849b04fd 0x25b2054c0071271 0x3d64a186b1000e 0x12c24d80310136)))) (q (q (q (w 0x13444a1403186ee 0x28840c7827e8097 0xc601880fb032a 0x23a2037c06f0045) (w 0x202c01e409b8226 0xa64011403d8ad6 0x5fe53f8022829b 0x1c6a101c2030891)) (q (w 0x2a44ac42058232 0x46465287648417 0x111a107c5991382 0x95c1ec422187fa) (w 0xdb418e8d7f06c2 0x23403a80b68447 0x4ac09082e710a6 0x95611187c906c2))) (q (q (w 0xae41ec89a10976 0xdbc1f386c3063a 0x9fc444885484ff 0xf9c3eb836f063a) (w 0xf64528825484ff 0x217c363846f04ca 0x206c3eb8a4704fe 0xc741a083e706de)) (q (w 0x95625186c30de2 0x1be46d2857f101d 0xa1620a84ef04ff 0xa2e5b5867b0d9d) (w 0x1b3a14cc5c10d9d 0x2034156c80f01da 0x3aec14281370262 0x7b412a8a970fa6))))))) (q (q (q (q (q (q (w 0x128c0e281e503b2 0x15d440742558846 0xad619d8a66850b 0x203c2b28b410011) (w 0xa143fd81e10fa6 0x204c09b8131101a 0x51c1b4400984aa 0x16cc20a80090f12)) (q (w 0x204c36181c5063a 0xa143fd400984aa 0x204c00487fd0396 0x26142e1400984aa) (w 0x51e15282b9011e 0x3cc41a81cb10a9 0xc7415182330e66 0x1d5442942e786de))) (q (q (w 0x22440e281cb05d7 0xf9c17384bb0242 0xbb600484a306de 0x34a2140c2811069) (w 0x225425783171662 0x133414042ef80fe 0xd8409082ed05de 0xc741738a510976)) (q (w 0xf9c12a84a30d86 0xa06004889106de 0x38cc1ab82231069 0x133403c843b02be) (w 0x71418e80f70472 0x214a173c36f0d86 0x992176c7db03aa 0x48407386c306de)))) (q (q (q (w 0xf9c21182e705da 0x72c3eb42e79122 0xa0417382ed83c2 0xa0600483e70946) (w 0x1e0c3e38b5d04d9 0xbaa173c36f0d86 0x1f5c173812b0242 0xf9c0e281e10396)) (q (w 0xbae140800906de 0x4ac09080f110a5 0xdbc1f3882305ce 0x7c2ba8a1685cf) (w 0x1fa2177c1210256 0x5a4177875502ae 0xbf60ea836f1422 0x71414082eb05ce))) (q (q (w 0x1e446e243038012 0x1d452887c906c2 0x2254523808d028e 0x48418188390fda) (w 0x128c361831d0256 0xb9c0ea836f07ce 0x954004828105d6 0x1244154255838a)) (q (w 0x9543c187c704da 0x241b7828105d6 0x35ca004c6c3038a 0x10540e08789014a) (w 0xa4441182a70b66 0x1bc40e2831d0682 0x240ee81d10d86 0xa062ba885484ab))))) (q (q (q (q (w 0x74418e8255034a 0x3ac42941a58012 0x12ec404825d0642 0x1e244f68ef706ca) (w 0xc7412a81a506da 0x69600481d10d86 0x1be460f857f1271 0x216420a84ef04ab)) (q (w 0x7140d288390fda 0x7740e881eb03ce 0x1dc05b41a58012 0x4dc697826d014a) (w 0xa2a05bce21011a 0xf64058428b8e9e 0x2dc49c828b0fc6 0x388407e8887063a))) (q (q (w 0xdb411183708163 0x216471084150162 0x2c636188390fda 0x1054393857503e5) (w 0x7440ee81a50162 0x71400481e703d6 0x7740d280b10502 0x240f381eb03a2)) (q (w 0x1b0c5ea40b7838a 0x13920f9c5b3104e 0x15c42b28e150306 0x6fa0c1c2a5106a) (w 0x18120dfc2ab16b6 0x60c0f942238e1a 0x4c420a85b3037e 0x2c405b82911046)))) (q (q (q (w 0x7ac0e881dd034a 0x260e2800903ce 0x24058c5b30351 0x33bc152802c816f) (w 0xf645ec819d03f2 0x89c52385a101e6 0x17d4361831d06de 0x15e4555402d8196)) (q (w 0x154307869d0dfa 0x25d4016814100a6 0x2436181c50cd6 0x1cc42ee402d816e) (w 0x360c313822916aa 0xdb4361831d110a 0xb6004802d04be 0x29441ec899b067d))) (q (q (w 0xcfa02ac3530826 0x16841ec898517b2 0x31c10f80cb063a 0x15e400e41418036) (w 0x1b7c0a184790307 0x60a0a1c01b0e0e 0x19e40a185a50b5e 0xd5438b82b907b2)) (q (w 0x33410f80550282 0xc74016801b018e 0x2406586c3038a 0x7740e587fc805b) (w 0x1540de87fa80ab 0x7140e582fc818f 0x33605b802d018e 0x214c0f087550fad)))))) (q (q (q (q (q (w 0x33406381c51036 0x31c1b782250242 0x1bc418e8341005a 0x1c1a016c0b70012) (w 0x17240c286770dc2 0x1c0a066c08d033a 0x33606683d90cf2 0x50640e86ab07a5)) (q (w 0x171c00489bb03a2 0x2dc016812f00aa 0x51c52880cc80ab 0x211c429835d01fa) (w 0x4f406380550ffa 0xb409785ab026a 0x2436181c5016e 0x21640e88812805b))) (q (q (w 0x4bc09d8055952e 0x106c2848c1e816f 0x105c37081b501da 0x24e42b6829909ae) (w 0x1fb44438e2101fa 0x10540e281e703d6 0x336004802d00aa 0x1da40f682ad0fa5)) (q (w 0x4c406684a3101a 0x1540cf841500a2 0x1bc40e2831d0682 0x612028c02d0012) (w 0x2c0ce84d7081a 0x3cc0fc82df17b2 0x168410f83d90e02 0x89c09087ad148e)))) (q (q (q (w 0xc7402883e706de 0x2406585f5038a 0x208a005c02d016e 0x20e2028c1e503b2) (w 0xf9c02887690396 0xb437883410292 0x3aac40940b78016 0x2c05b80cd9d76)) (q (w 0x2c4066400b805a 0xa02016c009018e 0x2405880b783a2 0x244dd85c70282) (w 0x1f4a058c02d030e 0x13bc40981ed04fe 0x1fb2076c055038a 0x3b40f381eb04aa))) (q (q (w 0x2c402a841509de 0xb600581c5005a 0x2c61b78a4702c5 0x39c00f81cb10a5) (w 0x2c413280ed81ee 0xb41f3836f044a 0xc7436180090016 0x1f5a004c1c50846)) (q (w 0x208c42981e100ea 0x7c03a87d48017 0x48400581cb03aa 0x7140b18d1302d2) (w 0x1a417688348017 0x3ec0768e3702ce 0x2e1b781c50016 0x7e1b781c51aa1))))) (q (q (q (q (w 0x2c00f872f1c5d 0xdbc717400b86de 0x383200fc00b148e 0xb618e820108de) (w 0x1a63f481d510a9 0xdbc058c1c502c5 0x1a2076c00b148e 0x3b4177807502ae)) (q (w 0x7c005818706de 0x2c52381c502d2 0x764429400b86de 0x368c133401f912a) (w 0x48400f875500d3 0xdbc0e281270256 0x78441c401f8016 0x1e0c079822f0fda))) (q (q (w 0x57c03a802b08c6 0x128c1b781c501ee 0x1d600f800b0292 0xa7c0168b131129) (w 0x128c1b78a4702be 0x1af43db402d8292 0x3de040815e81db 0x20e40f087ed06de)) (q (w 0x71400f8075005a 0x24e2016c00b0846 0x2c42c802d01f6 0x2c40f28a10805b) (w 0xb61b7801f005a 0x1a441c8a4701ed 0xb40cf81cb03b2 0x7141b7800b003e)))) (q (q (q (w 0x67c14280548017 0x215200fc1d10016 0x7c35588610b02 0x15d41e58b7a803f) (w 0x1a609b8604805b 0x387203ac1ff1021 0x6e400c81930a0e 0x15a41ac80490d52)) (q (w 0x8f411b40b18142 0x102c15c87811492 0x1fa4058835f1c1a 0x181403a801703ce) (w 0x15a42ba802d00d2 0x61c00581c50d92 0x2e5470e402d803e 0x23c1a5887b026e))) (q (q (w 0x1a618e83210572 0x2341ee81750339 0x2c466f83d88163 0x4c4302887b011a) (w 0x1a47068337026e 0x3872034c18710fe 0x144403440f78092 0xb400f81c50fd2)) (q (w 0x15d4005807503ce 0xc845aa853c80d3 0x174477b83371c1a 0xb4034813b0b5a) (w 0x1fb200fc31d003e 0x204a016c7d303d6 0x300a034c1e703da 0x50618e880d0622)))))))) (q (q (q (q (q (q (q (w 0x23c0a081eb1271 0x12f470687010642 0x4ec2e88ef7066e 0x1540e2831d0d92) (w 0x2c00f8069005a 0x1d40f582028283 0x7e00f800b0282 0x22541e88a49177d)) (q (w 0x3f407583d9011e 0xd9425e8e0d0816 0x258435e813901da 0xf42075c31d110e) (w 0x23c0e48bbf184e 0x3f43f083d90e5a 0x3b41b284bd1c1a 0x128c40e86bd0272))) (q (q (w 0x71418e80eb03d6 0x15400f81870012 0x3ae0058069005a 0xf640158d2106c1) (w 0xce417c808d1c1a 0x203435e814188de 0xc74251881d0fc2 0x3f40a04143830e)) (q (w 0x221c4b08e210d7a 0x4dc098814303d6 0x154034802d01d6 0x7c00581c5063a) (w 0x2942868ce481d7 0x5045078e308283 0x178405c414185ba 0x70c07e8533011a)))) (q (q (q (w 0x1af42b48e311c7e 0x1044052814106c2 0x3f4058408d863a 0xc7438083d90f26) (w 0x2262052c131026e 0x23604680a5141e 0x283c42f81d11039 0x7c0e280eb011a)) (q (w 0x283c40e408d8016 0x1fd2052c01f0016 0x23405281e7141e 0x1c3c3f4408d803e) (w 0x240f387f501da 0x1342058c08d003e 0x2c440e80ed0e1e 0x23400f800b0012))) (q (q (w 0x8b45ec80f68163 0x144450f8d0d04da 0xd9425e83d907a2 0xc744dd86bd1dee) (w 0x3ac00481c50846 0x3872004c0b1011a 0x1ffc1008e430122 0x226405080dd1c1a)) (q (w 0x24448e40b98a22 0x70c136856919be 0x14443e5835f0d52 0x1fcc3e240918172) (w 0x104470683d90642 0x217c44c80b90122 0x2c405281d10012 0x71400f80eb011a))))) (q (q (q (q (w 0x20fc0ee881c8013 0x2f452483cc803f 0x6ec2d88e150126 0x383409b80150746) (w 0x56050840b002e 0xd943c082bf1d0d 0x5425680970092 0x383409b800d063a)) (q (w 0x2f200ac0a1002e 0x144400a82c1059a 0x7140ee82910142 0x31c00b8e0d019a) (w 0x11ba00ac00b0012 0x5403a865d028a 0x5c70680cd063a 0x560058009018e))) (q (q (w 0x2400a8a2f003d 0x15c470a40158016 0x7742d885a7106a 0x7c02780750382) (w 0xcdc09c835f0d92 0x31c0e28137002a 0x560058009019a 0x13e41b80011069)) (q (w 0x13c364813b066d 0x2406386ab1082 0x20d2046c1dd0016 0x1c3423940918cba) (w 0x2340488835009e 0x31c211831d03ba 0x540058009019a 0x1d432e880e802b)))) (q (q (q (w 0x334063801500eb 0x7a00ac00b0012 0x2c0048015141e 0xcec355801e8013) (w 0x13a00ac00b0012 0x77400a88410122 0x2419d801f019a 0x33400f80750016)) (q (w 0x56004833b0016 0x2c004833b0411 0x7f40db880e803f 0xcec005881d003e) (w 0x15ec00a401f8012 0xc4464e8e3c809f 0x106a03ace0d011e 0x1aa40538e3102e6))) (q (q (w 0x14442bc8e3d1c86 0x2dea03ac7f500ea 0x79c03a804f0aea 0x2419d8015003e) (w 0x15d443f404f838a 0x258200ac015009e 0x2419d804f8d5a 0x82c00f81eb002a)) (q (w 0x2600f81eb002a 0x15406380b7003d 0x2972004c00b0012 0x238a005c50b0c62) (w 0x160a00ac8e50002 0x13443d401f8b02 0xdd400787c080ab 0x1e3c1bb88ce80eb)))))) (q (q (q (q (q (w 0x246358878e811b 0x2272049c5f10f89 0x21d422880910ae6 0x2262048c87b08a2) (w 0x1efc228802719a6 0x2862518450812f 0x36fc43786bd0b25 0x18ec6d088770f62)) (q (w 0x21cc01388991376 0x2843c78451011a 0x23604b8091112a 0x232048c38d10b9) (w 0x24a046c87b08be 0x56444a409399a6 0x1af43d885730f82 0x226431d8cd119ce))) (q (q (w 0x128c43987bf096e 0x24e3d5887b0126 0x46a048c63d0121 0x2443e284230d5e) (w 0x82048c7ab0126 0xddc3e280010d5e 0x1d444a808d112e 0x2cb204bc4a30046)) (q (w 0x25c43f40a1820a 0x2960a484a2812f 0x24c3d58091012d 0xd6c44980268123) (w 0x1f1400087bf0d82 0x9e3d5809106ee 0x24e0a4808d0141 0x8c04bc9f10041)))) (q (q (q (w 0x2254046845710d2 0x2863d5849b00ea 0x404058c0210045 0x1b243bf40b790da) (w 0x214c2e284330f82 0x23404980a1016e 0x225404884b5095e 0x1efc01387b100ea)) (q (w 0x1eac2c087ab0002 0x9c1bb891c804f 0x24425584b5095e 0x27c477a8030804f) (w 0x23422b80271b4a 0x24425584b5095e 0x115c4f840278f56 0x10743d58ef5011a))) (q (q (w 0x1d60488455011a 0x56466886b70f61 0x21c430587c10127 0x1d440680270f36) (w 0x12ac3d58001123a 0x28604884af096a 0x149405bc5810209 0x115404680a10173)) (q (w 0x28603a87ab0122 0x18bc31e80b90161 0x2bc429e40b197b6 0xaa43dd81090f32) (w 0xd9a05cc54d0d9a 0x125c02d859109da 0x184c6f9839b0b7e 0x21343c780b90c22))))) (q (q (q (q (w 0x2cb406b80970046 0x12d4257845308ae 0x1f142a681eb0956 0x115403a880d0162) (w 0x1e6c2b988950122 0x1eac0468581004e 0x2cb2013c0a10f7e 0x2843df8027016e)) (q (w 0x355c3d5808d00ea 0x24425784ab096a 0x1d631f8022804f 0x85a048c01b0121) (w 0x65c14b40978062 0x10636180408143 0x55a016c0690059 0x199c157406982b6))) (q (q (w 0x2de279858c8163 0x230205cc0070f0d 0xee43cb40bd863a 0x376089817c818f) (w 0x2d2075c61709b1 0x1bb401940b58a22 0x3b61c880228067 0x8a07bc63d0045)) (q (w 0x8cc01140fd8616 0x41618a80228203 0x8a084c6330045 0xdec011411b8c4e) (w 0x4de1b980228263 0x8a09cc37f0045 0xbfc0114141862e 0x1fe03f80228287)))) (q (q (q (w 0x8a041c0830045 0x1e40114085810a 0x1ae035802280f3 0x8a039c0730045) (w 0xdb401141458472 0x55e12b8022828f 0x8a0adc2590045 0x97c011415f84c2)) (q (w 0x1f603e802282cf 0x8a0b9c28d0045 0xe04011417584ba 0x60e374802282fb) (w 0x8a0c2c2950045 0xa6c01141878526 0x64e138826a8047 0x9b20cbc27104d1))) (q (q (w 0x9c4124419d84e2 0x6a61388244834b 0xe5a0dac2710635 0x9c404341b784e2) (w 0x6e61388392810f 0x6a206cc1eb01b1 0x6a62f585ef0596 0x23ea0ddc1050045)) (q (w 0x12720dec9010226 0x9a0dfc08500ea 0x114c0df41c18d56 0x2222052c08d014a) (w 0x1b5a0dfc31d06de 0x3bd2076c0ed01ee 0x115c04682bb0352 0x1b5c05281c10f8a))))))) (q (q (q (q (q (q (w 0x1f1431d81c10f8a 0x1acc01340a58382 0x21c20f80b4804f 0x60c2508d77092e) (w 0x23431d8a0f0a16 0x21e4dd8027014a 0x20341bb80930f35 0x21c44a408d814a)) (q (w 0x21c2043c527011a 0x1f1404387c1004e 0x9c66987be804f 0x21e0e080278f8a) (w 0x9ea017c139005d 0x2512046c10500ea 0x6ea049cbfb000e 0x21401140a5826e))) (q (q (w 0x6a60ba8086816b 0xaca0ddc1390885 0x127a0e0c0fd0286 0x48a0e1c08500ea) (w 0x1c3c14341238b52 0x5860b089468393 0x24e20e5c1d7103d 0x1c79b41d18226)) (q (w 0x15340ebc93903ab 0x1d3444f889483c3 0xc942ae88e083cf 0x14fc44a8d23197a) (w 0x118422c87091406 0x144c62a86c9110e 0x15fc2b68c1e83db 0x49408f808683e7)))) (q (q (q (w 0x4960898f36823f 0x78649c81e11026 0x25820fcc37711fd 0x7860f082019b42) (w 0xd82104c1131479 0x340c2398a15033a 0x1b0c1b7831d037e 0x24e210bc0fb0062)) (q (w 0x5141864125824a 0x58c03f8218843f 0x13d447c407f82ca 0x7560ea8960844b) (w 0x79a113c93903f2 0x75c4b041e783da 0x8a60038a3c83db 0x18ec49c82091065))) (q (q (w 0x49609289610413 0x7cc3f680d11071 0x11b424f84f50a1e 0x26ac3d1876b0e16) (w 0x94430a834d0ec6 0x89c0f0896507de 0x204c43888e7022e 0x24e400389590c76)) (q (w 0x26ec4ad81251292 0x3dc36a40d1847e 0x7b466980d0824b 0x315400381e681a3) (w 0x4c409241e78a26 0x24e411480d083db 0x75666981d481a3 0x672116c36f0f6d))))) (q (q (q (q (w 0x24e20cec36305ca 0x1c4ac41d583aa 0x8a61148938845f 0x256429486150bf9) (w 0x1e8c3e88007140e 0x9441a687630e32 0x7844b283ef022e 0x26ec4ad8939044e)) (q (w 0x7544a4854b12c2 0x239c35a88708467 0x25242a589610466 0x8be49c822f03aa) (w 0x256411781d11025 0xc940ce836483a3 0x1c403d88950242 0x3441be86bd1376))) (q (q (w 0x744027822f1026 0x14ac5c78744809f 0x94430a872904fa 0xbdc04087ec80f7) (w 0x25844dd895b00f6 0x74402788e70d5a 0x7844b2822f1026 0x2524068805b044e)) (q (w 0x20c068404f83aa 0x1ac4105407b809e 0x258402780ec833b 0x7460ea8949104a) (w 0x20e406481830dad 0xb408b80f70b02 0x24e44b081d11026 0xfbc0ce8963104a)))) (q (q (q (w 0x25940ea8949044e 0x1ee03d804f03c2 0x152c4b086bd03d9 0x13c0ea89491026) (w 0x13c042807b11ce 0x39b40a6404f81a2 0x3f413d407b84f6 0x4ac090802681a3)) (q (w 0x25842938202804f 0x1d405a40fd8412 0xd843108184816b 0x67626d8502829b) (w 0xd2421581570179 0x11d42618714817b 0x74636c8653199a 0x24600880170121))) (q (q (w 0x124159810104f5 0x4040c2404982b6 0x786003897083ab 0x4c00c801d00a9) (w 0x238a02ac5770ace 0x7b647d800f06ea 0x8ec0198f2d0c39 0x24637380910212)) (q (w 0x80e084823b0be5 0x6120dac2e10369 0x4c04342098092 0x16c4009c01d0032) (w 0x169400940198aca 0x762b88d370b5e 0x992105c1010799 0x27a090c12101ce)))))) (q (q (q (q (q (w 0x27e0a38175027a 0x4f60a383c90415 0x21a105c0fd1291 0x50c104827b00f2) (w 0x42452380f3070a 0x3ce11d817d053a 0x342053c0a70025 0x50c13d40d18202)) (q (w 0xd5c3108186844f 0x21fc05c8b7a830f 0x9ba117c6af17d6 0x61613d818500e6) (w 0x4c28785b90429 0x2b342628691171a 0x10ac1f086731aaa 0x126c01887a90882))) (q (q (w 0x204a119c349079e 0xb44009420b8416 0x7520e8c7e703a2 0x35d42068a510382) (w 0x46c18e814702ce 0x59e18f8a948237 0x20520e0c5b90025 0x19cc23a41d58062)) (q (w 0x746360889303a2 0x4a0eac1d51201 0x15f43f382378ad6 0x4400b80868473) (w 0x15fc47040118036 0x325200bc0110ada 0x1d9c00b80890342 0x5dc29d8cbd1472)))) (q (q (q (w 0x144c36080070e9a 0x8bc35780110472 0x8bc026822f0b7e 0x144c07d8cb4802f) (w 0x1d404283a08037 0x20bc0e6884e82ef 0x2334043405180a2 0x227c38781511472)) (q (w 0x1d342be8459196a 0x8bc28986c10d5e 0x16ec2da80130b56 0x2fa00bc011002e) (w 0x29e0f88191014e 0x2fe4a180071dbd 0x1b5a0a8c10f0c6d 0xc8c1b141918262))) (q (q (w 0x6860088e0d0566 0x64a0e6c5b70025 0x13449d423985ba 0x3c1ba88f0847b) (w 0x55c1838e1a848b 0x143c04180a513b6 0x4409b810500ea 0x15fc2b680128107)) (q (w 0x4de3f38f06814b 0x315465186cf010d 0x92628986c90cc6 0x4a12ac4950025) (w 0xff2126c543049a 0x4415942578022 0x97600883fa84b3 0x294212fc0110855))))) (q (q (q (q (w 0x4423a42618022 0x39600880e484cf 0xe62134c01107fd 0x44380426b8022) (w 0x9be008844084db 0x3362138c01111c1 0x443b3427b8022 0x9fe00887a084fb)) (q (w 0x1f3a140c0110579 0x4470642858022 0x2e600880b8850f 0x25fa145c0111e19) (w 0x445aa428d8022 0x5ee008817a8523 0xa0a149c011081d 0x4422e42838022))) (q (q (w 0xa660088692852b 0xca09fc011027d 0x4451c40338022 0x88600882208537) (w 0x3ca14fc0111b25 0x4411940f38022 0x61e00881868467 0x2f2104c0110411)) (q (w 0x440a640bd8022 0x1260088048829b 0x74208dc0110235 0x18c0e740118022) (w 0x74609f8a1c839f 0x25b2153c7750ea1 0x11dc0e142a9989a 0x4c416c41c389ea)))) (q (q (q (w 0xaae47b88e28263 0x2fa156c433109d 0x65447d42af99a6 0xace2088d70832b) (w 0x5c202fc05f0e21 0x241423085150a6e 0xa6418482808573 0x16442cc885f0812)) (q (w 0xa667a180a48503 0x3c1a15ec6c31581 0xaf41308c970516 0x231459384fc8517) (w 0xafe2878461160e 0x2422145c28b1285 0x259a160c989048a 0x28416d81130d6a))) (q (q (w 0x25e405f89bb055e 0x203a089c0bf1376 0x147c4084195832a 0x4c635e8130859b) (w 0x21a168c0b312a9 0x201a03ec07d00e6 0xaac407409b8136 0xb6679989468557)) (q (w 0x1acc16842db9276 0x26c216fc2af017e 0x152402b42e1822e 0x23ec003864680af) (w 0x8a2172c0bf06ee 0x2743b2878b16a6 0x1ae204ec2df05ca 0x3dc2a84229800e))))))))) (q (q (q (q (q (q (q (q (w 0x2bc460442e7817e 0xb8439a83e50f3a 0x7ac16f81171a96 0x7a170c0bf0d6e) (w 0x2bc0a942eb9aa6 0x2af401f82d70eae 0x109c39583b5075e 0xfb47938151041e)) (q (w 0x320417588550586 0x7ac17080e101b6 0xb9c4a28939128e 0xb7c04e811705ca) (w 0x13a01fc6b3017e 0x1ad4474409d8a92 0x27401f88e3000e 0x57405f403f85be))) (q (q (w 0x3260648a7c815f 0xfbc06481dd1605 0x28c67380af128e 0xfc05f82e501ee) (w 0x2be35982df022e 0x2bc471859f017d 0x2fc07b8191007e 0x643d78012807f)) (q (w 0x2fa00cc5710aca 0x52421181b9141e 0x216a01fc03f05ca 0x21a00cc9590032) (w 0x2be2878b071976 0xfe05f89fb007d 0x8a2057c46d015d 0xabc01f82cd0b2e)))) (q (q (q (w 0x3b400388148193 0x36e05f803f0d6a 0x2fc06d80ed101d 0xddc11a40db807e) (w 0x1ad40de40e1817e 0xb32076c0bf06ee 0x44e157803f0226 0x36c1288ab503c1)) (q (w 0x38407681130d6a 0x26a064c0db0192 0x36c07088f70d6a 0x1acc01f80bf0192) (w 0x251a04dc0bf1b42 0x94415782cd0e3e 0x26ec49e803f0556 0x23ec31d8ce7017e))) (q (q (w 0x2fc1bb80db0136 0xfc1c3820a8137 0x26c35980bf055e 0x203c0c485848193) (w 0xfc05f809b0192 0x125c06a8488807f 0xfe357803e8137 0xd8205fc1ed1289)) (q (w 0x8bc4a340c982ae 0x252400b896481ab 0x386412896281b7 0x242a00ac01511e5) (w 0x15f411b40ed8662 0x53c01d8c708227 0xee36687bd0e6a 0x252a0a8c0bf1271))))) (q (q (q (q (w 0x238a0aec971002e 0x1b920c4c8fb06d6 0x9c42434191850e 0x18742b086a30026) (w 0xec086805e8373 0x17e2a5814f02aa 0x4a086c5bd0399 0x10420a85710e4e)) (q (w 0x267409980868083 0x44c23082710b7a 0x4ce28985250ad6 0x55609d86c90499) (w 0x9520f0c2e30cf9 0x1fa20f6c1290cae 0x83e47188fb1266 0x139c37d800508d5))) (q (q (w 0xa2413d855b0d0a 0x11f4362800d025a 0x4ce2be8132801b 0x23c1888c3d0149) (w 0x836106801c811f 0xbec24184c1010d 0x4bc11642298d8a 0x96401f8166845b)) (q (w 0x8d62a6831282cf 0x9601f83890049 0x8de1df81e51191 0x22604480ef05f1) (w 0x72601f81390391 0x2042044c03f0111 0x8b2067c03f019e 0x8b601f86c901f6)))) (q (q (q (w 0x6f62ef80310379 0x1340f3424d807e 0x8143ca41e7807e 0x5f440742059262) (w 0x203a12ac03f000e 0x50c104808701ce 0x16541338389006a 0x193430e82030abe)) (q (w 0xfc084823b000e 0x21c03c807a8407 0x1c079858880f3 0x1c407803f0b8e) (w 0x250a03dc2550406 0x3404340f3845e 0x1f7c432884b03da 0xfc31885db0d8a))) (q (q (w 0x14f40948854801b 0x11b454e85910b3a 0xfbc30b82510782 0x340038947127a) (w 0x250c00388e30b8e 0x1c079807b000e 0x1c4078007126e 0x1c126880e801b)) (q (w 0x3ce00388fa80f7 0x203c01f800d0379 0x89c133400d800e 0x187403c855f00de) (w 0x8ec14e8109111a 0x954037cb7b007e 0x11c452f4079800e 0xfbc2a386cd1306)))))) (q (q (q (q (q (w 0x7942b78834837b 0x9d45578dd11aae 0x297c3ef8a9d049e 0x165c31881bd0c2e) (w 0x1c355894507de 0x1e44a3800711c6 0x7fc0068007045e 0x1ec0038943001a)) (q (w 0xd1c2fb8a54801b 0x10a441a876b1356 0x7ac1d683a707ea 0x251c355894507de) (w 0x26c203cc03f045e 0x35c5628591186a 0x1a943518079067a 0x223430e893d0d2e))) (q (q (w 0x251c35583ef128a 0x7ac003822f126e 0x1c7401f81090476 0x3400388e3000e) (w 0x8bc11a894680f3 0x2edc107407b91c6 0x19843de846d0ee6 0x185c07586cd0782)) (q (w 0x10cc42a848f127a 0x108c49b8ac50b22 0x1c740f5807b00f2 0x1c117894707de) (w 0x59c00941bd801a 0x2b400287df0cde 0x185c49e85db0d8a 0x6f400f88350006)))) (q (q (q (w 0x251c49f86ab128a 0x1ec03c822f126e 0x238c01f800d000e 0x1c0c74003800e) (w 0x1c47d8b7b007e 0x21a001c003000b 0x220442f400d81be 0x7e0f481d30fea)) (q (w 0xe00380031285 0x1e601f8833101d 0xc03dc0070c6a 0x28144ce81cc81bf) (w 0xfc22d884b010e 0xb446df894682cf 0x23ec4a2821d0172 0xddc3658007052e))) (q (q (w 0xc00388e3007e 0xfc11f40b981be 0x24b4111800c831f 0x59c1d686a50d46) (w 0x215435d85d11192 0x8dc6328937106a 0x9440f5862f02b2 0x1b2c0038297031e)) (q (w 0x1c47d82d9007e 0x37c00388e306ee 0x21a001c0b90006 0x1ba006c06d00ee) (w 0xfc003880f02fa 0x1aac00581fc80df 0x35403780eb0cc2 0xc447d80031272))))) (q (q (q (q (w 0x1be01f8007101e 0x9412c866f0015 0x1aac01f80ad03fa 0x1ec4a1806f127a) (w 0x1be00180071272 0xbe2056c03f05a9 0xfc19c40b9807e 0x59e01f848a81bf)) (q (w 0xcfa0dec03f0679 0xfc38741cd807e 0x39e01f80e683a7 0x40a077c03f01dd) (w 0xfc18e4103807e 0x80e01f831e83d3 0x902104c03f0711 0xfc1d2420f807e))) (q (q (w 0x89e01f849a8447 0x288211bc03f0791 0xfc1e6423f807e 0x93601f8a868483) (w 0x97a12ac03f1511 0xfc1ed425f807e 0x9ee01f83e684eb 0xb12144c03f0839)) (q (w 0xfc237429d807e 0xabe01f84728557 0x13ea133c03f04cd 0xfc18042c3807e) (w 0xb5601f85e6858b 0x192a16bc03f0bf1 0xfc13442d9807e 0x9ae01f826a84d3)))) (q (q (q (w 0x8216fc03f0d15 0xfc1364021807e 0xb8601f872484db 0x1902137c03f04dd) (w 0xfc2b142e5807e 0xbae01f873885cf 0x1d32176c03f0e81 0xfc29642ef807e)) (q (w 0xbf601f8a0a85f3 0x134a13ec03f04f9 0xfc13f42ff807e 0x25e01f809684ff) (w 0xa12180c03f0f59 0xfc3f74285807e 0xc1e01f882c8607 0x22aa184c03f1145))) (q (q (w 0xfc132430b807e 0x32e01f80ca84cb 0xc3205dc03f0175 0xfc21c430d807e) (w 0x7f601f81fc861f 0x18a2149c03f0525 0xfc0344313807e 0x2c601f80b080d3)) (q (w 0xdba18ac03f07f1 0xfc19d4317807e 0xaee01f82ba8637 0xf3a07dc03f01f5) (w 0xfc12d431d807e 0xc7e01f838484b7 0xca032c03f00c9 0xfc0c14033807e))))))) (q (q (q (q (q (q (w 0x8ee01f823a8307 0x5f2018c03f0061 0xfc09c417d807e 0x51601f81448273) (w 0xad2004c03f0011 0xfc0a342b5807e 0x37601f80dc828f 0xba080c03f0201)) (q (w 0xfc169402f807e 0x86e01f821a85a7 0x6ea0dfc03f037d 0xfc11941bb807e) (w 0x48601f81208467 0x34209ec03f0279 0xfc10b40d1807e 0x24601f8090842f))) (q (q (w 0x2f204fc03f013d 0xfc10f40bd807e 0x12601f8048843f 0x752008c03f0021) (w 0xfc00d41d5807e 0xfe01f811a8037 0x58a08dc76117ad 0xb8408f808701ce)) (q (w 0xc05440e7864e 0x18b427c80908153 0x2460548007128a 0x8740b1c00701a5) (w 0x1c06a40918122 0x1c005894485c3 0x3ae07586610643 0x22e414e82e304b1)))) (q (q (q (w 0x250a14ec0250016 0x3ae10e800701d6 0x3ac164829d12f1 0x524211821d036e) (w 0x3ac17082b681d7 0x2a404886ab043a 0x874003894300de 0x1c11781608123)) (q (w 0x586048806f01d7 0x58400381f51285 0xbc41a2422f8152 0x198469b8691038a) (w 0x1f4450386f50b22 0x94408b834d0e32 0x142c1f78297126e 0x2440b080070c62))) (q (q (w 0x246117806f0152 0x1c2ef82db056d 0x542048c1610122 0x2443558003000e) (w 0xe10e80071286 0x3cc00380eb0085 0xe03780910006 0x238a021c31d01bd)) (q (w 0x2622001c0070006 0x1ddc05f406f8a32 0x2a606a89428123 0x204c07e80db12c1) (w 0x1a5c0ab814c817f 0x2514084861d04ce 0x51c11d81e9000e 0x250a06ac0030436))))) (q (q (q (q (w 0xc00386ab0262 0x3142ad40d581aa 0x99c120820f0342 0x183409082d30522) (w 0x7a417f83170602 0xc36485270846 0x30c08340c5800e 0x6e408e80350ade)) (q (w 0xec03086311a12 0x6f406b8c710ef6 0x243c29381e90682 0x32c49e80d50c2e) (w 0x1c42a880f0006 0x166c1c5816e8077 0x1a343308b150bfe 0xbdc3f4850f0c62))) (q (q (w 0x644127827905e2 0x7a4115820f04a6 0x185c1a08527022a 0x32c003893d01aa) (w 0x18c463d40618006 0x64416e82e90fd2 0xeb411b82671032 0x271442a80610076)) (q (w 0xe543b9874b14b6 0x52c36687bd0f66 0x7a449c80c5101e 0x185c00889470012) (w 0x32c003893d01aa 0x1a7c29740118006 0xc36486ef00aa 0xb8c45c403b8022)))) (q (q (q (w 0x4401d82670642 0x1c4a285df13ae 0x250c18d8d0c8023 0x1c00186c90022) (w 0x3662008c00701a6 0x4600180110636 0x185c4c883950d99 0x251405089430152)) (q (w 0xc06a80cb000e 0x12a01dc0110416 0xec00180070d56 0xee001800709a2) (w 0x251440783170539 0xee01d8003000e 0x2a418b80c70315 0x240f48007101e))) (q (q (w 0xc1a08011019e 0x250a01dc07b0076 0x4400389371532 0xee00380a90076) (w 0x18618d86bd1a19 0x38a01dc0030076 0xa744c8407b8022 0x165c2e540c3800e)) (q (w 0x9a4159862c818b 0x902067c0250006 0x33c13f820f046e 0x1e64062893903f6) (w 0x2406186cd0f76 0x35430b807b0022 0x49c18b80cb127a 0xc003803b10aa)))))) (q (q (q (q (q (w 0x12c40780a916f6 0x1c8a01dc003000e 0xf7c36687bb0f32 0x1c49e86170022) (w 0x12e06a80030196 0x1fa43a980ab00bd 0x5ec3908b15085a 0x20d4012866105e2)) (q (w 0x24e42bd800b1172 0x243c49f89450096 0x1dcc13b87b3138a 0x1ef439a805d0152) (w 0x32c49e86170d9a 0x1c008894307be 0xec001800900f6 0xc030816301aa))) (q (q (w 0x1840038943000a 0xa8c47c40038006 0x16410c81930472 0xc4a002c18d00e2) (w 0x604152839f034a 0x12003c00305ce 0x21c096848509d2 0x3ec17784f5000e)) (q (w 0x15ac08980058036 0x26033881c800f 0x1e00381c30225 0x1aac4be82a70a9d) (w 0xecc3e8877304ee 0x16745b086f7077a 0x2e37881d917e2 0x4600186b110b5)))) (q (q (q (w 0x1ab4484400b8016 0xee00180259202 0xec008800b04e5 0x1604008c1fd0017) (w 0xbbc114403b82fa 0x15ac0be8513000a 0x5f401d80110226 0x292002c0030012)) (q (w 0x1d6406340118386 0xee5b082ef0536 0xec42d86ad10bd 0x15642a982e70006) (w 0x3ec2898051192a 0x2e00580108077 0x7f4005803b0049 0x5ec10c400b8006))) (q (q (w 0x1bb40b484dd0d1e 0xc3c05d88d10412 0xbec114866d0906 0x2c2c08113000e) (w 0x14004851301f6 0x90c16640058006 0x160018f39000a 0x24ec003c6ad1285)) (q (w 0x1600180050013 0x2e430843311e5 0xc008c6ab18d1 0xc2198eae804b) (w 0x3c1a01dc0031e36 0xa6c3f8849f09ea 0x5cc18987f08097 0x3c1c27a8477093e))))) (q (q (q (q (w 0x91c1d682ef00ea 0x217c0878b8f0ed6 0x94005803b11e2 0x16615688dc80a3) (w 0xc2417780750095 0x2c3b58247075a 0x217c0878025171e 0x84028803b11e2)) (q (w 0x10cc42b403b8006 0x10cc42a404b91ca 0x164025803b11c6 0x160018f39000a) (w 0xee1778a05010d 0xbaa025c00317f5 0x6c09481ed0d36 0x7f200dc00301f6))) (q (q (w 0x118401c40518d56 0x7dc08f8095028a 0x39c0b280d103de 0x3ec042807502ee) (w 0x3bc086803a8073 0x12c01dc1330afa 0x25b401d8c4c8097 0x24002804b0006)) (q (w 0x16001810b0006 0x21c09a8b7d18c5 0x1bc436482ef18aa 0xb94043403b8a26) (w 0xec5f540598612 0x9f464a403b8006 0x348c1418249125a 0x144c09d86c9092a)))) (q (q (q (w 0x3bc081808680bb 0xec02e8bea80bf 0x51405c403b8006 0x3bc132405d8206) (w 0x27c02e8b45010e 0x8b440e8021028e 0x7a4364803b1286 0xee00186f1000a)) (q (w 0x55c0ba826700b1 0x7a409e828706be 0xec0854061828e 0x4d4132403b8006) (w 0x27c02e808701de 0x19e36481e9028e 0xec49c81e71291 0x5f403f4005800a))) (q (q (w 0x148c46f81128077 0x1f4691853d060e 0x4e411383090536 0x4e40bf407185de) (w 0x21c038805300f7 0x89c18482ef00fa 0x4140dd40538272 0x5140e64071844e)) (q (w 0x1ea04ac08700ff 0x162055c07302b6 0x7a4364809f017a 0x1ab40ea409f8272) (w 0x2f600184230177 0x2e04f80530015 0x101412e81010309 0x21c081807e80a7)))))))) (q (q (q (q (q (q (q (w 0x2f4025800a80ff 0x71c4a2400b800a 0x252005c0050016 0x1aac005404b8612) (w 0x10e0e980428017 0x3cda03fc30900fd 0x2ea005c0030016 0xc00284230042)) (q (w 0x1ea005c1d70016 0x14a03dc07302be 0x4e4082807100ea 0x195451180ac80a7) (w 0x4e4038825d0202 0x2c61c4095844e 0x2ac12c400b8006 0x10c02581010406))) (q (q (w 0x4e40e981c9063a 0x2c00182a88087 0x2c2c089428097 0x198436d40ab8096) (w 0x41403a850f0d22 0x892056c07107ca 0x1ac089857d0ad6 0x89c04f807f1e52)) (q (w 0x25403881050272 0x25414982151286 0x254c09c80310de2 0x2c05580050096) (w 0x2c4b0881d0042 0x1600180050062 0x1407b818317b9 0x252c35882d08017)))) (q (q (q (w 0x2e00580050006 0x2a3a025ccd30009 0x204c3f6802d00c6 0xb43308bb6805b) (w 0xfbc4ac86150bc6 0x2042031c00304a2 0x14365851f0042 0xc025800b1292)) (q (w 0x25b41318050800b 0x7fc40e400b8006 0x11ec043404b82fa 0x1fc0a088f880a3) (w 0x5a427a80330432 0x5dc089856b01a2 0x160407d8075010a 0x12c01c80050096))) (q (q (w 0x1c000881d000a 0x1ac4002800b03fa 0x3b2003c0050016 0x2b12005c527046a) (w 0x165c48483ef03d6 0xe4355800a8073 0x1e0028007013a 0xc005c6ad04c5)) (q (w 0x18401d403983fa 0x23c4180821f004e 0xe440e8943047e 0xe6003800503fa) (w 0x55c0a1817d0169 0xd7c17681a88077 0x9641368303073e 0x6fc15580270076))))) (q (q (q (q (w 0x7a40be80fb043e 0x1aac478881d1286 0x1482013c0070072 0x2c04940398006) (w 0x4441ea400b8006 0x7ac04e806110be 0xee00289431212 0x165c01d851d01fd)) (q (w 0x17448481eb013a 0x144a1814703d2 0x1c005898911e2 0x1aac003c005004e) (w 0x63c001800718d2 0x2941f187cc800f 0x74c13682ab0286 0x60c092869b0006))) (q (q (w 0xc2e6400b81ee 0xee2cb84a4804f 0x65c0de82a30349 0x13d4025ce5b0066) (w 0xb7c0898aaf08f2 0x18600186990d36 0x12a035c6550349 0x33dc27a86a5197e)) (q (w 0x1840898aaf08f2 0x25dc025c6250006 0x14000823f0076 0xc140ce403b8682) (w 0x49c08986ed0432 0x374161856b02e2 0x99c180831703d2 0xc340158037037e)))) (q (q (q (w 0xc5c18682ab034a 0x8fc01d88f103d2 0x7f40008909103a 0xae0018005000e) (w 0x2ac201dc1eb0b95 0xeec4fc40618006 0x1c60f5859705ea 0x24e1f883e90ea1)) (q (w 0xea04fc3b10f69 0x1d4413b87710f32 0x1c40f58597013e 0x165c06c80710126) (w 0x18400089f312fa 0x242a01dc005013a 0xec038c9090002 0x2400380050056))) (q (q (w 0x66407840098006 0x2601280088057 0x205401dc2bb141d 0xec3fd40938006) (w 0x29615581a4813f 0xeb40de84df0349 0x1a6434d8a8d05be 0x205c31d8cd104a2)) (q (w 0xec00189bb0de2 0xee2c0809f03ca 0xc02f863b0079 0xec12a8a0e813f) (w 0x2400381fd013e 0x1bbc03581bc8077 0xb7c08984f50066 0xf402f40338006)))))) (q (q (q (q (q (w 0x1a5434c869b0066 0x1f640ac88f319a2 0x1401d80030c76 0x242a01dc009000e) (w 0xee004803b05fa 0xf615d83070da9 0x692035c96b102d 0xf434c82c705be)) (q (w 0x3ec15d86d505f2 0x27e31d803d8006 0x281c3e8871900d6 0xf4403406b9376) (w 0x165c035863b0fb2 0x1e0048007000a 0x144fd8159004d 0x1e01d8009000e))) (q (q (w 0xec00380030bf5 0x1f646df88e2800f 0x1b2c14b863b00f2 0x23ec0028009000e) (w 0x72c40e4007800e 0xa4c05682148013 0xc4002859700a6 0xbc4c440278272)) (q (w 0x1ec0418026805f 0x25403f81db042a 0x41401782270526 0x27429381390086) (w 0x9e00280310012 0xa64c4802912f1 0x20fc02b879515d5 0x165c01480010b02)))) (q (q (q (w 0xa60188009022e 0x442f80e50fe9 0x1cac3af8061044e 0x5e401486250f0a) (w 0xc40048597022e 0x5600a88f08053 0x854089880b0089 0x2c416a82d900b2)) (q (w 0xc544c482270526 0x540f4816706d6 0x27429380270052 0x1400380310012) (w 0x4600180110006 0x244a1816b0311 0x1400380310846 0xddc00880d30022))) (q (q (w 0x10044b74007800e 0x2ba008c00312da 0xcc4f4802d01de 0x1a6434d861504a2) (w 0x334431d81830d2a 0x82c4ac83ef141e 0x26ec4ad8527009e 0x14070896101fa)) (q (w 0x9e001800712c6 0x9c014c9fb11cd 0x1c00280e112c2 0x14070896103f2) (w 0xbe3558027800e 0x149c0038dab0415 0x122019c3ef000a 0x1fc06f80230406))))) (q (q (q (q (w 0xbc41d680d700b6 0x27dc214814f02a6 0x149c1058117009e 0x1c47f83ef000a) (w 0x8c00580cc8047 0x1b9c07e818301ee 0xcc395876b000a 0x2e013800711fe)) (q (w 0x7cc02d80cd02a5 0x143c2368063093e 0x185401689e90c76 0xcc395800b04a2) (w 0xfbc0bc859110b2 0x82c4ac8dcf022e 0x23fc02780fd0a4e 0x1c4dd895b000a))) (q (q (w 0xbc4b080290006 0xbc4b04005800e 0x24e40028377000e 0xc11e4005800e) (w 0x1d40e84007800a 0x2e00185730a16 0x1e00180071295 0x144b785731275)) (q (w 0x9e35580238006 0x7143b58af51075 0xd3400c89ab0aea 0x171c0c782510236) (w 0xfbc4dd8967000a 0x24ec0018093022e 0x8c003802712da 0x27ec47440078006)))) (q (q (q (w 0xc013896d000e 0x1c1bb8900800f 0x1e001802712da 0x13e472240198d5a) (w 0x8e13380550dda 0x1944a1804d0009 0x99c1828022804f 0x9c669881c8047)) (q (w 0x552013c019059a 0x2c03740298aee 0x2cd429e400b8b8e 0x96c13880df05ca) (w 0x159c02685770246 0x171c0378cd30af6 0x129c2bd82130046 0x3c1a08cd3036e))) (q (q (w 0x67c00285c700de 0xb600281490016 0x6b41338675016d 0x329c2a1875905ca) (w 0x16b42bb8055027e 0x142c0db885f16ca 0x1bc007834119a6 0x524005802d0b8e)) (q (w 0x2e0028019004e 0x152007c2fd1211 0xd40de402d8a86 0x15dc1388499006e) (w 0x1dc01185670a16 0x15ec109802d168a 0x171c0378cd3094e 0x334c478802903d2))))))) (q (w 0x52421185c700de 0x334c1224023800a 0x9c0058023001e 0x142e3801900de) (w 0x17 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,139102516093015),(1,229),(2,1835135),(3,1040484),(4,1116976278793805848),(5,118206023827542),(6,9799082121),(7,139101106798656),(8,136353804157028),(9,14631420108),(10,1117010367546884150),(11,17114521721),(12,1040505),(13,968391030222348441),(14,140202833780896),(15,631424380557650002366425210905),(16,1026874047126118425),(18,2031741),(21,851281495180124293),(24,1581209),(28,14295179351),(31,140203236188200),(32,1148541614333288607),(37,76473081445754135569924137),(38,15101255893),(40,113812809334916),(46,959367887646138408),(47,14295408774),(51,968391030759415848),(52,959350843404001413),(55,138546787582048),(56,9150544432842005995584),(57,9195020328),(58,1908776),(62,9799016488),(63,959370087072055336),(66,10268778536),(67,9798992004),(68,117110337732755),(69,139646433239129),(70,869295894159228968),(71,7859092186107271585928),(72,4564067085786252907372585561808934),(73,16710926360),(75,106111328813080),(77,8560325195777231667396),(78,123151275712537),(79,136903493099561),(80,1139537163924963430),(81,138555177050236),(82,68915560921584441387679785),(83,65894131807252909323853960),(84,16644735102),(89,139104932773974),(92,101167016476820),(95,1117015861346697240),(96,17281748958193625693593963363058196488),(100,74355948497810652570968104),(104,1044936280230658088),(116,117656200593472),(122,16644022392),(124,140202833338521),(125,14295441557),(128,11611185192),(130,12953460776),(133,136354744418390),(137,16980287694),(155,9408979024651468054648),(156,12953526312),(160,11879456808),(163,12416639016),(174,1026889992394014806),(179,12953526455),(184,981893583572369541),(186,100616522227752),(189,12483698833),(190,12416393256),(193,16711622696),(195,472950223541218124266982146088),(199,2039848),(202,136903425261592),(218,7084346956006177234985),(219,9150449853405433364521),(221,869299194305052712),(222,103366039732372),(223,117110606323865),(224,1148540514352070815),(230,103366442385556),(231,84626320145663420233056273),(233,14295474325),(240,1144045712428351665),(241,14631444613),(244,1499315),(250,16711950376),(254,16912449560),(256,140202765910112),(258,386283235017248716576474316831),(262,1148541614333042833),(267,631425590848641303079367680041),(272,9408708775685859410080),(273,16846069893),(280,103366625961301252495368217),(281,9408884418820978442416),(287,136349710721144),(288,103366442541220),(293,17047003262),(294,136903426252824),(298,136901613240344),(299,140200686117036),(303,12953559214),(304,140200551833772),(306,9076662876560906436756),(309,140202632290487),(310,959367887646474397),(311,140200686059680),(314,140200686051478),(317,140200014766233),(320,5172628525528268986031590219702359),(322,9408979010355736076436),(324,117112082825369),(325,1148557009844887672),(326,140202632208556),(327,139654620758117),(330,140203236532417),(332,1148535015921148061),(335,140201625485471),(336,1769972931565568044),(341,101167016550548),(343,76169411045734638318485652),(344,125352446558295),(346,17114800311),(348,846815367816410836262831448086),(350,77078356169943725249060984),(351,5111721881943211162201587488702597),(352,1117016410968490048),(353,828760198709715077),(354,9408969986663806894228),(358,117655797940248),(363,17114833069),(367,14295908485),(374,117108324352147),(375,14430150789),(389,140200686051463),(390,117110270623897),(393,117110606168211),(395,12416639129),(397,16711622839),(398,12953559197),(399,102815344337044),(418,19647332212727234408218646),(443,2040001),(469,628949710843934104761715556556),(481,139104864895072),(524,864796144030818462),(530,215421214167891416913954471967),(601,9408974512256620175567),(620,38387453524891682856165417),(656,125358620745815),(666,16711843966),(668,127557308375089),(771,1117016416941883512),(781,1135037413527748797),(815,1135037413527748780),(820,1648386740299874350),(863,136899398729752),(898,140203236532400),(901,13208337187766832390185),(915,140202833731774),(925,3514655),(943,84628386433217748785111057),(956,3579060197555785949209),(965,3514711),(977,3481959),(980,140203303493808),(1029,15302434965),(1084,13208364209366676987945),(1236,3383639),(1244,140203706269907),(1245,2040039),(1260,4219246330294658315468693994274948),(1262,9150310206077084893214),(1268,257522661258232982507327135769),(1277,2039991),(1287,2039992),(1299,9298230997419579539653),(1302,8781663611061588770958),(1338,2109588495873503591856173706559505),(1349,140203236311206),(1375,9298230997419579539660),(1394,93695551328666361425813529),(1416,9224480046622218576019),(1437,963857191877664901),(1443,13208332683068297371689),(1480,140204712976577),(1502,127008693616775),(1519,11437373174605322436639),(1533,16913301625),(1557,936862535100989575),(1565,136349643218968),(1574,138555109081189),(1588,136354743689336),(1614,7637744768021773295756),(1630,15436906723),(1633,16712122552),(1634,255035295425001063863829135382),(1689,129757943177392),(1742,139104865755256),(1744,2089209),(1758,1860034478551121945),(1800,77078245480481431196590214),(1826,1062963875161702575),(1828,9408956492908697215096),(1835,9408956494009484279928),(1843,84628054391829918900232212),(1882,154485075001366),(1897,15237474523478155927583),(1923,1139547059462455416),(1947,125359358943328),(1951,8377249254085287559378848803184665),(1952,139653278580857)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2728370 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x1bc00580b312a5 0x1ac400c80050b8e 0x1ac4003400b800e 0x640028d9d1312) (w 0xc05280b88033 0x10f430d8e448047 0x62013c00304be 0x1362014c00503ea)) (q (w 0x15c42b98abf0cc2 0x18ec12a88170c2a 0x1c507850b013e 0xa400280191376) (w 0x934507402d8006 0xb60168019005f 0xa400c809f0d7d 0xb600c802d032a))) (q (q (w 0x15cc019c6b10145 0x1400c8007006b 0x77429c83448077 0x944048811707de) (w 0x238c2bd88350c2a 0x149c00380a30142 0xb401489bb0016 0x1431d850b0076)) (q (w 0x78469940298032 0x12a404d84cb144e 0x18ec01486e70756 0x2c29386f10a16) (w 0xec00280191376 0x3c019400b8006 0x2c365800706ee 0x644fd80050032)))) (q (q (q (w 0x60c0be881c800b 0xc158815c800f 0x2e001896d000a 0x3e40880171041) (w 0x1e002817d000e 0x1416681371315 0xa600586ad0033 0x8640a087a91e0d)) (q (w 0x160403a808502d2 0x5f411f898b1b3a 0x108c01480090002 0x702014c00503fa) (w 0x255c142857d0b82 0xb6002801b01f6 0xb4007c005001d 0x6c40e402d800e))) (q (q (w 0x1e003802d059a 0x262c142857d1c91 0x40be823f000a 0x7f401480070012) (w 0x44a003c0050152 0x2a00dc2d7053e 0x4dc4c440298d5a 0x14014898b12a6)) (q (w 0x1de2016c0050152 0x217c1e1803387da 0x144a1898b0036 0x1c01488f11312) (w 0x1e00586b1005a 0x2e04382c51621 0x108c03386ad0021 0x104c0644029800e))))) (q (q (q (q (w 0xb6361814703d2 0x2e361805f0015 0x1405486ab0051 0x4040c382408053) (w 0xd941b0804704c2 0x174136800b02ea 0xb4361814703d2 0x1c014898b0152)) (q (w 0x1421185f5197a 0x147a0400b8006 0x11b4545402d8006 0x217c00d8c4c8077) (w 0x262c01f8976807b 0x1400580070052 0x4e40464007831e 0x92c09c808900fa))) (q (q (w 0x2a40028007121a 0x1484054400b800a 0x5c07480050006 0xa600280070016) (w 0x6ec03980d104ad 0x41403a823300fe 0x1c01489090272 0x1e00280a90016)) (q (w 0x2e2eb8c2b0c0d 0xa3a003c18f000d 0x25c44108947013e 0xa600380050006) (w 0x24c4b680170021 0x5c00c40118006 0x1ab44a940178a4e 0x13d415c89d88033)))) (q (q (q (w 0x26404080011e0e 0x1cec3c587f5034e 0x33143b282f105ee 0xfb45ef81190b32) (w 0x6c2be81e510be 0x24038883f05ae 0x25c12880190002 0x1c0fe8017017e)) (q (w 0x3ec0254019800a 0x1c408894d007f 0x2401f89768087 0x5c00c80430002) (w 0xa400881fd0b02 0x368400b8015000e 0x2a2000c1fd0052 0x2072004c005005e))) (q (q (w 0x94000400f801e 0x60148da10012 0x5c425086031c21 0xb7c111851503c6) (w 0x4bc034826106c2 0x8c15580370256 0x3ec18b830d04ca 0x1c36181e90062)) (q (w 0x2401c800f801e 0x862008c0010052 0xaf4161802b057e 0xaac09582610022) (w 0x9ec0df82650046 0x7a401880fb062e 0x400785270d86 0x4600380290012)))))) (q (q (q (q (q (w 0x3c00885211039 0xc01480010012 0x3c18d8cc2801f 0x601480010d86) (w 0x27c4ab85211315 0x140008821009a 0x13aa007c003000e 0x197c246868f036a)) (q (w 0x12cc4dc84190512 0x83407c87270ce2 0x4c2d7850b0062 0xc00385650ae2) (w 0x189410b40118ae6 0x4c2b984b30022 0x42b285750ae2 0x60018007001e))) (q (q (w 0x440a8da11875 0x60048003001e 0x3464e819b0625 0x15b42bf80a70026) (w 0xc7c0bd81f10a1e 0x3043fc400983a6 0x13d424f800900b6 0xcc009846d10c6)) (q (w 0x185412889e903d6 0x25ec486856d0afe 0x262c4dd83770c76 0x22c1258971005a) (w 0x1c0008021022e 0x29d2004c003000a 0x54a006c00705ee 0x143c24f805b1d6a)))) (q (q (q (w 0x27a4236800d0ff2 0x25ec486861504a2 0x262c4dd83770c76 0x2442181df005a) (w 0x25c40008021022e 0xc00380050116 0xb44fd898a8013 0x26002800911ea)) (q (w 0x25c401680351315 0x14001800912ca 0x429080208013 0xc79b8003000e) (w 0x1c0018020801b 0x25b4019803c801f 0x4004800f1b42 0x23c11040118006))) (q (q (w 0x1fd402d82070632 0x7c08b875f02a6 0x25da009c007063a 0x3b4c118824f0076) (w 0x4c39589a91b7a 0xc7414c828110be 0x812009c0071b42 0x6c4bb885f04a2)) (q (w 0x1c48489891722 0x2424009814901ea 0x4400080091b42 0x36844788001001e) (w 0x4007809d0012 0x240068201001a 0x36841458988801f 0x446d08c688023))))) (q (q (q (q (w 0x3c00680030012 0x8c1778b3a801b 0x9ac137805f0362 0x24240b382750616) (w 0x3e00381e91b42 0x46001804d0215 0xc009cda10a42 0x1e9c0b682a0802b)) (q (w 0x2d1c29486690346 0x1e8c39d870b10f2 0x185457287630eca 0xbd4179870512ee) (w 0x45c4b6897d05e2 0xc003800507da 0x71442f83ed084a 0x36744c483bf003a))) (q (q (w 0x14200bcda1107e 0x26e451682ed05be 0x19c40d781b30356 0x36842d986070e4e) (w 0x1a6c37e4019803a 0x181c3938671055e 0x36842b882c51cae 0x1cac5de8f3e8037)) (q (w 0x35c02f8e6700da 0x84c00b83ed0036 0x23c46ce801910be 0x6dc2ba8011002a) (w 0x40a48da1003a 0x1c211800d0012 0x1a3c16581cc8023 0x9c12b8435086e)))) (q (q (q (w 0x15c430387270ce2 0x5600e850b1b42 0x5406b8eb5039d 0x8444bb87f504a2) (w 0x242408b86e7052a 0xe447889dd0582 0x440748da1003a 0x1342e380090002)) (q (w 0x1e0028007001a 0x32008c57317f5 0x4e00180090026 0x1a3c16582cf0379) (w 0xa3430383110ce2 0xad40f485711cae 0xc40540158a16 0x5402f806d0016))) (q (q (w 0x15d402082130026 0xad40008149003a 0x108c0068009000e 0x2c008800e8017) (w 0x240008149000e 0x2a2000c003001a 0x280010a6a 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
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
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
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
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  intro h28 h36 h42 h56 h58 h59 h64 h100 h108 h110 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2728370 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3921,(R u1 Z6 1),(R u1 Z6 1)⟩,Z813,Z1585,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨(R u100 Z185 100),Z3997,(R u100 Z185 100),(R u100 Z185 100)⟩,Z1016,(R u100 Z1801 100),(R u120 Z2888 120)⟩,⟨⟨Z504,Z4071,Z504,Z504⟩,Z1216,(R u120 (R u100 Z2049 100) 120),(R Z3260 u128 128)⟩,⟨⟨(R Z668 u69 69),Z4158,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1432,(R u110 Z2374 110),Z3668⟩⟩,⟨⟨⟨Z35,Z3939,Z35,Z35⟩,(R u21 (R u1 Z842 1) 21),Z1605,Z2677⟩,⟨⟨Z331,Z4016,Z331,Z331⟩,(R u21 (R Z1059 u5 5) 21),(R (R u100 Z1870 100) u108 108),(R u121 Z2941 121)⟩,⟨⟨Z541,Z4090,Z541,Z541⟩,(R u121 Z1271 121),(R u110 Z2150 110),Z3378⟩,⟨Z745,(R u85 Z1482 85),Z2404,Z3787⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3959,(R u1 Z103 1),(R u1 Z103 1)⟩,Z927,Z1653,(R u100 Z2693 100)⟩,⟨⟨Z405,Z4034,Z405,Z405⟩,(R u85 Z1104 85),(R u101 Z1932 101),(R u121 Z3037 121)⟩,⟨⟨Z560,(R Z4119 u42 42),Z560,Z560⟩,Z1341,(R Z2220 u108 108),Z3495⟩,⟨Z775,Z1519,Z2428,Z3868⟩⟩,⟨⟨⟨Z155,Z3979,Z155,Z155⟩,Z972,(R u100 Z1753 100),Z2806⟩,⟨⟨Z473,Z4052,Z473,Z473⟩,(R u85 Z1158 85),(R u101 Z1995 101),(R u121 Z3144 121)⟩,⟨⟨(R Z613 u108 108),Z4138,(R Z613 u108 108),(R Z613 u108 108)⟩,Z1389,(R u101 Z2320 101),Z3575⟩,⟨Z791,Z1550,Z2568,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3925,(R u1 Z16 1),(R u1 Z16 1)⟩,Z819,Z1589,Z2643⟩,⟨⟨Z247,Z4001,Z247,Z247⟩,Z1026,Z1817,(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z512,Z4076,Z512,Z512⟩,Z1220,(R u120 Z2053 120),Z3319⟩,⟨⟨(R Z693 u46 46),Z4165,(R Z693 u46 46),(R Z693 u46 46)⟩,Z1436,(R u110 Z2378 110),Z3721⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3943,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 (R u65 Z875 65) 85),(R (R Z1629 u28 28) u64 64),(R u100 Z2681 100)⟩,⟨⟨Z344,Z4020,Z344,Z344⟩,(R u85 Z1065 85),(R u101 Z1889 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z545,Z4094,Z545,Z545⟩,Z1288,Z2175,Z3427⟩,⟨Z751,(R u85 Z1493 85),Z2413,Z3821⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3963,(R u65 Z117 65),(R u65 Z117 65)⟩,Z932,(R Z1657 u128 128),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u65 Z437 65),(R Z4039 u42 42),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1108 85),(R u110 (R u101 Z1936 101) 110),(R u121 Z3041 121)⟩,⟨⟨Z565,Z4124,Z565,Z565⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2230,Z3512⟩,⟨Z779,Z1532,(R (R Z2456 u46 46) u64 64),Z3881⟩⟩,⟨⟨⟨Z172,Z3983,Z172,Z172⟩,Z983,Z1758,(R Z2830 u56 56)⟩,⟨⟨Z489,Z4057,Z489,Z489⟩,(R u85 Z1168 85),(R u101 Z1999 101),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩,⟨⟨(R Z617 u108 108),Z4142,(R Z617 u108 108),(R Z617 u108 108)⟩,Z1393,(R u110 Z2359 110),Z3613⟩,⟨Z795,Z1557,Z2586,(R Z3907 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3930,(R u65 Z22 65),(R u65 Z22 65)⟩,Z823,Z1596,Z2647⟩,⟨⟨Z288,Z4006,Z288,Z288⟩,Z1032,(R u100 Z1851 100),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z519,(R Z4082 u42 42),Z519,Z519⟩,(R u120 Z1224 120),(R u120 Z2057 120),Z3325⟩,⟨(R u110 Z701 110),Z1440,Z2382,Z3752⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3947,(R u65 Z68 65),(R u65 Z68 65)⟩,Z908,Z1635,(R u120 (R u100 Z2685 100) 120)⟩,⟨⟨Z363,Z4025,Z363,Z363⟩,(R u85 Z1073 85),(R u101 Z1895 101),(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨Z550,Z4100,Z550,Z550⟩,Z1326,(R (R Z2193 u41 41) u59 59),Z3436⟩,⟨Z757,Z1503,Z2417,Z3854⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3967,(R u65 Z127 65),(R u65 Z127 65)⟩,Z945,(R u101 (R u65 Z1692 65) 101),(R u120 Z2792 120)⟩,⟨⟨(R u65 Z449 65),Z4043,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u85 Z1112 85),(R u110 (R u101 Z1940 101) 110),(R (R (R Z3099 u108 108) u122 122) u128 128)⟩,⟨⟨(R Z589 u28 28),Z4128,(R Z589 u28 28),(R Z589 u28 28)⟩,Z1372,(R u37 Z2291 37),Z3521⟩,⟨Z783,Z1539,(R (R Z2461 u46 46) u64 64),Z3886⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3987,(R u100 Z176 100),(R u100 Z176 100)⟩,Z989,Z1785,(R u120 Z2840 120)⟩,⟨⟨Z496,Z4062,Z496,Z496⟩,Z1182,Z2026,Z3211⟩,⟨⟨Z645,Z4147,Z645,Z645⟩,Z1424,(R u110 Z2366 110),Z3618⟩,⟨Z805,Z1562,(R Z2592 u122 122),Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3934,(R u65 Z27 65),(R u65 Z27 65)⟩,Z827,Z1600,Z2662⟩,⟨⟨Z300,Z4012,Z300,Z300⟩,Z1039,(R (R u100 Z1866 100) u108 108),(R u121 Z2937 121)⟩,⟨⟨Z531,Z4086,Z531,Z531⟩,(R u120 Z1228 120),(R u121 Z2102 121),Z3339⟩,⟨(R u110 Z713 110),(R u21 Z1449 21),Z2389,Z3762⟩⟩,⟨⟨⟨Z87,Z3952,Z87,Z87⟩,Z923,Z1643,(R u100 Z2689 100)⟩,⟨⟨Z401,Z4029,Z401,Z401⟩,(R u21 Z1078 21),(R u101 (R Z1904 u69 69) 101),(R u121 Z3027 121)⟩,⟨⟨Z556,(R Z4115 u42 42),Z556,Z556⟩,(R Z1337 u122 122),Z2214,Z3458⟩,⟨Z771,Z1513,Z2424,Z3862⟩⟩,⟨⟨⟨Z139,Z3972,Z139,Z139⟩,Z968,(R u100 Z1749 100),Z2796⟩,⟨⟨Z460,Z4048,Z460,Z460⟩,(R u21 Z1142 21),(R u37 Z1970 37),(R u121 Z3132 121)⟩,⟨⟨Z597,Z4133,Z597,Z597⟩,Z1385,(R u110 (R u101 Z2311 101) 110),Z3550⟩,⟨Z787,Z1543,(R (R Z2486 u108 108) u128 128),Z3898⟩⟩,⟨⟨⟨Z181,Z3991,Z181,Z181⟩,(R Z1011 u28 28),(R u100 Z1797 100),Z2850⟩,⟨⟨Z500,Z4066,Z500,Z500⟩,(R Z1205 u56 56),(R u120 Z2045 120),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z656,Z4152,Z656,Z656⟩,Z1428,(R u110 Z2370 110),Z3649⟩,⟨Z809,Z1580,Z2613,Z3917⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3922,(R u1 Z7 1),(R u1 Z7 1)⟩,Z814,Z1586,Z2630⟩,⟨⟨(R u100 Z186 100),Z3998,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1017,Z1808,(R u120 Z2889 120)⟩,⟨⟨Z505,Z4072,Z505,Z505⟩,(R u120 Z1217 120),(R u100 Z2050 100),(R Z3261 u128 128)⟩,⟨⟨(R Z669 u69 69),Z4159,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1433,(R u110 Z2375 110),Z3670⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3940,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 (R u65 Z862 65) 85),Z1606,(R u120 Z2678 120)⟩,⟨⟨Z333,Z4017,Z333,Z333⟩,(R u85 Z1060 85),(R u37 Z1874 37),(R u121 Z2942 121)⟩,⟨⟨Z542,Z4091,Z542,Z542⟩,(R u121 Z1274 121),(R u110 Z2161 110),Z3388⟩,⟨Z747,(R u85 Z1487 85),Z2409,Z3789⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3960,(R u1 Z104 1),(R u1 Z104 1)⟩,Z929,(R Z1654 u128 128),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z406,Z4035,Z406,Z406⟩,(R u85 Z1105 85),(R u110 (R u101 Z1933 101) 110),(R u121 Z3038 121)⟩,⟨⟨Z561,(R Z4121 u42 42),Z561,Z561⟩,Z1358,(R Z2221 u108 108),Z3501⟩,⟨Z776,Z1527,Z2430,Z3874⟩⟩,⟨⟨⟨Z158,Z3980,Z158,Z158⟩,Z979,(R u100 Z1754 100),Z2823⟩,⟨⟨(R Z483 u42 42),(R Z4054 u42 42),(R Z483 u42 42),(R Z483 u42 42)⟩,(R u85 Z1159 85),(R u101 Z1996 101),(R u121 Z3150 121)⟩,⟨⟨(R Z614 u108 108),Z4139,(R Z614 u108 108),(R Z614 u108 108)⟩,Z1390,(R u101 Z2322 101),Z3577⟩,⟨Z792,Z1551,Z2570,Z3903⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3926,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z820,Z1591,Z2644⟩,⟨⟨(R Z270 u5 5),Z4002,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1027,(R u100 Z1845 100),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z515,Z4077,Z515,Z515⟩,(R u120 Z1221 120),(R u120 (R u100 Z2054 100) 120),Z3321⟩,⟨⟨(R Z694 u46 46),Z4166,(R Z694 u46 46),(R Z694 u46 46)⟩,Z1437,(R u110 Z2379 110),Z3722⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3944,(R u65 Z64 65),(R u65 Z64 65)⟩,Z883,(R (R Z1631 u28 28) u64 64),Z2682⟩,⟨⟨Z346,Z4021,Z346,Z346⟩,(R u85 Z1066 85),(R u101 Z1890 101),(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z546,Z4097,Z546,Z546⟩,(R (R Z1309 u25 25) u28 28),Z2179,Z3432⟩,⟨Z753,Z1496,Z2414,Z3823⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3964,(R u65 Z118 65),(R u65 Z118 65)⟩,Z933,(R Z1658 u128 128),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u65 Z441 65),Z4040,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1109 85),(R u101 Z1937 101),Z3052⟩,⟨⟨Z574,Z4125,Z574,Z574⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2233,Z3515⟩,⟨Z780,Z1533,(R (R Z2458 u46 46) u64 64),Z3883⟩⟩,⟨⟨⟨Z173,Z3984,Z173,Z173⟩,Z984,Z1763,(R u120 Z2837 120)⟩,⟨⟨Z491,Z4058,Z491,Z491⟩,(R u85 Z1169 85),Z2009,(R u110 Z3194 110)⟩,⟨⟨Z618,Z4143,Z618,Z618⟩,Z1421,(R u110 Z2361 110),Z3614⟩,⟨Z796,Z1558,(R Z2588 u122 122),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3931,(R u65 Z23 65),(R u65 Z23 65)⟩,Z824,Z1597,Z2649⟩,⟨⟨Z289,Z4007,Z289,Z289⟩,Z1036,(R u100 Z1856 100),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z520,Z4083,Z520,Z520⟩,Z1225,(R u121 Z2093 121),Z3327⟩,⟨Z702,Z1441,Z2383,Z3756⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3948,(R u65 Z69 65),(R u65 Z69 65)⟩,Z920,Z1637,(R u120 Z2686 120)⟩,⟨⟨Z388,Z4026,Z388,Z388⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1896 101),(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z551,Z4101,Z551,Z551⟩,Z1328,(R (R Z2194 u41 41) u59 59),Z3437⟩,⟨Z758,Z1504,Z2418,Z3858⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3968,(R u65 Z128 65),(R u65 Z128 65)⟩,Z946,(R u101 (R u65 Z1698 65) 101),(R u120 Z2793 120)⟩,⟨⟨(R u65 Z450 65),Z4044,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u21 Z1130 21),(R u101 Z1941 101),(R (R (R Z3101 u108 108) u122 122) u128 128)⟩,⟨⟨(R Z590 u28 28),Z4130,(R Z590 u28 28),(R Z590 u28 28)⟩,Z1373,(R u110 (R u101 Z2304 101) 110),Z3524⟩,⟨Z784,Z1540,(R u110 Z2463 110),Z3895⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3988,(R u100 Z177 100),(R u100 Z177 100)⟩,Z995,(R Z1787 u36 36),(R u120 Z2841 120)⟩,⟨⟨Z497,Z4063,Z497,Z497⟩,Z1187,(R u100 Z2042 100),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z647,Z4148,Z647,Z647⟩,Z1425,(R u110 Z2367 110),Z3619⟩,⟨Z806,Z1563,(R Z2593 u122 122),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3935,(R u65 Z31 65),(R u65 Z31 65)⟩,Z829,Z1602,(R u120 Z2674 120)⟩,⟨⟨Z308,Z4013,Z308,Z308⟩,Z1040,(R u100 Z1867 100),(R u121 Z2938 121)⟩,⟨⟨Z532,Z4087,Z532,Z532⟩,Z1229,(R u121 Z2106 121),Z3341⟩,⟨(R u110 Z717 110),(R u85 Z1475 85),Z2390,Z3763⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3953,(R u1 Z90 1),(R u1 Z90 1)⟩,Z924,Z1644,(R u120 (R u100 Z2690 100) 120)⟩,⟨⟨Z402,Z4031,Z402,Z402⟩,(R u21 Z1080 21),Z1905,(R u121 Z3028 121)⟩,⟨⟨Z557,(R Z4116 u42 42),Z557,Z557⟩,(R Z1338 u122 122),(R Z2217 u108 108),Z3465⟩,⟨Z772,Z1514,Z2425,Z3863⟩⟩,⟨⟨⟨Z141,Z3973,Z141,Z141⟩,Z969,(R u100 Z1750 100),Z2797⟩,⟨⟨Z462,Z4049,Z462,Z462⟩,(R u21 Z1144 21),(R u101 Z1985 101),(R u121 Z3137 121)⟩,⟨⟨Z599,Z4134,Z599,Z599⟩,Z1386,(R u101 Z2313 101),Z3563⟩,⟨Z788,Z1544,(R u121 Z2516 121),Z3899⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3992,(R u100 Z182 100),(R u100 Z182 100)⟩,(R Z1013 u28 28),(R u100 Z1798 100),Z2852⟩,⟨⟨Z501,(R Z4068 u42 42),Z501,Z501⟩,Z1213,Z2046,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z657,Z4153,Z657,Z657⟩,Z1429,(R u110 Z2371 110),Z3651⟩,⟨Z810,Z1582,(R (R Z2616 u49 49) u59 59),Z3918⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3923,(R u1 Z10 1),(R u1 Z10 1)⟩,Z815,Z1587,Z2641⟩,⟨⟨(R u100 Z187 100),Z3999,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1018,Z1809,(R u120 Z2891 120)⟩,⟨⟨Z506,Z4073,Z506,Z506⟩,(R u120 Z1218 120),(R u120 Z2051 120),(R Z3262 u128 128)⟩,⟨⟨(R Z670 u69 69),Z4160,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1434,(R u110 Z2376 110),Z3716⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3941,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 (R u65 Z868 65) 85),(R Z1627 u28 28),(R u120 (R u100 Z2679 100) 120)⟩,⟨⟨Z334,Z4018,Z334,Z334⟩,(R u85 Z1062 85),(R u37 Z1878 37),(R u121 Z2943 121)⟩,⟨⟨Z543,Z4092,Z543,Z543⟩,(R u121 Z1277 121),(R (R Z2167 u108 108) u122 122),Z3417⟩,⟨Z748,(R u85 Z1488 85),Z2411,Z3792⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3961,(R u65 Z115 65),(R u65 Z115 65)⟩,Z930,(R Z1655 u128 128),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u1 Z411 1),Z4036,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1106 85),(R u101 Z1934 101),(R u121 Z3039 121)⟩,⟨⟨Z563,(R Z4122 u42 42),Z563,Z563⟩,(R (R Z1362 u25 25) u28 28),Z2222,Z3508⟩,⟨Z777,Z1529,Z2432,Z3875⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3981,(R Z163 u36 36),(R Z163 u36 36)⟩,Z980,Z1755,Z2824⟩,⟨⟨(R Z484 u42 42),Z4055,(R Z484 u42 42),(R Z484 u42 42)⟩,(R u85 Z1166 85),(R u101 Z1997 101),Z3155⟩,⟨⟨(R Z615 u108 108),Z4140,(R Z615 u108 108),(R Z615 u108 108)⟩,Z1391,(R u110 Z2356 110),Z3578⟩,⟨Z793,Z1553,Z2579,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3927,(R u65 Z19 65),(R u65 Z19 65)⟩,Z821,Z1592,Z2645⟩,⟨⟨Z284,Z4003,Z284,Z284⟩,Z1029,(R u100 Z1847 100),(R u120 Z2908 120)⟩,⟨⟨Z516,Z4078,Z516,Z516⟩,Z1222,(R u100 Z2055 100),Z3322⟩,⟨⟨(R Z695 u46 46),Z4167,(R Z695 u46 46),(R Z695 u46 46)⟩,Z1438,(R u110 Z2380 110),Z3724⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3945,(R u65 Z65 65),(R u65 Z65 65)⟩,Z896,(R (R Z1632 u28 28) u64 64),(R u100 Z2683 100)⟩,⟨⟨(R Z352 u69 69),(R Z4023 u42 42),(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1068 85),(R u101 Z1891 101),(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨Z547,Z4098,Z547,Z547⟩,Z1319,Z2188,Z3433⟩,⟨Z755,Z1500,Z2415,Z3825⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3965,(R u65 Z125 65),(R u65 Z125 65)⟩,Z934,Z1659,(R u120 Z2790 120)⟩,⟨⟨(R u65 Z443 65),Z4041,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1110 85),(R u101 Z1938 101),(R (R (R Z3077 u28 28) u59 59) u64 64)⟩,⟨⟨(R Z586 u28 28),Z4126,(R Z586 u28 28),(R Z586 u28 28)⟩,(R (R Z1366 u28 28) u59 59),Z2242,Z3517⟩,⟨Z781,Z1537,(R (R Z2459 u46 46) u64 64),Z3884⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3985,(R u100 Z174 100),(R u100 Z174 100)⟩,Z985,Z1765,(R u120 Z2838 120)⟩,⟨⟨Z492,Z4059,Z492,Z492⟩,(R u85 Z1170 85),Z2011,(R u110 Z3204 110)⟩,⟨⟨Z621,Z4145,Z621,Z621⟩,Z1422,(R u110 Z2362 110),Z3615⟩,⟨Z797,Z1559,(R Z2589 u122 122),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3932,(R u65 Z25 65),(R u65 Z25 65)⟩,Z825,Z1598,Z2651⟩,⟨⟨(R Z297 u69 69),Z4008,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1037,(R u100 Z1860 100),(R u121 Z2935 121)⟩,⟨⟨Z521,Z4084,Z521,Z521⟩,(R u120 Z1226 120),(R u121 Z2096 121),Z3328⟩,⟨(R u110 Z707 110),Z1444,Z2387,Z3758⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3950 u42 42),(R u65 Z70 65),(R u65 Z70 65)⟩,Z921,Z1638,(R u100 Z2687 100)⟩,⟨⟨Z396,Z4027,Z396,Z396⟩,Z1076,(R u101 Z1898 101),(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨Z554,Z4102,Z554,Z554⟩,Z1331,(R Z2195 u59 59),Z3439⟩,⟨Z761,Z1511,Z2420,Z3860⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3970 u42 42),(R u65 Z129 65),(R u65 Z129 65)⟩,Z959,(R u101 (R u65 Z1703 65) 101),(R u120 Z2794 120)⟩,⟨⟨Z455,Z4045,Z455,Z455⟩,(R u21 Z1131 21),Z1958,(R (R Z3102 u108 108) u122 122)⟩,⟨⟨(R Z591 u28 28),Z4131,(R Z591 u28 28),(R Z591 u28 28)⟩,Z1375,(R u110 (R u101 Z2307 101) 110),Z3545⟩,⟨Z785,Z1541,(R u110 Z2465 110),Z3896⟩⟩,⟨⟨⟨Z178,Z3989,Z178,Z178⟩,Z996,(R Z1788 u36 36),(R u120 Z2842 120)⟩,⟨⟨Z498,Z4064,Z498,Z498⟩,Z1193,(R u120 (R u100 Z2043 100) 120),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z648,Z4149,Z648,Z648⟩,Z1426,(R u110 Z2368 110),Z3620⟩,⟨Z807,Z1571,Z2594,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3937,(R u65 Z32 65),(R u65 Z32 65)⟩,Z830,Z1603,Z2675⟩,⟨⟨Z309,Z4014,Z309,Z309⟩,Z1041,(R (R u100 Z1868 100) u108 108),(R u121 Z2939 121)⟩,⟨⟨Z538,Z4088,Z538,Z538⟩,(R u121 Z1265 121),(R u121 Z2109 121),Z3352⟩,⟨Z718,(R u85 Z1478 85),Z2392,Z3764⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3956,(R u1 Z91 1),(R u1 Z91 1)⟩,Z925,Z1646,(R u120 Z2691 120)⟩,⟨⟨Z403,Z4032,Z403,Z403⟩,(R u21 Z1081 21),(R u37 Z1909 37),(R u121 Z3029 121)⟩,⟨⟨Z558,(R Z4117 u42 42),Z558,Z558⟩,(R Z1339 u122 122),(R Z2218 u108 108),Z3467⟩,⟨Z773,Z1515,Z2426,Z3864⟩⟩,⟨⟨⟨Z149,Z3974,Z149,Z149⟩,Z970,(R u100 Z1751 100),Z2798⟩,⟨⟨Z470,Z4050,Z470,Z470⟩,(R u85 Z1156 85),(R u101 Z1986 101),(R u121 Z3138 121)⟩,⟨⟨Z605,Z4135,Z605,Z605⟩,Z1387,(R u101 Z2316 101),Z3564⟩,⟨Z789,Z1545,Z2537,Z3900⟩⟩,⟨⟨⟨(R u100 Z183 100),(R Z3995 u42 42),(R u100 Z183 100),(R u100 Z183 100)⟩,(R Z1014 u28 28),(R u100 Z1799 100),Z2858⟩,⟨⟨Z502,Z4069,Z502,Z502⟩,Z1214,(R u120 Z2047 120),(R Z3258 u128 128)⟩,⟨⟨(R Z665 u69 69),Z4156,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1430,(R u110 Z2372 110),Z3663⟩,⟨Z811,Z1583,(R (R Z2618 u49 49) u59 59),Z3919⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3924,(R u1 Z11 1),(R u1 Z11 1)⟩,Z817,Z1588,Z2642⟩,⟨⟨Z188,Z4000,Z188,Z188⟩,Z1019,Z1811,(R u120 Z2901 120)⟩,⟨⟨Z507,Z4074,Z507,Z507⟩,Z1219,Z2052,Z3263⟩,⟨⟨Z671,Z4161,Z671,Z671⟩,Z1435,(R u110 Z2377 110),Z3719⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3942,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 (R u65 Z873 65) 85),(R (R Z1628 u28 28) u64 64),(R u120 Z2680 120)⟩,⟨⟨Z335,Z4019,Z335,Z335⟩,(R u85 Z1064 85),(R u37 (R Z1888 u5 5) 37),(R u121 Z2944 121)⟩,⟨⟨Z544,Z4093,Z544,Z544⟩,Z1282,Z2170,Z3418⟩,⟨Z749,(R u85 Z1490 85),Z2412,Z3820⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3962,(R u65 Z116 65),(R u65 Z116 65)⟩,Z931,(R Z1656 u128 128),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u65 Z434 65),Z4037,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1107 85),(R u101 Z1935 101),(R u121 Z3040 121)⟩,⟨⟨Z564,(R Z4123 u42 42),Z564,Z564⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2229,Z3510⟩,⟨Z778,Z1530,Z2435,Z3880⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3982,(R Z164 u36 36),(R Z164 u36 36)⟩,Z982,Z1757,(R Z2829 u56 56)⟩,⟨⟨Z488,Z4056,Z488,Z488⟩,(R u85 Z1167 85),(R u101 Z1998 101),Z3158⟩,⟨⟨(R Z616 u108 108),Z4141,(R Z616 u108 108),(R Z616 u108 108)⟩,Z1392,(R u110 Z2358 110),Z3579⟩,⟨Z794,Z1554,Z2583,Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3929 u42 42),(R u65 Z21 65),(R u65 Z21 65)⟩,Z822,Z1595,Z2646⟩,⟨⟨Z287,Z4004,Z287,Z287⟩,Z1030,(R u100 Z1848 100),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z518,(R Z4081 u42 42),Z518,Z518⟩,(R u120 Z1223 120),(R u120 (R u100 Z2056 100) 120),Z3323⟩,⟨(R Z697 u46 46),Z1439,(R u110 Z2381 110),Z3727⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3946,(R u65 Z67 65),(R u65 Z67 65)⟩,Z899,Z1634,(R u120 Z2684 120)⟩,⟨⟨Z359,Z4024,Z359,Z359⟩,(R u85 Z1069 85),(R u101 Z1894 101),(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z548,Z4099,Z548,Z548⟩,Z1325,(R (R Z2191 u41 41) u59 59),Z3434⟩,⟨Z756,Z1501,Z2416,Z3830⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3966,(R u65 Z126 65),(R u65 Z126 65)⟩,Z936,(R u37 (R u1 Z1672 1) 37),(R u120 Z2791 120)⟩,⟨⟨(R u65 Z447 65),Z4042,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u85 Z1111 85),(R u110 (R u101 Z1939 101) 110),Z3087⟩,⟨⟨(R Z588 u28 28),Z4127,(R Z588 u28 28),(R Z588 u28 28)⟩,(R (R Z1367 u25 25) u59 59),(R (R Z2247 u36 36) u42 42),Z3519⟩,⟨Z782,Z1538,(R Z2460 u64 64),Z3885⟩⟩,⟨⟨⟨Z175,Z3986,Z175,Z175⟩,Z988,Z1782,(R u120 Z2839 120)⟩,⟨⟨Z495,Z4060,Z495,Z495⟩,Z1180,Z2020,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z622,Z4146,Z622,Z622⟩,Z1423,(R u110 Z2365 110),Z3616⟩,⟨Z804,Z1560,(R Z2591 u122 122),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3933,(R u65 Z26 65),(R u65 Z26 65)⟩,Z826,Z1599,Z2656⟩,⟨⟨(R Z298 u69 69),Z4011,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1038,(R (R u100 Z1865 100) u108 108),(R u121 Z2936 121)⟩,⟨⟨Z522,Z4085,Z522,Z522⟩,(R u120 Z1227 120),(R u121 Z2100 121),Z3333⟩,⟨(R u110 Z710 110),Z1445,Z2388,Z3760⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3951,(R u65 Z71 65),(R u65 Z71 65)⟩,Z922,Z1640,Z2688⟩,⟨⟨Z400,Z4028,Z400,Z400⟩,(R u21 Z1077 21),(R u101 Z1901 101),(R u121 Z3026 121)⟩,⟨⟨Z555,(R Z4114 u42 42),Z555,Z555⟩,(R Z1336 u122 122),(R (R Z2196 u41 41) u59 59),Z3452⟩,⟨Z766,Z1512,Z2421,Z3861⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3971,(R u65 Z130 65),(R u65 Z130 65)⟩,Z967,(R u101 (R u65 Z1704 65) 101),(R u120 Z2795 120)⟩,⟨⟨Z459,Z4047,Z459,Z459⟩,(R u21 Z1132 21),(R u37 Z1960 37),(R (R (R Z3104 u108 108) u122 122) u128 128)⟩,⟨⟨Z596,Z4132,Z596,Z596⟩,Z1384,(R u110 (R u101 Z2310 101) 110),Z3547⟩,⟨Z786,Z1542,(R u110 Z2476 110),Z3897⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3990,(R u100 Z180 100),(R u100 Z180 100)⟩,Z999,(R u100 Z1796 100),Z2849⟩,⟨⟨Z499,Z4065,Z499,Z499⟩,Z1199,(R u100 Z2044 100),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z650,Z4151,Z650,Z650⟩,Z1427,(R u110 Z2369 110),Z3645⟩,⟨Z808,Z1572,Z2601,Z3916⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3938,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 (R u1 Z836 1) 21),Z1604,(R u100 Z2676 100)⟩,⟨⟨(R Z323 u5 5),Z4015,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1049 21),(R (R u100 Z1869 100) u108 108),(R u121 Z2940 121)⟩,⟨⟨Z539,Z4089,Z539,Z539⟩,(R u121 Z1268 121),Z2112,Z3359⟩,⟨Z724,(R u85 Z1481 85),Z2401,Z3784⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3958,(R u1 Z101 1),(R u1 Z101 1)⟩,Z926,Z1649,(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨Z404,Z4033,Z404,Z404⟩,(R u85 Z1103 85),(R u37 Z1915 37),(R u121 Z3036 121)⟩,⟨⟨Z559,(R Z4118 u42 42),Z559,Z559⟩,(R Z1340 u122 122),(R Z2219 u108 108),Z3488⟩,⟨Z774,Z1516,Z2427,Z3866⟩⟩,⟨⟨⟨Z152,Z3978,Z152,Z152⟩,Z971,(R u100 Z1752 100),Z2804⟩,⟨⟨Z471,Z4051,Z471,Z471⟩,(R u85 Z1157 85),(R u101 Z1987 101),(R u121 Z3143 121)⟩,⟨⟨Z612,Z4136,Z612,Z612⟩,Z1388,(R u101 Z2317 101),Z3572⟩,⟨Z790,Z1547,Z2541,Z3901⟩⟩,⟨⟨⟨Z184,(R Z3996 u42 42),Z184,Z184⟩,(R Z1015 u28 28),(R u100 Z1800 100),(R u120 Z2886 120)⟩,⟨⟨Z503,Z4070,Z503,Z503⟩,(R u120 Z1215 120),(R u100 Z2048 100),(R Z3259 u128 128)⟩,⟨⟨(R Z666 u69 69),Z4157,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1431,(R u110 Z2373 110),Z3665⟩,⟨Z812,Z1584,(R Z2619 u59 59),Z3920⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
