import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2726544 : Store4 := (node (node (node (node (node (lf 155655) (lf 12550856883) (lf 9003056068993060733092) (lf 155655)) (node (lf 1543675923) (lf 103916399665309) (lf 2056419) (lf 1543675923)) (node (lf 999903581619536014) (lf 1876165) (lf 9408965512754617893054) (lf 999903581619536014)) (node (lf 8560081976655523119240) (lf 14161584277) (lf 3309933) (lf 8560081976655523119240))) (node (node (lf 2617319431) (lf 1499191) (lf 9076870067985174806694) (lf 2617319431)) (node (lf 10537312389) (lf 69823350956091) (lf 2007269) (lf 10537312389)) (node (lf 105563922071696) (lf 745549) (lf 3227913) (lf 105563922071696)) (node (lf 11879686309) (lf 14967070875) (lf 138548129792016) (lf 11879686309))) (node (node (lf 2751537157) (lf 106115288703145) (lf 139104127393965) (lf 2751537157)) (node (lf 2214780937) (lf 140200686117039) (lf 17114816731) (lf 2214780937)) (node (lf 810742502202318980) (lf 15906611405) (lf 3326251) (lf 810742502202318980)) (node (lf 11879702695) (lf 1826911) (lf 1474612) (lf 11879702695))) (node (node (lf 918828892453707908) (lf 68723839311931) (lf 1007715) (lf 918828892453707908)) (node (lf 88521223397525) (lf 141300197744817) (lf 9445872513900345131196) (lf 88521223397525)) (node (lf 127004935774343) (lf 14966972559) (lf 3162443) (lf 127004935774343)) (node (lf 11215908654132681342992) (lf 6174670880) (lf 2064508) (lf 11215908654132681342992)))) (node (node (node (lf 1089541) (lf 522450545680990244) (lf 61029808365639) (lf 1089541)) (node (lf 14161207443) (lf 106115557138589) (lf 1859763) (lf 14161207443)) (node (lf 4362346525) (lf 15369543813) (lf 17249042624) (lf 4362346525)) (node (lf 483373) (lf 1098999269451923604) (lf 3285391) (lf 483373))) (node (node (lf 4765048839) (lf 34088551759894) (lf 7047274537) (lf 4765048839)) (node (lf 1237015) (lf 69823216705591) (lf 17114783927) (lf 1237015)) (node (lf 55528894308389) (lf 1794253) (lf 3195173) (lf 55528894308389)) (node (lf 12684992677) (lf 6241869853) (lf 100066027552796) (lf 12684992677))) (node (node (lf 9731907719) (lf 105565532881064) (lf 69826438291535) (lf 9731907719)) (node (lf 2147647496) (lf 17114325179) (lf 68726792364093) (lf 2147647496)) (node (lf 30239724216359) (lf 1695823) (lf 3227955) (lf 30239724216359)) (node (lf 12819226791) (lf 1040479) (lf 126456051843126) (lf 12819226791))) (node (node (lf 13892722831) (lf 68723839311925) (lf 811059) (lf 13892722831)) (node (lf 121506572230797) (lf 141300197728433) (lf 9445872510601273245884) (lf 121506572230797)) (node (lf 1384489) (lf 5436465169) (lf 3293515) (lf 1384489)) (node (lf 106114751766697) (lf 1876069) (lf 106114751766697) (lf 106114751766697)))) (node (node (node (lf 2483200005) (lf 99517816152213) (lf 495453140528414758) (lf 2483200005)) (node (lf 3556941843) (lf 139101174472861) (lf 958565) (lf 3556941843)) (node (lf 4362346513) (lf 1468229558850871302) (lf 3227907) (lf 4362346513)) (node (lf 12483674284) (lf 6308905030) (lf 3187075) (lf 12483674284))) (node (node (lf 11208351879) (lf 9076653869361651925158) (lf 15638257833) (lf 11208351879)) (node (lf 188423) (lf 11732696719070832541742) (lf 8389615707) (lf 188423)) (node (lf 10773348923201055662084) (lf 5436448837) (lf 3227943) (lf 10773348923201055662084)) (node (lf 15906218125) (lf 12839492372788972978204) (lf 100066832859176) (lf 15906218125))) (node (node (lf 11342585993) (lf 16845873339) (lf 140203773452495) (lf 11342585993)) (node (lf 12550643867) (lf 17114325167) (lf 563017030879117372) (lf 12550643867)) (node (lf 56628540203047) (lf 6375989319) (lf 3309887) (lf 56628540203047)) (node (lf 16040452239) (lf 17114587355) (lf 126456722931776) (lf 16040452239))) (node (node (lf 927837190414786694) (lf 33538661785629) (lf 2056437) (lf 927837190414786694)) (node (lf 8117414155484147122316) (lf 9445602264933595545760) (lf 69827176546366) (lf 8117414155484147122316)) (node (lf 26940786647049) (lf 14027432081) (lf 3244369) (lf 26940786647049)) (node (lf 3691421747) (lf 4280131071041755185188) (lf 3691421747) (lf 3691421747)))) (node (node (node (lf 11074117765) (lf 9002857885867424759956) (lf 9076870068535266394278) (lf 11074117765)) (node (lf 10182836931262867980292) (lf 139100905906333) (lf 7852564533) (lf 10182836931262867980292)) (node (lf 10805813393) (lf 1630405) (lf 3326211) (lf 10805813393)) (node (lf 7315267629) (lf 1794139) (lf 92368640737296) (lf 7315267629))) (node (node (lf 1122313) (lf 9076653868811560468630) (lf 1639370194458083372) (lf 1122313)) (node (lf 12282159251) (lf 106115691372719) (lf 13946306041455445753914) (lf 12282159251)) (node (lf 125906229469349) (lf 6241755205) (lf 3195179) (lf 125906229469349)) (node (lf 7449485359) (lf 14832738461) (lf 100067638165556) (lf 7449485359))) (node (node (lf 95118293049477) (lf 9224227824150620029082) (lf 139654017433774) (lf 95118293049477)) (node (lf 1286173) (lf 35738289045536) (lf 141304224653501) (lf 1286173)) (node (lf 100617059377319) (lf 14027448463) (lf 3342661) (lf 100617059377319)) (node (lf 35737416605737) (lf 6308986960) (lf 138553766936676) (lf 35737416605737))) (node (node (lf 7674638247921714299016) (lf 95507501207548606221221916) (lf 2056439) (lf 7674638247921714299016)) (node (lf 12819062935) (lf 1613893) (lf 9445881521099734106302) (lf 12819062935)) (node (lf 97318121824421) (lf 1794259) (lf 3342685) (lf 97318121824421)) (node (lf 11289668611578937106450) (lf 130307497435301) (lf 11289668611578937106450) (lf 11289668611578937106450))))) (node (node (node (node (lf 141838207991812) (lf 12282388627) (lf 9003074085041038983332) (lf 141838207991812)) (node (lf 10134659219) (lf 139100906021045) (lf 2056403) (lf 10134659219)) (node (lf 999903581216882830) (lf 1613957) (lf 141304359002305) (lf 999903581216882830)) (node (lf 8560118005452542083208) (lf 1810629) (lf 3342701) (lf 8560118005452542083208))) (node (node (lf 4764803079) (lf 34088551858214) (lf 1908841) (lf 4764803079)) (node (lf 12147990677) (lf 35738356211759) (lf 16443547829) (lf 12147990677)) (node (lf 1351717) (lf 745551) (lf 3326217) (lf 1351717)) (node (lf 12685025453) (lf 9224371956933029675162) (lf 139647641436176) (lf 12685025453))) (node (node (lf 2751602697) (lf 105565532897460) (lf 130307430383788) (lf 2751602697)) (node (lf 2147663892) (lf 17114341567) (lf 17114816699) (lf 2147663892)) (node (lf 1026915284316102788) (lf 14832738445) (lf 3178801) (lf 1026915284316102788)) (node (lf 12819243183) (lf 778331) (lf 139650057355316) (lf 12819243183))) (node (node (lf 9731956871) (lf 68723570860085) (lf 1007699) (lf 9731956871)) (node (lf 121506840682651) (lf 141300197744801) (lf 9445872513900345000124) (lf 121506840682651)) (node (lf 100617059360903) (lf 16040714383) (lf 3195211) (lf 100617059360903)) (node (lf 106114751783081) (lf 6913040483) (lf 2080894) (lf 106114751783081)))) (node (node (node (lf 1409359877) (lf 522450545680990228) (lf 56631493189671) (lf 1409359877)) (node (lf 7748434236364146507923) (lf 139101174472885) (lf 1728691) (lf 7748434236364146507923)) (node (lf 270365) (lf 1630279) (lf 3162371) (lf 270365)) (node (lf 163831125229612) (lf 6376022087) (lf 3309935) (lf 163831125229612))) (node (node (lf 10134560903) (lf 101717107859607) (lf 7047258153) (lf 10134560903)) (node (lf 3691175955) (lf 69823216672815) (lf 16577781943) (lf 3691175955)) (node (lf 55528088969221) (lf 1794255) (lf 3227941) (lf 55528088969221)) (node (lf 11611185293) (lf 8389369933) (lf 105563585773596) (lf 11611185293))) (node (node (lf 11342520455) (lf 4228358203) (lf 69826438291503) (lf 11342520455)) (node (lf 1269787) (lf 12819292335) (lf 563017031416119388) (lf 1269787)) (node (lf 30239321546759) (lf 5436465223) (lf 3178813) (lf 30239321546759)) (node (lf 11745419407) (lf 8523604047) (lf 1490998) (lf 11745419407))) (node (node (lf 113811198713999) (lf 35738221912093) (lf 679987) (lf 113811198713999)) (node (lf 6936696433977169445004) (lf 141300197695665) (lf 2089087) (lf 6936696433977169445004)) (node (lf 26940786663461) (lf 5436448785) (lf 3342667) (lf 26940786663461)) (node (lf 106114751766673) (lf 4280131071041755430980) (lf 106114751766673) (lf 106114751766673)))) (node (node (node (lf 4630683653) (lf 101716973625493) (lf 468430992672604198) (lf 4630683653)) (node (lf 1946329093) (lf 103915996946589) (lf 958517) (lf 1946329093)) (node (lf 270353) (lf 15503843527) (lf 3252619) (lf 270353)) (node (lf 1417261) (lf 6308904982) (lf 3219847) (lf 1417261))) (node (node (lf 11208417415) (lf 9076653869361651925142) (lf 15638241449) (lf 11208417415)) (node (lf 450583) (lf 106115691405495) (lf 8389615675) (lf 450583)) (node (lf 99517413531813) (lf 6241787981) (lf 3309863) (lf 99517413531813)) (node (lf 1433647) (lf 16980353243) (lf 105564391079976) (lf 1433647))) (node (node (lf 86321394720901) (lf 16845889723) (lf 140203773452463) (lf 86321394720901)) (node (lf 14698127515) (lf 1581121) (lf 563013732344234044) (lf 14698127515)) (node (lf 56628540137479) (lf 7449731143) (lf 3326271) (lf 56628540137479)) (node (lf 8781505959783715618958) (lf 17114587343) (lf 1572928) (lf 8781505959783715618958))) (node (node (lf 44533509398537) (lf 68723570810925) (lf 2007267) (lf 44533509398537)) (node (lf 8117414157133615890572) (lf 9445602264933595480224) (lf 69827176415294) (lf 8117414157133615890572)) (node (lf 468400752277372964) (lf 1728595) (lf 3293521) (lf 468400752277372964)) (node (lf 3959857203) (lf 128108474425509) (lf 3959857203) (lf 3959857203)))) (node (node (node (lf 11074183301) (lf 9002839869819446395028) (lf 8781695141208057757862) (lf 11074183301)) (node (lf 10537312403) (lf 9298023808194401632412) (lf 16980549861) (lf 10537312403)) (node (lf 12953329821) (lf 1908933) (lf 3350935) (lf 12953329821)) (node (lf 4094009381) (lf 6376104027) (lf 100065222246416) (lf 4094009381))) (node (node (lf 1140924423) (lf 106115288719541) (lf 1639378441399271468) (lf 1140924423)) (node (lf 12282159239) (lf 12953575607) (lf 17114833147) (lf 12282159239)) (node (lf 125905424130181) (lf 7315497029) (lf 3244331) (lf 125905424130181)) (node (lf 4228243495) (lf 16980353181) (lf 105565196386356) (lf 4228243495))) (node (node (lf 112710479093893) (lf 1548349) (lf 1007733) (lf 112710479093893)) (node (lf 51131384569877) (lf 35738154827808) (lf 141304224522429) (lf 51131384569877)) (node (lf 127005338443943) (lf 14966972615) (lf 3227975) (lf 127005338443943)) (node (lf 35737416605713) (lf 51683221176352) (lf 139653278580836) (lf 35737416605713))) (node (node (lf 7674638256168252850316) (lf 106115557187765) (lf 2023651) (lf 7674638256168252850316)) (node (lf 855771900466610318) (lf 178125984538628) (lf 9445881521099733975230) (lf 855771900466610318)) (node (lf 101716168335525) (lf 1728659) (lf 3318163) (lf 101716168335525)) (node (lf 12282405043) (lf 9003074085041039229124) (lf 12282405043) (lf 12282405043))))) (node (node (node (node (lf 1106053) (lf 1482805) (lf 1892455) (lf 1106053)) (node (lf 10403094675) (lf 139100906021021) (lf 2056371) (lf 10403094675)) (node (lf 1318945) (lf 15369543813) (lf 17249059068) (lf 1318945)) (node (lf 8560118009301034123400) (lf 1810581) (lf 3211631) (lf 8560118009301034123400))) (node (node (lf 2617434119) (lf 34088551858198) (lf 7047274597) (lf 2617434119)) (node (lf 12147925125) (lf 69823350956087) (lf 2007221) (lf 12147925125)) (node (lf 29140078370853) (lf 181425459019852) (lf 3277077) (lf 29140078370853)) (node (lf 11879686285) (lf 1810525) (lf 92369446043676) (lf 11879686285))) (node (node (lf 9740061023700435124228) (lf 101717040857256) (lf 138554371571884) (lf 9740061023700435124228)) (node (lf 1476558856) (lf 12819325111) (lf 1144052860663316666) (lf 1476558856)) (node (lf 1026919682631049348) (lf 15906480269) (lf 3211569) (lf 1026919682631049348)) (node (lf 11879702671) (lf 8523604059) (lf 105565330604086) (lf 11879702671))) (node (node (lf 113809185431687) (lf 35738221977645) (lf 1007667) (lf 113809185431687)) (node (lf 86322065875085) (lf 106115557171377) (lf 9445872513899808129212) (lf 86322065875085)) (node (lf 127005875364007) (lf 8781650092566125265038) (lf 3244363) (lf 127005875364007)) (node (lf 97318524493969) (lf 15504023779) (lf 139654889193596) (lf 97318524493969)))) (node (node (node (lf 2483101701) (lf 522446697188851732) (lf 61029808136231) (lf 2483101701)) (node (lf 1220629) (lf 106115557073053) (lf 9224480056518695862450) (lf 1220629)) (node (lf 2214830097) (lf 6912860231) (lf 3187075) (lf 2214830097)) (node (lf 1532077) (lf 6376022039) (lf 3342703) (lf 1532077))) (node (node (lf 11208302727) (lf 105015642742935) (lf 15638257893) (lf 11208302727)) (node (lf 188435) (lf 11732417495893935570990) (lf 2056315) (lf 188435)) (node (lf 55528894341157) (lf 14631420108) (lf 3309861) (lf 55528894341157)) (node (lf 15906218149) (lf 6241755165) (lf 1277980) (lf 15906218149))) (node (node (lf 9731907717) (lf 4228341811) (lf 1648378493358686254) (lf 9731907717)) (node (lf 1270064576834265106) (lf 140200551833775) (lf 563017031416119356) (lf 1270064576834265106)) (node (lf 56628540153895) (lf 6376005711) (lf 3211583) (lf 56628540153895)) (node (lf 16040452263) (lf 8523604059) (lf 139650191573046) (lf 16040452263))) (node (node (lf 13892706439) (lf 68723839311917) (lf 549502932790951986) (lf 13892706439)) (node (lf 8117414157133615939732) (lf 7121298999747529801888) (lf 69826438225983) (lf 8117414157133615939732)) (node (lf 22542605918217) (lf 1513254010252525584) (lf 3178833) (lf 22542605918217)) (node (lf 106114751733905) (lf 4280131071041755430948) (lf 106114751733905) (lf 106114751733905)))) (node (node (node (lf 4630814725) (lf 6936804533563976614036) (lf 495453140528185382) (lf 4630814725)) (node (lf 3557007381) (lf 139100905971885) (lf 8389566565) (lf 3557007381)) (node (lf 532513) (lf 13893165191) (lf 3260675) (lf 532513)) (node (lf 3288703013) (lf 5503500310) (lf 3309947) (lf 3288703013))) (node (node (lf 13355901063) (lf 9076626847213796245654) (lf 1941613) (lf 13355901063)) (node (lf 3691175955) (lf 12953575611) (lf 8523833435) (lf 3691175955)) (node (lf 125905692598437) (lf 7315529805) (lf 3326247) (lf 125905692598437)) (node (lf 3288719399) (lf 14832853149) (lf 1376296) (lf 3288719399))) (node (node (lf 95118293082253) (lf 12550824091) (lf 140203773255855) (lf 95118293082253)) (node (lf 14698373275) (lf 35738289143856) (lf 141304224768221) (lf 14698373275)) (node (lf 10846928735012546469894) (lf 7449862223) (lf 3350935) (lf 10846928735012546469894)) (node (lf 1450033) (lf 139652943790286) (lf 139650862661696) (lf 1450033))) (node (node (lf 6493974569610265067656) (lf 68723570810909) (lf 2007251) (lf 6493974569610265067656)) (node (lf 10805797015) (lf 9445602264933327044768) (lf 69826371108926) (lf 10805797015)) (node (lf 468396903785332744) (lf 745555) (lf 3178845) (lf 468396903785332744)) (node (lf 3557187603) (lf 130307497681061) (lf 3557187603) (lf 3557187603)))) (node (node (node (lf 1105927) (lf 9002857884217955877012) (lf 9076843046387410583718) (lf 1105927)) (node (lf 12147925139) (lf 1564735) (lf 2072821) (lf 12147925139)) (node (lf 12953329809) (lf 1613961) (lf 3178761) (lf 12953329809)) (node (lf 7315234853) (lf 8255152219) (lf 105562780467216) (lf 7315234853))) (node (node (lf 2751537159) (lf 101717107974313) (lf 139104127590605) (lf 2751537159)) (node (lf 100065692762246) (lf 140200686117047) (lf 16980599003) (lf 100065692762246)) (node (lf 125906229502117) (lf 7315628109) (lf 3260715) (lf 125906229502117)) (node (lf 7449468967) (lf 139103053652125) (lf 125356405981236) (lf 7449468967))) (node (node (lf 112711552966797) (lf 35738222026805) (lf 958547) (lf 112711552966797)) (node (lf 2213753419977885646860) (lf 106115691421873) (lf 139104127525053) (lf 2213753419977885646860)) (node (lf 100616656707719) (lf 16040714439) (lf 3293511) (lf 100616656707719)) (node (lf 35737416572945) (lf 6308986912) (lf 1884262) (lf 35737416572945))) (node (node (lf 7674638256168252850312) (lf 106115557187741) (lf 2023635) (lf 7674638256168252850312)) (node (lf 999903581619568790) (lf 1679557) (lf 9445881521099197104318) (lf 999903581619568790)) (node (lf 6789194545579406164104) (lf 1810643) (lf 3178861) (lf 6789194545579406164104)) (node (lf 12550840499) (lf 9003074085041039229092) (lf 12550840499) (lf 12550840499))))) (node (node (node (node (lf 9798992004) (lf 270245118056103956) (lf 57731273252903) (lf 9798992004)) (node (lf 14161191059) (lf 106115557138605) (lf 1859795) (lf 14161191059)) (node (lf 2214830097) (lf 15369609413) (lf 17249059008) (lf 2214830097)) (node (lf 8560118009301034107016) (lf 1613973) (lf 3244399) (lf 8560118009301034107016))) (node (node (lf 4764917767) (lf 30239925518358) (lf 57731273498665) (lf 4764917767)) (node (lf 810733704834072708) (lf 69823350956079) (lf 17114783975) (lf 810733704834072708)) (node (lf 29139809902597) (lf 1695949) (lf 3293467) (lf 29139809902597)) (node (lf 15906250925) (lf 8389369947) (lf 98966515908636) (lf 15906250925))) (node (node (lf 92918464454791) (lf 105565532897448) (lf 1957999) (lf 92918464454791)) (node (lf 2147663880) (lf 140200551866551) (lf 2072701) (lf 2147663880)) (node (lf 1368103) (lf 8707854109071898083468) (lf 3244337) (lf 1368103)) (node (lf 16040468655) (lf 778319) (lf 125356540198966) (lf 16040468655))) (node (node (lf 11745239183) (lf 35738221977629) (lf 811091) (lf 11745239183)) (node (lf 103914386186381) (lf 141300197728441) (lf 9335178535360133824700) (lf 103914386186381)) (node (lf 127005875298439) (lf 1712209) (lf 3260747) (lf 127005875298439)) (node (lf 106114751783057) (lf 15436906723) (lf 106114751783057) (lf 106114751783057)))) (node (node (node (lf 4630585349) (lf 522450545680875540) (lf 495453140528414790) (lf 4630585349)) (node (lf 1946329107) (lf 139101174472877) (lf 1024117) (lf 1946329107)) (node (lf 4362346525) (lf 6912794631) (lf 3195139) (lf 4362346525)) (node (lf 1532079) (lf 6375923735) (lf 3252619) (lf 1532079))) (node (node (lf 13355786375) (lf 7010591510958326464662) (lf 128108608659625) (lf 13355786375)) (node (lf 3691175943) (lf 11732696719620923932718) (lf 8523849851) (lf 3691175943)) (node (lf 55528894275589) (lf 1679437) (lf 3211559) (lf 55528894275589)) (node (lf 15906349229) (lf 8389369885) (lf 139648446742556) (lf 15906349229))) (node (node (lf 11342520453) (lf 12819341499) (lf 1648386740299874350) (lf 11342520453)) (node (lf 10537361555) (lf 17114325175) (lf 563017031415988284) (lf 10537361555)) (node (lf 56627600613383) (lf 7449747535) (lf 3277119) (lf 56627600613383)) (node (lf 16040583343) (lf 8523604047) (lf 125357211287616) (lf 16040583343))) (node (node (lf 13892968591) (lf 68723839311901) (lf 2023669) (lf 13892968591)) (node (lf 8117414157133615939724) (lf 9445602264933595545776) (lf 69827176546398) (lf 8117414157133615939724)) (node (lf 26940786663433) (lf 14027448465) (lf 3211601) (lf 26940786663433)) (node (lf 1466419) (lf 4280113054993776934948) (lf 1466419) (lf 1466419)))) (node (node (node (lf 9463472261) (lf 9002857885867424759972) (lf 9076870068535266394310) (lf 9463472261)) (node (lf 3556941829) (lf 139100905971869) (lf 8389566517) (lf 3556941829)) (node (lf 4362346513) (lf 15503777927) (lf 3293443) (lf 4362346513)) (node (lf 4094042157) (lf 6308806678) (lf 85771570872336) (lf 4094042157))) (node (node (lf 7305658333200028598407) (lf 9076653869361651826838) (lf 68726792429613) (lf 7305658333200028598407)) (node (lf 3691175943) (lf 140200686117051) (lf 8523833403) (lf 3691175943)) (node (lf 99517145063557) (lf 5436448781) (lf 3162411) (lf 99517145063557)) (node (lf 4228259887) (lf 16980353229) (lf 139649252048936) (lf 4228259887))) (node (node (lf 112710479126669) (lf 16845856923) (lf 131407076245678) (lf 112710479126669)) (node (lf 981886983818403986) (lf 35738289143840) (lf 141304224653533) (lf 981886983818403986)) (node (lf 10847144907794660253702) (lf 14966989007) (lf 3227973) (lf 10847144907794660253702)) (node (lf 35737416622121) (lf 6376103969) (lf 1867876) (lf 35737416622121))) (node (node (lf 7674566190327676371080) (lf 68723570745373) (lf 2007219) (lf 7674566190327676371080)) (node (lf 14966595735) (lf 9445602263833815416992) (lf 140204578824383) (lf 14966595735)) (node (lf 468400752277356552) (lf 679955) (lf 3277149) (lf 468400752277356552)) (node (lf 3691405331) (lf 130307766132901) (lf 3691405331) (lf 3691405331)))) (node (node (node (lf 1543577607) (lf 9002857885867424645268) (lf 9076870068535266164902) (lf 1543577607)) (node (lf 99516339626117) (lf 35738356244535) (lf 16980549813) (lf 99516339626117)) (node (lf 106113677893777) (lf 1044949476048404616) (lf 3211529) (lf 106113677893777)) (node (lf 7315365933) (lf 4501428942933745877018) (lf 1179664) (lf 7315365933))) (node (node (lf 1140924421) (lf 106115288719529) (lf 139104127590573) (lf 1140924421)) (node (lf 2214780949) (lf 12953575599) (lf 16980598971) (lf 2214780949)) (node (lf 125906229436549) (lf 15906480325) (lf 3309867) (lf 125906229436549)) (node (lf 7449600047) (lf 1135028616763637916) (lf 126455917625396) (lf 7449600047))) (node (node (lf 918828891648401540) (lf 35738222026781) (lf 958515) (lf 918828891648401540)) (node (lf 3394345040695296950284) (lf 106115691323553) (lf 9445872513900345131228) (lf 3394345040695296950284)) (node (lf 127005875314855) (lf 16040845519) (lf 3342663) (lf 127005875314855)) (node (lf 11215841098488869093392) (lf 6308888608) (lf 139653412798566) (lf 11215841098488869093392))) (node (node (lf 7674638256168252833928) (lf 139101174472891) (lf 2023603) (lf 7674638256168252833928)) (node (lf 999903581619568782) (lf 15369609413) (lf 9445881518900173848766) (lf 999903581619568782)) (node (lf 8560118009301034123428) (lf 14832787605) (lf 3244397) (lf 8560118009301034123428)) (node (lf 12148170899) (lf 8707908163813707907236) (lf 12148170899) (lf 12148170899))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8be117847f046d 0x85610a8477043d 0x85210fc1fb0465 0x13ca04fc09f026e) (w 0xb040c84237895e 0x118c27942b7856e 0x13a423884e48bcf 0xffc239840289cb)) (q (w 0x11fc244841887ff 0x4e409984428807 0x122c1c0833f043a 0x17a6232822489d3) (w 0x8922f5c46b0725 0x12ec26f45ed83e2 0x12bc26745ef893a 0x17ce04a820a8be3))) (q (q (w 0x17d6235845d04ce 0x17de101820101ad 0xad615a82bf0321 0x138a2fcc3e3081d) (w 0x158a2fdc4bb0a06 0x12ec27145fd8b26 0xa2c24f85fa8bff 0x12a416782328c03)) (q (w 0x181623184ee8c07 0x13ca303c4bb09c1 0x11fc10c4609854a 0x18360f481908c17) (w 0x81a307c1f10419 0x15a2103c20f08be 0x62c192853f0af6 0x18460998214841f)))) (q (q (q (w 0x184e24f828b09c5 0x3741d2825b09c5 0x146c2a040dd81be 0x12a411940df8316) (w 0xaec0ae822e8a83 0x4cc15b82ee8c2b 0x11a41f746178516 0xa5c24f84e28c33)) (q (w 0x187625f81908c37 0x183a30fc29d05b1 0x33c003460f8926 0xeec25d861a8c43) (w 0x18960ac822e8c47 0xe22163c2c70321 0x4e4180821d0916 0x10d42724627894a))) (q (q (w 0x18ae25a84f28c53 0x61229fc53f0315 0xe4a316c43102c2 0x9d4267462f8bce) (w 0xe841ea4631875e 0xd6e08080fb06b6 0x16121d0c3010801 0x17f622683250bfa)) (q (w 0x1442319c12302e5 0x18d6001853b0b1e 0xfec20081ad0889 0xa0c14a81908c6f) (w 0x40c08c85f68c73 0x82231dc2330202 0x11841f6463d83e2 0x18fe1e4839088c3))))) (q (q (q (q (w 0x642320c43d07f5 0xfba142c2850532 0x146c28c46438252 0x146e0ff808a8a33) (w 0x86416281a90321 0x19160fd821f0436 0x642323c12902e5 0x9a416b46498402)) (q (w 0x130c0c8464b822a 0xf2405983968c9b 0xbd414682b48c9f 0xa328c11b05ee) (w 0x31a288c5130a22 0x2a406145138086 0x59432482328ca7 0x195e0fd82168cab))) (q (q (w 0x3ba32cc15b0321 0x18d40c540ef81a2 0x14ee29d818a8c6b 0x6422b2c5650649) (w 0xa040c8465b84f6 0x34c1d142818526 0x197e26083d10cbb 0xff2330c1a90431)) (q (w 0x42c2d54663887e 0x142c0014665822a 0xaec176450b8a1a 0x199e08583dc8a1b) (w 0xbb2334c0a9072d 0x234061466b82f2 0x19be25d84f88cdb 0x178a338c0950b59)))) (q (q (q (w 0x11ac11346738792 0xc242004675872a 0x19de16785008613 0x3b233cc0970191) (w 0x14c310467b819e 0xe1c1c180f301da 0x40c07181008707 0xe1e1e485b681c7)) (q (w 0x18861bd82030919 0x22e04d80cf0115 0x3b233ec37b0406 0x15cc1b6467f81a6) (w 0x95424645738af6 0x72c038425584ae 0x95e143865a80e3 0xfb20d4c1a90535))) (q (q (w 0x1a06106865b88d2 0x1a0e1ca8467081d 0xbd417881e704ad 0x1a1e033807c8d0b) (w 0xa3613e828d0321 0x83a344c35d08b1 0x104a225c4490896 0xf9420c468b88ce)) (q (w 0x111c18584208d1b 0x1a4605482348d1f 0x86c10c824f0351 0xad40e082f48353) (w 0xad2349c28704ae 0x1a5617882f703d6 0xad40f3806703a5 0x1a5414382570d26)))))) (q (q (q (q (q (w 0x1a4e0b28230850f 0xe5234bc48f0be1 0x34412c468b8d16 0xbe017841c8d33) (w 0x1a6e2398489042d 0x175a28cc5190005 0x18c03e469d8856 0xb1e16682c68d3f)) (q (w 0x1a86251813f0435 0x7ec10f81c90469 0x11e425f81910393 0x1a961f184108d47) (w 0x86a353c4ab043d 0x7742cf46618cc2 0x8bc0e581008d53 0x70411746ab8596))) (q (q (w 0x1ab600c80f28383 0x1912357c3e30825 0x12a410f41c98392 0x1a41b24645857a) (w 0xb4018807486cb 0xce01982308d63 0x1ace147827f0321 0x1ad635981c70cdd)) (q (w 0x70615c81c105e9 0x12b4112829d09f5 0xb2427d46b788ca 0x13fa35cc64d0322) (w 0x50a27ec4fd08f2 0x1c200cc0190356 0x8ec32240318062 0x6ae05d861480e3)))) (q (q (q (w 0xe8227fc04b0c59 0x126c33143a18942 0xc2625083088c2b 0x1a52316c4ab0ca9) (w 0xba435a4645823a 0xa1e08e82868cab 0xa28bc5170005 0x1454001450f8a1e)) (q (w 0x145629b818a8007 0x62a29bc5390315 0x15240fc418b8a7a 0x14e62b0832483f3) (w 0xc9229ec5630649 0x15a419245498ace 0xc962b583248ac3 0x145225cc5950971))) (q (q (w 0x164429c45158b22 0x14a62c985288a73 0x14da287c5930a1d 0x164c29e45378b26) (w 0x14862c785208a7b 0x14c2295c58f0a55 0x163c2ab45318b1e 0x156e2c7855a8aaf)) (q (w 0xa0fcc58f03f1 0x16240c540038b12 0x15262c485488317 0x1572293c57b0a4d) (w 0x15ec28b455d8af6 0x15862bd85608a2f 0x14d22a9c5550aa5 0x155429145358aaa))))) (q (q (q (q (w 0x6ae11f81aa8a47 0x13a22aac62d045d 0xb7432a447588ea 0x13a6120861685bb) (w 0x8321c1c1190705 0x4a4340456388d2 0x15a609483f08acf 0x15ae09486190411)) (q (w 0x15ee0fa81f30c69 0x49e103820b024e 0x10722b5c4990ad5 0x163e0af85898956) (w 0x110c2c8c1af09c5 0x60c0d081448b27 0x5160b0843109fe 0x130c330829b0431))) (q (q (w 0x7c41054161890a 0x68616385408307 0x86a14dc26705b5 0x127c0fd84c3826e) (w 0x586238816089ff 0x137a2cac4250bb9 0x12442ec45938b26 0x124c2de45d9891e)) (q (w 0xb0417a45bd8922 0xbd216ec6b305ba 0x11dc27142f58572 0x186617c83888c2f) (w 0x85a16ec2dd05e1 0x6b4221462d8036 0x138427182170682 0x187231ac47908fe)))) (q (q (q (w 0x187627284e3034e 0x50a32ac4bb09f5 0x85c10c801b035a 0x198627284e3090a) (w 0x642331c14702e5 0x1442340c1eb03ce 0xf1431546958156 0x110c24284e68c57)) (q (w 0x6402a8057043a 0x24c06446b581e6 0x1af60a686a48d77 0x89235fc1fd0d31) (w 0xf72360c0ab03ee 0xd0422146c3878a 0x11ac11246c589c2 0x1b2625f84e28d8f))) (q (q (w 0x1b0a001c0030a49 0x23c28b45258752 0x14c026807e8d87 0x1b2e281865480ff) (w 0x1a5234fc0490d3d 0x5bc06340af815e 0x9e62a5827882df 0xbdc17682bd0a09)) (q (w 0xabc0c5854e8a97 0x12cc26746958496 0x6dc0dc84f08d9b 0x6dc0dc84f489e3) (w 0x1b4628186068d9f 0x85410e81fb048d 0x14e42be843a8da7 0x14542a1457d8332))))))) (q (q (q (q (q (q (w 0x4c1f841e183c2 0xdb429c856c8a87 0x1b5e0cc843a8dab 0x4c17d85190ab1) (w 0x7ec11d82188db3 0x1b7616786548db7 0x93612681f90a75 0x1b7e0db81b50451)) (q (w 0x1b32370c19709a5 0xc04c46e384c2 0x26601384128007 0x6d60dc81b50d49) (w 0x12440dcc3e307d9 0xd441aa840e8dcb 0x127c14586da86ab 0x26601280988dcf))) (q (q (w 0xbea2a3c5110a8d 0xf8c1f542fb8662 0x150e09585428dd3 0x8ec24f828b0cad) (w 0xc8c190836c8dd7 0xce419e83f08643 0x15dc04783b08647 0x1bb62b285490a22)) (q (w 0x1bbe10e848509c5 0x160a378c49f0516 0x1b5e36b86f381be 0x1bd615084b709e5) (w 0x178c37bc5030ba5 0x1bba37dc5e10df3 0x96c16b46ef893e 0x13ba37ec4e3053a)))) (q (q (q (w 0x1bfe1e583df069e 0x65e21b81970999 0xa380c2a105ad 0x11840cb47038102) (w 0x6643704197886e 0x118628484fa886f 0x1b86095804102ed 0x1a0b6c16d044d)) (q (w 0xa742794705814a 0x1c2609183f08e0f 0x16862cb83bb0b41 0x14fa380c2610e01) (w 0x1b4a385c1d703b2 0xb62386c0a3052e 0x153c158470f854e 0x153e24085008563))) (q (q (w 0x139a388c14702e9 0x28c36d4713897e 0x13ba36dc4a50512 0xe941ee4715888e) (w 0x1a140e782568e2f 0xa1e08e8645050e 0xf72342c36b07c1 0xa1c2cf4719875e)) (q (w 0x18b63168218850f 0x1a4a38dc4af09dd 0xa0410c46938596 0x6d416c471d8146) (w 0xd561aa83de836b 0x88a38fc0390301 0x89a111c2a302a2 0x14ec28b80af02a6))))) (q (q (q (q (w 0xd2c20740af8a7e 0xd561aa8721869e 0x8c2391c1db05b5 0x9a4266472582b2) (w 0x50e18081428e4f 0x1ec03e801700c1 0xaf425482dc802f 0xb6016802e80c3)) (q (w 0x19ba017c50300c1 0xc0c0a140618a06 0xb760f582ec8287 0x2e4394c0bb000d) (w 0x1cb601580788e57 0x9f613e86810ca1 0x194614883bb0bf5 0xbb213ec27d0c89))) (q (q (w 0xf72397c11d0d02 0xb6a398c3a70786 0xe5221bc26d086e 0x25406147338166) (w 0x45406147358216 0x13f40e881008e6f 0x114418984168e73 0xfe41c44313894e)) (q (w 0x1cf61e984fc8e77 0x1cfe24e83bb09cd 0x126c25d828f09c1 0x77416c4741887e) (w 0xf2425786088e87 0x7c424b820a8e8b 0x1d2621a873e8e8f 0x19423a5c3e50801)))) (q (q (q (w 0x99c16b4651893a 0x1d3e0de844e8e9b 0x82a3a8c15f0469 0x12a433b475383de) (w 0x12a416782388cef 0x1d5e11e82188eab 0x1afa3acc5eb044d 0x71c22c46bf8592)) (q (w 0x4e40fe82168eb7 0x18360f1860c8ebb 0x16aa3afc4ab0461 0x6f40aa4761852e) (w 0xd920aac40f0826 0xa1438941bd86de 0x17ac11243658322 0x19c42e047138166))) (q (q (w 0xcb23b1c639050a 0x82a1dcc3b9076a 0x12bc318457b8af6 0x1d960ce84d28c63) (w 0x7460e8836308ad 0xd8e13987650411 0x2dc11380290729 0x1d9e1a583108ecb)) (q (w 0xa9615283c90c5d 0x130e25280a50985 0x1a32317c1c302fd 0x12ac349468d82ca) (w 0x181630283928d27 0x18523b4c0430191 0xf24277476b827a 0x9ec3ae476d895e)))))) (q (q (q (q (q (w 0x32213dc2410946 0x44c1ee4107820e 0x1dbe05f83968ebb 0x128625083010711) (w 0x18a23b8c2010461 0x6c4221462984b6 0xe223bac3450ee7 0x79434347778906)) (q (w 0x1de619983b083cb 0x1dee1e4811507b9 0x1bfc1a584630c7d 0x1a36255868c8efb) (w 0x18123bfc2010d31 0x2a424483970d1e 0xf24255822f0462 0x1e0608a82da8d1f))) (q (q (w 0x13fa3a0c5030e81 0x109435744ff847a 0x1a9621286a48d5f 0x5822b4c4990ad1) (w 0x109437241618976 0x18c624b86308dcb 0x512274c50309d1 0x11bc31a4005800a)) (q (w 0x18d6252871c828b 0x159a330c49f0cc1 0x6540cb45678932 0x11862538460832f) (w 0x106e20d847b083d 0x1220fc4270d79 0x124c0c140058096 0x65e24a81968307)))) (q (q (q (w 0xfba35ec1330dd5 0x1c761f181290932 0x1cea361c0930d85 0x138c27286ef0906) (w 0x1cee05182970776 0xe243c1c33f0885 0x1bbc2728483035a 0xeec05182970c36)) (q (w 0x109438e461b893a 0x1dd63ba80f28e3b 0x124c105478589ca 0x1e260a682268f0f) (w 0x1e2e1bb80ad0729 0x77a36ec4a90db9 0x2cc06245478a8e 0x12ec254848c8f1b))) (q (q (w 0x31c04086d88f1f 0x2b41c947918192 0x1e5618c83888f27 0x1e5e05a81f7044d) (w 0xcb23ccc0b30eb1 0x106a3cdc3d307a2 0x114c280479d88a6 0xfac0ce843a8f3f)) (q (w 0x119c22e87a187de 0x1d5e0fd875688bb 0x13ba088c1110e45 0xc423d1c4b5079a) (w 0xf3c10747a58abe 0x121c1c443cf879a 0xccc1ee448788e6 0x76c1b6433387be))))) (q (q (q (q (w 0x76e29e820f0ade 0x55a2b7c4490bb9 0x15da3d3c5170a66 0x15de3bc85498a92) (w 0x12fc11a81590321 0x14723d4c479090a 0x14b228ec0450a16 0xc92296c1310a2e)) (q (w 0xa7c38547ab8a32 0x1c623d6c2d705b6 0x11a42084719821e 0x6bc0794469844e) (w 0x4429641b18362 0xbca3d7c2090416 0x195a3d8c1af034e 0xf0c2b247b3847a))) (q (q (w 0x56432447b5878e 0x1d42324c22f0342 0x8f426147518956 0x7c405982248f6f) (w 0x1eee1e482368f73 0x1ef62b2855b0621 0x19a23d2c5190f49 0x1084334c2390616)) (q (w 0x2cc33a44218956 0x2d605a83928f7f 0x1cca030c4a700c1 0xfb2363c0b30d8e) (w 0x8e23e0c19b033e 0x1a2a3e1c29d0152 0xb62345c30f016e 0x11fc10b47c5822a)))) (q (q (q (w 0x12bc26647c788de 0x112e1d3844a8f93 0x8223e5c123040d 0x2ba3e6c1290932) (w 0x8223e7c0970122 0x112427747d183e6 0x2e404543cb8796 0x1aba045c37b0406)) (q (w 0x14420a7c14f061e 0x14620a5c53b0296 0x1332224c0ad0162 0x87a266c4b304c6) (w 0xebc33346af847a 0x8c01086748ccf 0xa8429f46758166 0x65410442a1854e))) (q (q (w 0x1f561e1820e8fa7 0x1a2a342c3ab0d09 0x6fc208468b82a6 0x5ac10444118376) (w 0x1d0e08b87428faf 0x1f6601e80b10189 0xe523edc26b0541 0x1f762248519061e)) (q (w 0x1f7e2d487550b5d 0x1d823f0c3530e35 0xa40ba47618516 0x1f960fd87548fc7) (w 0x177a3f3c40b08d9 0x1fa611a84ab0952 0x1fae132812d040d 0x11e425687070465)))))))) (q (q (q (q (q (q (q (w 0xacc15c81908fdb 0x1c223f8c2330fdf 0x1bbe27286ef086a 0x5de005801102ed) (w 0xda384c4b50649 0x12a411c403780c6 0x16a414885c48fe7 0x1f4613187d08feb)) (q (w 0x1f8a3fbc4650995 0x7c0ba47e38046 0x7e3f18395004a 0x9625482bd0d95) (w 0x12ec28186770b89 0x1fe636e85c48fc7 0x9c60928271040d 0x146400a800f02e9))) (q (q (w 0x10fc0a040158f2e 0x1fee0a683108283 0x9e23fec0bb045d 0x6c422142798a2a) (w 0x145607984e7068a 0x14523ffc2c709f5 0x145614b84bb093e 0x20062e9811b0b59)) (q (w 0x1d92401c30b0729 0x1834176476583e2 0x7f43064805856a 0xa2c10a821909d2) (w 0xacc30644e9893e 0xbd2159c2f705e2 0xacc13f86b30c1a 0xbd625487fe8567)))) (q (q (q (w 0x96217bc46f0c15 0x19240c8820101ea 0x26604c815481eb 0x1d2a0aac4650411) (w 0x99429f460b885e 0x744080474b84ba 0x64425382c909fa 0xb4439c42c98d72)) (q (w 0x129c168879e8e73 0x1ffe1b7807c8f3f 0xcb2164c7390591 0x98416b47398cbe) (w 0x128c09c860a900f 0x1c9616387248c17 0x31a03ac06700e9 0x3440c848098076))) (q (q (w 0xa1407980ed00aa 0x128c09c87b29017 0xb2c1628190901b 0x78c0f480f4858b) (w 0x192207ac2bd05de 0x75430f4649858e 0x99409682088c3f 0x203e0fd8750825b)) (q (w 0x1b04408c1bb02ad 0x10d41f648138f2e 0x2016068880487db 0xbb40f4881581da) (w 0xd0c0f6805e902f 0xad440a80eb05da 0x1cac1174343900a 0x1d5c31c81590596))))) (q (q (q (q (w 0x1ff227fc49f09fe 0x4cc16247fd82ba 0xb5627882d4900b 0x6fc13cc19f04f1) (w 0x185609a8614902b 0xa2404f86110685 0x64432686be813f 0x184605980c28687)) (q (w 0x1ed235fc43f0321 0x160421d48198a22 0xa442dd443b8a2e 0x115428045818b4e) (w 0xb5615382d49037 0x106a40ec30b0721 0x1124192481f888e 0x4040e885009043))) (q (q (w 0x4ec18283fe9047 0x11ec20048258866 0x4ec182882788de 0x860108412860b) (w 0x3e640b80f901d9 0x1dc2379c6f30871 0x8e2170c60d05c2 0x66c34a47718596)) (q (w 0xc3c18687aa9053 0x207e185881e8f57 0x19ba286c1ed0a19 0x20ae253845305a2) (w 0xc12416c43f0c0d 0x3410343058866 0xacc25d80f4905f 0xa1427140f5847e)))) (q (q (q (w 0x20ce3a082b69063 0x12ec27c835f0ca9 0x20de0898512906b 0x7ac25f86c50c39) (w 0x1b16179868103ce 0x81a3b4c1130ed1 0x9c4093483984b6 0x1b1616186c484e3)) (q (w 0x18a610386290acd 0xb4431c882d0d71 0x50420046558caa 0x16d20a0c49b07f6) (w 0x114c03046b98d3a 0x20b6229841880c3 0x1854306865902fd 0x20ee1f2827b0272))) (q (q (w 0x18202fc68100bd 0x186359828f056e 0x9c241ec6bd0fdd 0x196441642718366) (w 0x190232cc4a70322 0x18543d4464185fe 0x1dfc0c846158902 0x6e621381b88eff)) (q (w 0x1da213c147103d 0x115c33747a986de 0x19be162855488af 0x1b7240fc36907bd) (w 0x1e6c36e482d8782 0x1afe25f86be8dbb 0x139c21f82c50efd 0x10f41de84de8eff)))))) (q (q (q (q (q (w 0x210601e80c6907f 0xa1427186bf09c9 0x115e41a84568d7f 0x1a323b8c1650ee1) (w 0x15c1a3445388a6 0x10f417f83bd06e2 0x496092820885ff 0x1eda104c4ab0ee1)) (q (w 0x8f440743bd83f6 0x1cee251873a8ee3 0x20fa274c24109d1 0x66436b47b78936) (w 0x4b624c812c8daf 0x1c9a140c2810685 0x8fc1594343892e 0x1afe24d86be8567))) (q (q (w 0x27a1b1c49706c5 0xbac170409f8482 0xbae217883a85c3 0x1fb2393c48f099d) (w 0x440947ed890a 0x3d628180f48003 0x3e2407c11b102d 0x126c3bf40f98236)) (q (w 0xfe40d687828937 0x1214273848b0712 0x85424f83bb0432 0x186a10ac2970146) (w 0x8f427f43f98e76 0x27e08d809e89ff 0x126a175c24105d5 0x121411c449b850a)))) (q (q (q (w 0x424061461b88f2 0x1ad614b86b48e77 0x1dfe0638039063d 0x1e0e1e982d11035) (w 0x16d23d4c0690f51 0x207420e44298852 0x11ec24482329027 0x35606a83a2902f)) (q (w 0x111c11c829d09e9 0x2a420e841b0912 0x12ac31f83930616 0x1b240c843a38792) (w 0x175a24fc49f0c72 0x11cc27144f58b2a 0x9743d744738902 0x18bc11846c98312))) (q (q (w 0x136426e849f02b2 0x7ec09c83ff104e 0x127e4068295047a 0xf7c292834b0da9) (w 0x7cc36b44dd8666 0x18a609486288c5f 0x30a36bc0ad0185 0x4bc2bd47af8162)) (q (w 0x126624c87eb040e 0xcb22bdc48b0d25 0xda3f5c3b3076e 0xaf441a481b8092) (w 0x207603085fa857b 0xe840a0801b0d59 0xf941dd842d0602 0xbcc0f3861c8037))))) (q (q (q (q (w 0x187641685e28283 0x1ab61d2877b07ba 0x5c616d8171040d 0x178c3f6c3c90fd9) (w 0x5c412d84e30976 0x30c05486ad093a 0x1732356c5c10192 0xb6415383bb0bfe)) (q (w 0x99c385874b0b52 0x2b428b825b04ba 0x324061804102e2 0x1ab42dc849d0fb2) (w 0xf7441685b682e3 0x16442f745ff8ef6 0x137a2c8c49d0976 0x16dc3f684e3035e))) (q (q (w 0x19bc2ff83a50b22 0x16c424e80c30152 0x5c6169824902e2 0x16461ee83c90c39) (w 0x16de24e881d0bc5 0x50417286870d65 0xaec2cf849d023a 0x1fb414786168bff)) (q (w 0xaec2ff85550466 0xf241ef83670956 0x30c01c80a90b6e 0xe942e987690192) (w 0x16462da81710b22 0x96c3fa82710d65 0x1da43ec859b0c8a 0x16c42dc82450926)))) (q (q (q (w 0x5c60b885910b8a 0x16b2138c1150ba5 0xa440a045918776 0xaec2d8c59f0b5a) (w 0x4141388591093a 0x1912138c10b0226 0x1714122859b0fea 0x454089810b04e2)) (q (w 0x1144280417182e2 0xf742d783c1059e 0x12ac2d5832d0ef6 0x8cc2fb80fc84e3) (w 0x30c1ee80a90782 0x18ec034832c8a03 0x2a425585010242 0x4861ee83c10186))) (q (q (w 0xb3c2ea874d0b85 0xf241388121053a 0xf741db83bb0766 0x48612483a509aa) (w 0xcb41c4831b0625 0x141c32f80070142 0x80c0b3873f0882 0x8bc14c84850916)) (q (w 0x12ac2aa88170466 0x175a14cc49d0492 0x1ae4220c5c10ace 0x140621a843f09ab) (w 0x139c12d87870b81 0x8cc0f784850a02 0x141a119c49d0956 0x19bc1198501859e))))))) (q (q (q (q (q (q (w 0x30c05481710242 0x1bea090c5b50492 0x16461ee82338792 0x10ea26ac01b09a9) (w 0x121410483650326 0x135421a833d09ce 0xe9426382910236 0x1df41ef4209893a)) (q (w 0x14641e4832506cb 0x16b437d83a9075a 0x2a405685910412 0x1f6406480c30082) (w 0x4842da82d3098e 0xa62090c5cb02e2 0xe22104c3bb0a02 0x3cc18182850af6))) (q (q (w 0x2e400380530142 0xeec24e82090176 0x41412486650b3a 0x186a104c113022a) (w 0x1ae427381290e22 0x135400d84350bae 0x206a14cc49d0b82 0xa6218bc167062e)) (q (w 0x7bc11c4299820a 0x3041dd82988877 0x82414882bb0152 0x1e92060c1710242) (w 0x18141bb820986a6 0x1bec1e48393072e 0x3140208405098e 0x4843ec81150182)))) (q (q (q (w 0x42c2d640c182e2 0x16d409080c102e3 0x59421d40c18b96 0xa3c359820b0fde) (w 0x1c3a090c4ab04b6 0x10ac2b3429983ae 0x14c05080f28877 0x14061a887a489ab)) (q (w 0x159e1f2842d0741 0x1a4080835700f9 0x16de01187a48af7 0x6020c5c18b0561) (w 0x70c0c842b18eb6 0x13840d6817e8b73 0x8bc24282df0fde 0xacc0af823f0ea2))) (q (q (w 0xeec3bd85ae85bf 0x1f0c16b44e1874a 0x1c7a2ffc1090e76 0x185e16d80c903aa) (w 0x73c30d80a90e6d 0x11cc20c858f0d12 0x57c25584e109c6 0xecc332827089c3)) (q (w 0x138c1a083a50776 0x99c27084bb0c0e 0x48c08a861684e3 0x57c13884e1840e) (w 0x9c412d84e084e3 0x9c62e985c102be 0x17fa270c7cb0c2d 0x139a2ffc2670ea6))))) (q (q (q (q (w 0x48c0c081a70fd6 0x100c106865908a2 0x57c0f784890402 0x69c0c046178976) (w 0xb1c39f863b835a 0x12ac30b82390fbe 0x185e25d84eb02be 0xe430b825b09c1)) (q (w 0x45406180c90152 0x12ac0af84930bfe 0x30413885070b82 0x106c20186688bff) (w 0x179c277829d088e 0x12ac1e483a308c6 0x17fc0af86f90747 0x9c624e80c104e2))) (q (q (w 0x163c091835d0561 0x7bc2448403041a 0x13c00342b182be 0x80c158802d0807) (w 0x302016c4ab0912 0x9ac29f42b18862 0xac4138441b84be 0x48423b82de84e3)) (q (w 0x124c06180a90ea2 0x4861598105047e 0xe401686910189 0x48428182e1030a) (w 0x8fc0af84ab0926 0x3d603080f4805b 0x57c01683a30b85 0x304138843101ea)))) (q (q (q (w 0x3e00783ee805b 0x82a016c02d0b95 0xddc3d340c183e6 0x55c29b852e81eb) (w 0x6ec33a819b0496 0x1ee4113878d0306 0x48605981f10c1e 0x193c3ac84270c09)) (q (w 0x183c0b68120830b 0x1e342e080b303e2 0x19ea016c02d080a 0xaac07a416d8136) (w 0x2cc38987590726 0x81c0ca82da81eb 0x2cc0c2419b84ca 0xa41cb41858792))) (q (q (w 0x2de05b822704e3 0xaae24e83bb1061 0x163a158c7950b1d 0x108216fc3731006) (w 0x120424284ad0e2a 0x204a170c4ad0e0e 0xe24243843106e6 0xeec26f8593067e)) (q (w 0xc1c19643ef893a 0xe8c21783ee860f 0xf24255815f05c2 0x25404685ad0b96) (w 0xb2c15543ef805a 0xb2e1e482e10d1e 0x1d8c35481190f09 0x2340a381650c8e)))))) (q (q (q (q (q (w 0x1ae42da82cb0bae 0x59435f42cb8776 0xeec165842d0746 0xe8e18180068597) (w 0x2542d682cb0ba5 0x45416b42cb8b96 0xfbc12482ca8843 0x121c16f42cb805a)) (q (w 0x18fa16fc3030712 0x15e43b3877906ea 0x13ac28343ef8abe 0xc6420b42cb8596) (w 0xe2427784470636 0x11cc2718483095a 0x12ac33882910776 0x172c1e4849d011a))) (q (q (w 0x6c218dc02d0596 0x1a3c39f87ef05c6 0xf240af823f05c2 0xe0a0d8c3bb0522) (w 0xd4c3d28389003a 0xe5c302859f06e6 0x12741e488370726 0xfbc1ef42e18776)) (q (w 0x2c405f84490b22 0x131c0d885b505c2 0x25c04a808d080a 0xa441e482d30122) (w 0xc6c01686710b96 0x21020d8c5c10596 0xdd436a42cb8162 0x20dc1c9860506a6)))) (q (q (q (w 0x1972170c3c9072e 0xb8e1dd84bd06f2 0x822152c0b30549 0xf243278605016e) (w 0x24404b81f10166 0xb40d884050413 0x1d6413880f48363 0x6c42e040f58166)) (q (w 0x9c615f81408363 0xaae25d882b0555 0x1d54244848b0561 0x178a158c15f0862) (w 0x19d43d341b18362 0x2ec16f80068637 0x10c415880a90172 0xac61dd849d011a))) (q (q (w 0x122c08c86931015 0xe541e385b685bf 0xe8c1c443838726 0x1504117848b02ce) (w 0xb3c1dd849d0cfa 0xe2416f859e8747 0x16d40038303106e 0xe8c05480b90176)) (q (w 0x127404682b10492 0xb433886510776 0x18ec22142b18362 0xbf43ce82850e7e) (w 0x12741c484a10632 0xc7421883bb0976 0xb7e1dd849d0712 0x33c39f877301e1))))) (q (q (q (q (w 0x140ad8007050a 0x128416f830305fa 0xeec25d849d0712 0x31c1c18373000b) (w 0x19441218405022a 0x1d940dd87a681e3 0x7c43dc8373044e 0x101407885c5000a)) (q (w 0x160b486510486 0x14078c0b30b95 0x160488097011a 0x1ae42da86430bad) (w 0x119c1c482f90942 0x1274063838306e6 0x3c408a84930776 0x174c0488097011a))) (q (q (w 0x19c43288405000a 0x1615881b1005a 0x1702016c34b0dd9 0xdd41c940f1800a) (w 0x2d61bb80b482b7 0x1da0d8c1191015 0x196c3e6424380c6 0x23430c42858252)) (q (w 0x1274314856b0563 0xaf625482bc85f3 0xc7610381f50db1 0x8fc22b80f70c49) (w 0xb0c25482b3004a 0xace04a861081ef 0x17bc21a843d0881 0x1b742da8429076e)))) (q (q (q (w 0x177415985cb01ee 0x16b40858095040a 0xe0e2e980f78ca2 0x18421d1c1f10f11) (w 0x2cc1d143ef8216 0xac615885688747 0x13f417d83c107b5 0x107c00a84470ab2)) (q (w 0x1b9409583eb0d16 0xf8c2128491029a 0x90408285b5002b 0xfa422181450f62) (w 0x10d430083a50516 0x11a20a2c4a70bba 0x16d4214814d0166 0x175c3a0819104f6))) (q (q (w 0x111c22a85dd028a 0x20d42e584fd094e 0xedc19686dd07a6 0xa2c30086d10766) (w 0x51624e82c30b82 0x1cda13dc0b3106d 0x186437743db812a 0x184c241828b093a)) (q (w 0x25c33a851687d3 0x14c42c3441f8122 0xa7c20f853e884f 0x4b406180c70546) (w 0x4b60f880b30f72 0xa162da82850bad 0x145a20fc14d0f7d 0x7d4009870b003e))))))))) (q (q (q (q (q (q (q (q (w 0x15ac103846b03e6 0x4e21581290f9a 0x7e08782670536 0xf82217c41b0f59) (w 0x75c16c4441875a 0xb6a217c42f0546 0x1c2c22bc2d90fb6 0x1122239c5250ac2)) (q (w 0xfc28c40938126 0x1b5c3d783250daa 0xccc29280950192 0x1da2297c3c907be) (w 0x137432740938126 0x137605983c9106e 0x12440dc816b0d49 0xb6c208841a82d7))) (q (q (w 0x158436a81dd0e86 0xcd41f54541821e 0x12441f185410662 0x9ac08845418856) (w 0x14943be86d5041e 0xf2437a83df0666 0x1ae412d828484d7 0xa162de85c1086a)) (q (w 0x1ae412d82f90bad 0x137c24185b50b82 0x174a142c285093a 0xa1614282f98516) (w 0xb0616084550e79 0x1664340806b002d 0xf64082810d06ce 0x1acc160838707ba)))) (q (q (q (w 0x1fac2d2827f051e 0xedc1dd83a50b66 0x1ae22a84fc802f 0x178c14786b3056e) (w 0x7c43fc410d865a 0x173c2dd85d50f9a 0x96c1e083c9021a 0x81c05f85ea821b)) (q (w 0x175c05fc1290f9a 0x96c08683dd0b82 0xecc1db801705f2 0x18a200bc285074a) (w 0x1732086c49d0562 0x16bc046823b07de 0x170c1fc83e90cc2 0x10d42418491021a))) (q (q (w 0x17ec27284e30bb6 0xb0c3d8427f893a 0x41424e86070886 0xbea142c3dd0bc6) (w 0x150c19887b50aae 0xbba147c43b0ad2 0x110c0d382c3048a 0x178c1e08607004a)) (q (w 0xedc1d2849d050a 0x9635c85b504fe 0x44c2d786c50b41 0x131c1ee81050216) (w 0x69e1dd83a5093a 0x1b2c23f83850439 0x12743038443035a 0x69c1e082c3076e))))) (q (q (q (q (w 0x1ae42da827f004a 0x1702012c5d30bc6 0x139421a85d7021a 0x127427186b90906) (w 0x1da4059859a834f 0x4740a0427f8186 0x50a0a0c23b04fe 0x12743788389035a)) (q (w 0xc9c1ea80fe8287 0xbcc0c88443038a 0x50406b81050f62 0xa740a1808d013a) (w 0x69c1fc866109e6 0x120c25684bf097a 0x16d424e84e509c6 0x5c01283c909d6))) (q (q (w 0xf240b883dc81af 0x9406b83a50776 0x170200bc5d3002e 0x16d4009c5d70026) (w 0x4ac376402585b6 0x53c0dc80c9069e 0x1e42ee803902d6 0x10d41a280671056)) (q (w 0x12ec2f783a90b26 0x178c2d686390922 0xd9c2da86a90bae 0x131c1ee83df0666) (w 0xfe416d81d5093a 0x19e00b825b004a 0x10d4223816b0bb9 0x18e42f784fd1056)))) (q (q (q (w 0xf042da85d70bc6 0xb5c14e802500ce 0x45412d801705b6 0x1ac31c4025802e) (w 0x16d400985e3065a 0xb5c1ee829d0782 0x16b2033c25b05b6 0xecc1db8067021e)) (q (w 0x5c01283a50776 0x19e1fc85ac804b 0x1df42da801308e6 0x1bd416d83df0666) (w 0xfe42e040138792 0x16d42eb85ad017e 0x941e48013021e 0x1772009c01704b6))) (q (q (w 0x5627d8015094e 0x33406e808d0da5 0x106c1078527066e 0xb5c36081d704be) (w 0x170400a829d05b2 0xf0c30e828f0b96 0x64c0d683490782 0xcb41ee83e10b5a)) (q (w 0xe941dd83b30886 0x181c27184350682 0x175c2f184910976 0x16d435c82d3093a) (w 0x19c2e04015822a 0x1ae42eb810d08e6 0x139427184350906 0xf7c19983a50efa)))))) (q (q (q (q (q (w 0x1bd42da849d07ba 0x4c08a80150792 0x3dc2e04013802e 0x174c2f1828b00c2) (w 0x5e04684a0802b 0x172a012c7610b01 0xf0417a85ad0566 0x1e22030c4bb07ba)) (q (w 0xb240f885dd0152 0x20d42e584a707a6 0x174c1968833057a 0x10fc2da8061020a) (w 0xe940098607087a 0x12ec27183b30776 0x174a00ac015093a 0x16ba00ac015028a))) (q (q (w 0x1862e183f90216 0x16b200ac0150bc5 0xf7c3be82910a5e 0x19e14585c10792) (w 0x54033829102e1 0x46c2d840678ba6 0x14bc04685ad0ed2 0x10fc24187ef0942)) (q (w 0xe943be84e509c6 0xe8c1ee83df0b96 0x127410280050bba 0x2343b4406b8792) (w 0x1494373877d0daa 0x13742e583df0666 0x17041fc85ad0792 0x5403385b500d6)))) (q (q (q (w 0x9c435f40158026 0x44c2d6859f0776 0x4c082849d0216 0x562e9801500ce) (w 0x177436e83a30b95 0x188c15587b70b82 0x12ec2da810f0b5a 0x1ae36e85ca80cf)) (q (w 0x2cc3ac816f05b5 0x16d42f7843d00d6 0x5412d85e300ce 0x178c03387170026) (w 0x1772033c013002a 0x1ae2e080f10746 0x111c214814d08d1 0xb4441584fd0bba))) (q (q (w 0x172c059806b0c72 0x178c03383c10c3a 0x1df42b940678b6a 0xb5c1ef83330542) (w 0xf2416d81d903ba 0x19c08a85b504b6 0x23417b4067802a 0x91c03583ef0caa)) (q (w 0xf741e0861d0b96 0x43c1d285b505a6 0x12ec27183bb0b5a 0x1fb203cc49d0bc6) (w 0x16b405483f90492 0x18242e5826b05c2 0xf7c1d284e3095a 0x127414c83dd0666))))) (q (q (q (q (w 0x1e41e485b505a6 0x45400a801300ce 0x43c22b4013802a 0x1fc34f8006802b) (w 0x28c28a40678232 0x15241d840798776 0x1b52066c323017f 0x1df419282e10126)) (q (w 0x42c292833307be 0x1d2437240938792 0x1f3418e856a81af 0x1dd439f40dd8252) (w 0x24c37d40f78776 0x43602084488127 0x30c063803d0dd9 0x10435d403d8892))) (q (q (w 0x50602086788257 0x17e2049c4c70125 0x28c35a4143861a 0x53637c8012828b) (w 0xf741ec81130da9 0x12740a2414f817e 0x15bc0a141458776 0x167c0a280f10bba)) (q (w 0x1ae41b281050226 0x1c7419d86e48287 0x3c42e085dd0252 0x414089859f028a) (w 0x16d404985ad0666 0x18bc323416b8026 0xf8c372840d08da 0x3c42e085dd0252)))) (q (q (q (w 0x6fc05985cb0db6 0x18ac3d1863f0726 0x5ac0a78375096a 0x24c26385ad0286) (w 0x53400984910b6a 0x8cc2eb85d30d72 0xc920a1c013098e 0xbec22e403d807a)) (q (w 0xe5c22485590b06 0xdb20a6c34b0722 0x15b422483e1106e 0xf629c8325007a) (w 0xf20b5c0a9062d 0xccc215812b029a 0x131c1ee83df0752 0x4ac01e414d821e))) (q (q (w 0xf1c08784c702df 0x172a0b8c14d0786 0xfbc39d800702d6 0x1b4c046809d014a) (w 0xfc43cf81230c72 0xcd419885dd0b3e 0xf842a085c106d6 0xf0c0b883ad003e)) (q (w 0x12ec0a683c1078e 0x4c24e810f0a0e 0x10ac248814305a6 0x15f42a1401f8b6a) (w 0xf402086e10192 0xfc201ec42b0922 0x1061f083350662 0x3c412d80d70bb9))))))) (q (q (q (q (q (q (w 0x10ac102812901ba 0x48c354866281af 0x7ec36981190fe6 0x1704051829700f2) (w 0x2cc2e582cf01ae 0xe441c980a9004e 0x131c2d6814f06ea 0x16d400f842b093a)) (q (w 0x50c16985070976 0x51407840d78026 0x17e42cf85dd0232 0xf7c1a5834f06d2) (w 0xcca0a2c5ad022a 0x50c0a280d7022a 0x35e00f85b50856 0x16d426381150079))) (q (q (w 0x35c1e183c70286 0x4a438685c0807b 0x10206bc49d0246 0x16b408a80d70646) (w 0x10ac00f803d05a6 0x7e0a185b50922 0x175a01ec3c906c9 0x6fc226401f803e)) (q (w 0x118c2f3804189de 0x15340a0850e81af 0x102423681f3055a 0x6c2e085dd0926) (w 0x2cc2e5811b0db6 0x6fc2d68291015a 0x1e8c1c88393004e 0x15dc1ba84b50c56)))) (q (q (q (w 0x1be427583650a0e 0x24c26383dd07be 0x6e009801f0b6a 0xdcc1c680170185) (w 0x1f40e381bc804f 0x23401c830b0362 0x1a406180c7072a 0x131c119801a8127)) (q (w 0xc540de401b8026 0x24e1b780928287 0x131c00d82330665 0xdbc196401b8026) (w 0x2a42bd414586e2 0xafc0f38393065a 0xe240d8837306f2 0x1ac20a6c3bb093a))) (q (q (w 0xdc07280d10d02 0xaec05d80fb06b6 0x534051806b0b96 0xbfc003804900c6) (w 0xa442cf84d502da 0x16b41e481130776 0x41426386fb0b6a 0x42c18080130a06)) (q (w 0x126a035c01f0036 0x12ec2e287e308aa 0xeec3cd82e3065a 0x17420a6c2ff0a0e) (w 0x85407885bb0746 0x16740a68221048e 0x1ac2d981130cca 0x6e00d801f0026))))) (q (q (q (q (w 0x113c0f987d70829 0x99c14d81d70e16 0xf72035c58b0926 0x20da0a6c3c30752) (w 0x53e19286d50892 0x2942ee8317000d 0xd542e085cb013a 0x17d405480b30942)) (q (w 0xe5c2cf837308ce 0x53c1a583690722 0xf7c0a685b50256 0x7c1ee83a50666) (w 0xe3c3bf416b8036 0xfdc36941718616 0xcb43c1863909ce 0x12842e0847d06f2))) (q (q (w 0x5c439d808d0ce2 0xc0406c849d071e 0xb4c28384bb003e 0x1f920c9c0130036) (w 0x1ac20a85c1028e 0x2b433b8517088e 0xe542e580a90162 0xf0401381930e66)) (q (w 0xb4c28384bb0792 0xf841b3832f0256 0x7c2da816f075a 0x5340b583c70026) (w 0x1e3a035c4c70036 0x172c1be83f303f6 0x1b0c2e0842f0da6 0x5c439d808d0ce2)))) (q (q (q (w 0x36424e838f061e 0xb4c283801f0602 0x4c26d85b50036 0x40c2fb87548257) (w 0x1a0c20a80a9028e 0x172c1678677088e 0xcb4034812b083e 0xf0406c806b0766)) (q (w 0xcbc16985070976 0xf841b5859f06ce 0xf1c2da816f075a 0x6c0b584c7029a) (w 0xde406a406b8026 0xfec196819109ae 0x3c43cf8313027a 0x17741f28567085a))) (q (q (w 0x12ec0b7832f00d6 0xf1c18085070b6a 0x1274263816b0782 0x534169801f0026) (w 0xbfc39c406b8036 0xda41c8859f06e6 0xb6a06ac3490696 0x1cfc02b825b0d52)) (q (w 0xcb4183843d068e 0x172c254849b0f06 0xe641ba83930166 0x16b425d80d50aee) (w 0x4c26385b50a0e 0xccc03582d3003e 0xd9c00d83dd074a 0x5dc3b440d587be)))))) (q (q (q (q (q (w 0xf841b6814f03ba 0x40e29c80bf0ada 0x20dc2cf81190125 0x12a43c1849a8127) (w 0xcb404980b30b96 0xb8c0138103065e 0x141c2d684bb0776 0xf1c1e082d3098e)) (q (w 0x1ac06a85b50786 0x45400d801f0026 0x84425040278036 0xde4196406b891a) (w 0xfec18984d700d6 0x129c2b380f10c82 0x177418084bb07ca 0x4c24e84290a0e))) (q (q (w 0x108c00d82d3003e 0xcc3514013804e 0xe0a00dc1fb08f2 0x3c427584c70df6) (w 0x1462013c205003f 0x6c2019c0970122 0x79403b80ff01ca 0xd2c1d486ec80d7)) (q (w 0xf7c1ee8333072e 0x1ed41b5844080ef 0x143c28f804500ee 0x1de005808f0a22) (w 0x24e27486510b4d 0x16ac2dd86f707f1 0x23433a80770126 0x5a426380c3018e)))) (q (q (q (w 0x7b42cb40938166 0xb0c281865105e6 0x28c313851481ab 0x3542d585bb0776) (w 0x4140858113004a 0x24e00980270126 0x1de2072c10f0565 0xf7c1ee839306ea)) (q (w 0x1a0c1c587e68207 0xf1c1e184b9089e 0x145c2c285750206 0x19d43d3850f0a16) (w 0x25c04882a3053e 0x1cdc3dc80c7044e 0x4c0b484c70166 0x3940f8849309d6))) (q (q (w 0x39604981150126 0x147406d807305b5 0x2d41ef83dd0006 0x131c03b40db8016) (w 0x40e063801302d2 0x102c24582df0bb9 0xce409183eb043a 0x127426380bf019a)) (q (w 0x12ec39f8435028e 0xa5c1dd86270bae 0x102c3e040cd8b5a 0x76c3de820f05b6) (w 0x167c06683e106d6 0x175c07b84910232 0x16b41dd82970c4e 0xe540dd829f0b82))))) (q (q (q (q (w 0xc1bb87970d82 0x2c04684bb0206 0x19d406d83c3078e 0x3940598737018e) (w 0x45400981690126 0xdd401640938126 0xe4c1ef83dd0666 0x1bec179402d872e)) (q (w 0x3443dc860d053a 0x27c08d80ed0b86 0x1dc2d783bb0522 0x2c01683c90baa) (w 0x30c063808d0cea 0x4c0b484c70166 0x25c090402d8126 0xa41a9840d0f4a))) (q (q (w 0x33430285e2819b 0xe5c05a801302d2 0x1bec03040b58166 0x109c0ab4061898e) (w 0x18141a9840d01ae 0x4c0b480b500c2 0x2cc1cb80290726 0x3362ae853280c3)) (q (w 0x6ec03040d78622 0x2cc04987130eb2 0x51403e4061805a 0x1354003804700c6) (w 0xeec0b682e303da 0x17542d785a30522 0x44c03083c10792 0x4c01681050216)))) (q (q (q (w 0x1f4c16d402d8126 0x145c3d380af0e96 0x24411386c90546 0x124c0f8812d0f72) (w 0xfe2023c0b3022a 0x16bc02385c30a0e 0x31c33a800b00ee 0x4540598737054a)) (q (w 0x131c049802d05a6 0xc7a016c01302d2 0x18e2023c4330602 0x7ec11e82950e4a) (w 0xe2c20740618952 0x25c28e409388ce 0xe4c06180c706ee 0x170206dc397061e))) (q (q (w 0x25c376401f803e 0xf741c980c306ea 0x28400340e58666 0x2004148816d101e) (w 0x8fc0d582bb0b5a 0x178c2e983650a5e 0xe9401680130b96 0x7e2e0801f07ba)) (q (w 0x39207bc02d0b95 0x31c1cb83690046 0x1eaa06dc3df01b6 0x53406486d5007e) (w 0x100a01fc30d012a 0xd542bb40e58096 0x40e23383750bea 0x8c03b83770005)))))))) (q (q (q (q (q (q (q (w 0x30c1c983970016 0x4bc0074023818e 0xbec3d0400f8cf2 0x3c28c85590b06) (w 0x394023400f87c6 0xfc2d685d70cfa 0x172c05483670616 0x36c05880ad001e)) (q (w 0x124c0098169005a 0xe4426383df0666 0xf7c19984c70206 0x1b3c00a400f87ba) (w 0xccc0a6826b0ac2 0x4441904015807a 0x7e412685710f82 0x170201fc49108da))) (q (q (w 0x3c42ee801f001e 0x1bdc41685ca801f 0x342b18098803f 0x30c064838f0892) (w 0x2fc2988095008f 0xf0c1e387b5064a 0x124c02340998926 0x2443ee40478a6a)) (q (w 0x7a023c047012e 0x3c1e485e3005a 0x126c37485d6803f 0x19dc171832d08aa) (w 0xce419e85cb0b5a 0xe9404c832f075a 0xb40098169098e 0x12ec249800f0782)))) (q (q (q (w 0x1cc00685468133 0x66c0db81f50162 0x81c3c380c30192 0xa6c13380950842) (w 0x24c3a7841280e7 0x161402384670716 0x1aa023c53d064a 0xeec028811903a2)) (q (w 0x16b42cf82cf0cee 0x1cc023836b0b96 0x5a404c83e106ce 0xf04078802d0026) (w 0x3c1e183c70792 0xf242f184bb003e 0x3c42ee85c1001e 0xdfc1f3878e801f))) (q (q (w 0x18410c880d09c6 0x1bdc2e5823d03f6 0x1aba00fc4bb093a 0x2a42e582cf0952) (w 0x8140b484c70046 0x11e009802d001e 0xf8c00d83ed09cd 0x48c2eb80070922)) (q (w 0x20f4375880d013a 0x174c14586e70d7a 0x8f424e83dd074a 0x3c07b8013077a) (w 0x102401f85c68037 0x1e8c3138391054e 0xa5c1ba839d0c56 0x542d485770146))))) (q (q (q (q (w 0xb42e6803d0dea 0xf741d2833307be 0x11c00d8023015a 0x4c0b4800f040a) (w 0x189431c4015898e 0x8f412d8421053a 0x1a8c28384e2807f 0x8f401f86570266)) (q (w 0x2a400a82d3093a 0x6c1ee8023074a 0x4c0b484c7008e 0x1a00ac00f040a) (w 0xef427f81ab013a 0x6e00f85cd0baa 0x68200fc4330741 0x195c04681330ca6))) (q (q (w 0x8f40fd80610eae 0x3c24e80f7008f 0xb143fe40518026 0x195c04e8133000e) (w 0xef4395803f0eae 0x6c02885cd047a 0x4c24e80150792 0x56202800f005a)) (q (w 0x17743b880a90045 0x54263820502d2 0x6e009800f01ee 0x11c2ef872b0ee1) (w 0x3dc1de801b0792 0x540078013093a 0x8fc286859e801f 0x5608285ad0522)))) (q (q (q (w 0x42c08a80130ba6 0x3e07b800f0226 0x3c428183830b81 0x2cc05a87588037) (w 0x178c2e085cb0792 0x31a00dc5d30036 0x24415182270636 0x7c409085ed012e)) (q (w 0xb62e485bf0166 0x23425083730e65 0x89c39b83bb080e 0x2cc0f883db0b5a) (w 0x10942e085cb0bae 0x5a400d80f1005a 0x1cca00dc00f0026 0xc1bb800101ae))) (q (q (w 0x2c33a83c700ee 0x2cc06180c70046 0x90434d801e8003 0x13d42e981390516) (w 0x174c33684e88047 0xfe0c285e2805b 0x2cc0118423005a 0x174a016c013001e)) (q (w 0x172a023c02305d6 0x2016c01b005a 0x5a426384f5080a 0x6102800f0026) (w 0x1463ac8407072d 0x136410e40618166 0x1cdc2f1808d0caa 0x127403083c10792)))))) (q (q (q (q (q (w 0x108c180882707fe 0x4e400f80b30912 0x42ee800f0026 0x7f423a848c80c3) (w 0x12ec25386590506 0xff40c2849d0bc6 0x18430583e50ed6 0x4c24e80010272)) (q (w 0xb42e5800f0846 0x9c33940018036 0x177a00dc00f00a2 0x174409086510412) (w 0x42c05985ad0036 0x5a42e580230b82 0x6e000800f0026 0x41403c80d50cc9))) (q (q (w 0x42c10280250226 0x4c2e580f1007e 0x6c000800f0846 0x8c02380f08047) (w 0x45400780130036 0x23441c40018002 0x120424e848709ce 0x8e39a85ac8037)) (q (w 0x1fc435980a90d32 0x12240f1860d0fde 0x7c0c3843f0902 0xc14027813b104a) (w 0x13d4180849f0b82 0x29a012c23f0846 0x135c23e84a1010a 0x80417787f104b2)))) (q (q (q (w 0x7c359819102f2 0x205c312822f0c2a 0x42c04a80c30152 0x8fc180849f01b2) (w 0x1282013c43f0fde 0x1fc412c847d01c2 0x6440bc820105da 0x18941178615003e)) (q (w 0xeec3f7823f102e 0x44c00a402d8522 0x2a407c808d0186 0x16b41dd8291005a) (w 0x9411f843f004e 0x13d4180849f0b82 0x4c00780010846 0x2a41dd8022802b))) (q (q (w 0x48c09a87f10036 0xfec1ff847b0912 0xc0424f85c1093a 0x5411f842309ea) (w 0x56009800f0002 0x81c0fa80b10a59 0x25410580c30336 0x121a011c49304ce)) (q (w 0x8c2d683bb0142 0x5a4004813b003e 0xc0424f85c10b2a 0x454211800109ea) (w 0x4c00780150ba6 0x8c41780c8804b 0x832011c267012a 0x5e0f7848b002e))))) (q (q (q (q (w 0xb1c31087290fe5 0x9e24e84bb0952 0x11f424186fd0471 0x138c162861a805b) (w 0x128404684e104b6 0x5c08a849d005a 0x12841bd8728805b 0xfe05480c3011a)) (q (w 0x5c0138507005a 0x124c00f812302f6 0x8c2d683bb004a 0x170400a85d3022a) (w 0x108c0008301093e 0x10fc00981690b2a 0x60200bc00f09ea 0xe40ae82390c3e))) (q (q (w 0x30c06480070152 0xfd4243808d0136 0xb2013c47b0912 0x192428386bf02b2) (w 0x7c0918017087e 0x8c2d683bb004e 0x45401281690b2a 0x170424980150ba6)) (q (w 0x108c0008301093e 0xfc009800f09ea 0x8c2d683bb004a 0x170400a85d3022a) (w 0x427a8301093e 0x4c0b485950846 0x48c00d4017801e 0xeec00b83fb07fe)))) (q (q (q (w 0x174c08a80230b5a 0xc0424f85c1002a 0x5a424e84f50b2a 0x400784230026) (w 0x5fc0e18638802b 0x1d7c402823d0f66 0x1274078823d03f6 0x540af800f0846)) (q (w 0x197a000c0130002 0xc3c1cb400f86f2 0xddc3c940138162 0x1a0c2768396802b) (w 0x13ca00bc0b30d8e 0x1a8200dc4b70552 0x5240a5401f814a 0xd3423383908047))) (q (q (w 0x8fc31240258e42 0xb622f87f6804f 0xe613782770d29 0xfe268845b09a5) (w 0x30a007c3b5001d 0x1efa005c0c70016 0x14ea023c153061e 0x492030c4370dc6)) (q (w 0xe9c192406b84e6 0x1de36f82d880e7 0x107420b81cd08b1 0x216232872680f3) (w 0xa049c0910a1d 0x6d204cc6c10f72 0x90a04dc3e30822 0x66416d40a78092))))))) (q (q (q (q (q (w 0x98c01140ad833e 0x18f40358091012e 0x7c424782270c1e 0x2c440481de8047) (w 0x14fc29b85170a8a 0x1ae16d82d7036e 0x38c193832b077d 0x1a0403f40b586b2)) (q (w 0x13402987a8817f 0x35e16e855481ab 0x1c6a020c04109e5 0x1a5c12584cb102a) (w 0x45408584af046e 0x3661d7848f07ba 0x1f2206dc06300f5 0xa3407740e1891e))) (q (q (w 0x1162071c1e70d02 0x25c04940e5839e 0x961a580248127 0x3be12781a30b71) (w 0x19e404b800d0c1d 0x3de1b880a681e3 0x7ec10c822b0a35 0x1a340e7823881f3)) (q (w 0x1112081c4ab02ca 0x44620083fd067e 0x19342c486890831 0xf940fd837b091a) (w 0x6340c784a30956 0x1a9c10981108237 0x94c08d80f90106 0x123412a84bf04a2)))) (q (q (q (w 0xf94255818d06f6 0x131207cc4a303f6 0x1e2088c32b0626 0x44419684c10632) (w 0x6bc10e8087091a 0x1dac20083fd067e 0x12ac0b28191027a 0x3e425181fb07ca)) (q (w 0x123427b80e480f3 0x7ec04180870472 0x10642c4835d0946 0x20e25583e500f2) (w 0x4f41fe81af0439 0x12f419640878946 0xc6431b40e58c82 0x123407284c50652))) (q (q (w 0x64422981030112 0x10641ae8083010e 0x12ac07c80790b12 0x1e625181fb07ca) (w 0x1c09f8309000d 0xf9420c81670107 0x1002044c4ab00f2 0x123409e80870702)) (q (w 0x8e434484f7058e 0x59c2c480350206 0x128c0fd83e50106 0x10b404484ab00f2) (w 0x6dc19a820e806b 0x1b8c16d82d709a6 0x92c13c4079886e 0x6ec23184cb099e))))) (q (q (q (q (w 0x2cc38987990726 0xc4406688108107 0x22604a8106810f 0x336193832907a9) (w 0x8a400580290131 0x26605986c70c22 0x39611b81bf0e35 0x9a07cc0d101fd)) (q (w 0x125c26640278572 0xa601480868207 0x38a043c3570169 0xa8c03b40b5823e) (w 0xc941e6804080ef 0x18f2020c7090b1a 0x123c13980e1033a 0x12c41cd84ce81c7))) (q (q (w 0x125c13a85f2820f 0x3de02b80f68223 0x46e1c983c70051 0x1f8208fc0b30e66) (w 0x1034302412586a2 0x2cc00b83c90257 0x13041e884fa802f 0x30c08680c8825b)) (q (w 0x76413682da8193 0x3961e480e4821b 0x382097c1630321 0x1e41f04135815a) (w 0x132a03cc3af04de 0x4ee1d583d9066a 0x52602880170eb1 0x3ae07580d10e5d)))) (q (q (q (w 0x2ba0a5c09d0e09 0x2d403a40ab8156 0xed433f40af851a 0x7ac15a80f8829b) (w 0x5842e040f98d02 0x2cc1e48050829f 0x5c3cc40518bba 0x178c2ee80510792)) (q (w 0xabc1318746802f 0x15843d58551012e 0x118c1ba830d0276 0x124c1c98015072e) (w 0x2cc11381510f72 0x12cc393405183e2 0x159415783ab04c6 0x25c04985110a9a))) (q (q (w 0x20a43a341578122 0xf0c1e381570c1e 0x89c0a8815300a2 0x42f080b30f72) (w 0xb4c2ee801709d6 0xd8c34a401783e2 0x19d406383d70e4e 0x25c23187a7016e)) (w 0x6ec090811f0122 0x1ee40f880b3044e 0xa3 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,253),(1,1918587496001439842308),(2,139103724535861),(5,2147663877),(7,17114554525),(9,6912983047),(10,770067),(11,126456789655605),(12,125355601207437),(13,69825297080375),(15,1031425481885761669),(16,3837386691973973352455),(17,4611933745546703175702),(18,57181517520975),(19,869295345141883030),(20,3763487110844574400551),(22,68726725247027),(23,9408978994412817670304),(24,113260906021007),(25,224853684822022),(26,127008962437301),(27,7305658333200229924999),(28,4649142491166938611741),(30,8523472928),(31,68726725247036),(32,1837538473801269324),(35,6912663559),(40,38085775463281596446449704),(47,61662338081325388810788996),(48,119688268350334854356123680),(51,936845490053595281),(53,160950341134414148100799217668),(56,1148524020133961878),(57,1837537373685661772),(58,6494042131851214160008),(59,292764215503224854),(60,37783211912949114104709149),(63,7674638256169058181253),(65,309520072138516145182024826908),(66,68725651243059),(67,9298154423580121088150),(68,29139004432392),(69,12282208403),(73,216057591799814),(76,34088551710748),(77,3837386693622905561120),(79,869294245227503764),(83,936836693155217543),(85,255033179546539802133392449540),(86,59927746158624),(87,544751954929953648937278734472),(90,8117436684477601554572),(91,51680737902599),(95,62871263900930671130058885),(96,522450546083667988),(100,224852879605780),(102,17047478477),(106,932333094333194373),(107,4685714520729613260947474187731089),(108,572025878461448221),(109,7674638256168252833927),(110,31435797894589808457883654),(111,224854020571180),(112,69827377856572),(113,572025875844210733),(114,8523849775),(117,3914975527546003480695239466950796),(119,12819341489),(120,30240126795781),(122,4685932413564955721732),(123,923325895078453383),(124,67102504229049476595196046),(129,68726724976693),(131,563013731471810620),(134,562985690569449504),(136,68723033915421),(141,30830633985991343165726742),(144,459397402118651924),(146,69827377619015),(147,287220224957064504802296365062),(149,4685936917165656825878),(150,1153061708849963198),(151,837770147548946567),(154,4686035980413802225696),(157,563017031416004685),(160,29139809861637),(161,1071978770997584007),(162,14631444625),(164,572013783833567254),(165,12147925126),(166,986391683225854100),(167,77078282130749906077515828),(170,554006529867948068),(173,6308978710),(182,990895282853224595),(187,468400752277233669),(193,32989040254996),(194,127558852010039),(197,4648863265240792809516),(203,563007134804353069),(205,292763115857379348),(212,5111771392894879038909064716451988),(224,77378373727311667563593878),(228,74357940746170613403664532),(240,2361444477154332344336),(259,32988905898004),(263,3320765255823988736044),(271,9076653869361651949718),(273,463906499438460975),(279,855785096552431766),(283,69827377741886),(299,106115557138606),(317,3691323409),(318,1153027619828244625),(320,1148517422460141725),(323,1153027619828441104),(326,106115557081245),(336,1819524072808636460),(354,12819292332),(355,140200551833772),(357,2751725575),(362,572024227247915055),(393,1148545463832297679),(402,224306412503116),(417,563017030878896181),(426,468430992672677920),(476,14832746653),(485,69827176489039),(487,4685900878472160854060),(503,3691225108),(539,4612208486566060204064),(548,27447713796),(549,314474553005990653243618181164),(560,77078319285472674836906174),(588,30527775292244086690578438),(592,125908847050900),(609,828761849185247365),(618,8117414157133615865989),(632,69827176046639),(640,3763563672035219521540),(648,218254266122244),(649,22542136033297),(651,222652312633348),(652,224851335888900),(656,3252489),(657,3350793),(660,3219749),(661,3252517),(667,216057927548972),(669,217707194990636),(671,222105241501740),(677,76169447925711987191185568),(679,9408947493957323702462),(681,3350847),(685,3252551),(688,222657145061452),(691,15504023716),(692,3984965149812410720297),(748,16913301621),(756,67624126308374),(760,572025879938170940),(766,4095636601008770613294),(769,1148519072331612310),(784,9224480056518695641235),(790,9002857885867424759941),(792,69827377405981),(793,743151116342337574),(794,828761849185288349),(798,522450545815232548),(804,9408668240540165546134),(805,68723839320117),(807,8523399223),(811,9002857885867559002276),(819,8389378077),(821,477902286077393007963029151904),(822,9999482902),(826,3691061255),(827,1148555359906676919),(828,29139205685253),(832,106115355779217),(834,68724644380689),(843,69827377725500),(844,9224227824150620029085),(846,15301681193),(852,79169199677481),(853,8191183131675536392342),(856,6494006103054195196039),(859,77380661402821421431185430),(860,15302197353),(870,563013731270230075),(874,405368501919383568),(877,106115154485405),(889,4021840609816753848364),(895,69827176292384),(896,572025876515348512),(897,1918587497101152796676),(901,1819489987478298665),(903,571992890025566240),(908,68725785501725),(913,292766964148076561),(915,68727664771132),(917,12282159236),(918,62870636553997930703454343),(920,8389353504),(921,5503500343),(923,4362256404),(925,35736074240020),(930,69827377504311),(931,562982942461566996),(942,6308986897),(943,8523251547150365376678),(948,2751627281),(950,8523849838),(951,51681744396309),(955,1130537661654139028),(957,8523579457),(960,4362567728),(965,573459),(968,342311506978865158),(971,3691298835),(972,6308683814),(979,30829305680793252013326340),(981,3800434644936837709828),(986,26575888460),(989,8523849790),(994,4362584112),(995,1112492474403037348),(999,255033179546553315131432206357),(1000,563013729055580196),(1002,3505232696561084252204),(1006,1842028877946437636),(1012,55617340012335922936791142),(1017,9408695262138332397718),(1021,98530332310453589293457414),(1023,7637744768020833747080),(1024,10805051420),(1027,562985691710447648),(1028,17593662578695),(1030,1031427681043259561),(1036,427883747250061316),(1039,51682348367889),(1040,405366852517289988),(1041,631424986976103888759909777558),(1043,1112516666678870180),(1051,2751643665)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2726544,get4 s2726544 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2726544 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x48c09485670bad 0x101405980510046 0xb4c00284eb0bc2 0x612002c017040a) (w 0x88417882450862 0x17843188801040a 0x40598225053a 0x2da011c1f105a6)) (q (w 0x25c1d58517079e 0x96c3a387270122 0x6ec154853f0046 0x38c0598227044a) (w 0x42f08505095e 0x7c400b80050bc6 0x18c02487fe800b 0x15c0038681065a))) (q (q (w 0x3cc26a816d01a2 0x16b4144814d01da 0x5e08e83a5075e 0x64419684550285) (w 0x34402b8055000e 0x3b407984d502da 0x1cb405e4023829a 0x40407c80e9019e)) (q (w 0xee41b7806901fe 0xf242f182c30046 0x16b404182890782 0x5c08e822105a6) (w 0x6ec01c40238b82 0xb401f85e9044e 0xf2436a83350996 0x199c1f08731078e)))) (q (q (q (w 0x167c00b80230216 0x2cc24780050b82 0x206200bc0010bc2 0x27c2d68667011e) (w 0x30c00585b50cea 0x44c13d8685018e 0x2cc00285c1002e 0x16b200bc0010bc2)) (q (w 0x5c04680a307de 0x1782002c0050b82 0x3dc2cf401781b2 0x9d41d780848047) (w 0xa342d6402d8222 0xf240e082f10cce 0x42f085e30a0a 0x1da401180068073))) (q (q (w 0xbf41c4808d0142 0xf441e983b9065a 0xa3406b80308047 0x1aac080882308a2) (w 0xb42d680230cee 0x121423b848b0406 0x12a403886030b82 0x8bc00085e10072)) (q (w 0x1782011c5b50576 0x7bc08880318002 0xfe03886030b82 0x5e00083c9002d) (w 0x10c01f85e30112 0x8c400811d0b3e 0xc2011c2d30b6a 0x5c16988010c62))))) (q (q (q (q (w 0xfc16988010bc6 0x5e2e582d31002 0xa3401fc02d0b59 0x19242f081e90a96) (w 0xbe01c8027005e 0x87c12b866b0f8d 0x9c00b802f0b82 0x172c15d822f0046)) (q (w 0x8e0fd84c2802f 0x95c174801900e9 0x29400f862d0436 0x167c143804d094a) (w 0x7ec01185b5106e 0xa3417480748033 0x9f4026805301d6 0xc943da881e804f))) (q (q (w 0xec28c8511005f 0x1cc406180c70122 0x9c2cf81130d0a 0x170401685ad0142) (w 0x178400482bb0032 0x144c2da40198002 0x167c01685c10046 0x640828801023a)) (q (w 0x2e400380010bc2 0xb4c00b80a90176 0x1da42cf40178b96 0xb4c400811d012a) (w 0x13540d9828c8033 0x10c0cb859f03c2 0x51c3e8817502e6 0x175c35c82390252)))) (q (q (q (w 0x2841c484a108ee 0x124c2da82d30606 0x3ec069832c8047 0x15a2013c06301ee) (w 0x1ae41ee80dd0992 0x144425087b50bae 0x20433c8791011a 0x20dc02186850ed2)) (q (w 0x74013859f0226 0xb42d683b90b6a 0xe2200ec0010bc2 0xc0c050802308de) (w 0x6415d801d000e 0xee4045823f0b6a 0x17042f0802d0b5a 0x172c00b823b0002))) (q (q (w 0x14c057401d800a 0x1c2cf84d5009a 0x22c05480bb106e 0x40427c80cc8047) (w 0xb9c14681cb039a 0x1c013859e8073 0x9e04680a10ed2 0x16c02e812f000d)) (q (w 0xe434c802701e6 0x122c1bc8239065a 0x8c00e847d0906 0x16d400c82bb0772) (w 0xb42d6808b047e 0x8ec00085c10bc2 0x7600285cb002e 0x141417981a500bd)))))) (q (q (q (q (q (w 0x1c036810107a6 0xdd41cf4023864e 0xc941e083a70962 0x1a1403784490202) (w 0x167c0c88113106e 0x8c00484d500b2 0x42f080cb01a2 0xd8407d40238692)) (q (w 0x2d4358402781fa 0x167c18a8049006e 0x2340508769000e 0x8e013802301e6) (w 0x20dc1d380091041 0x167c09d8727000e 0x74c03d84af02c6 0xf4c1af83570bc6))) (q (q (w 0xb9403781010782 0x16d4073825b051a 0xb42d68493047e 0x411d85c10bc2) (w 0xde15d80270692 0xb2c1ee80811031 0x44c41b86850ed2 0xe405f859e8073)) (q (w 0xf043ae40098012 0x1b405381010b3e 0x3a40438009000e 0x34401b8023074a) (w 0x16d400c82bb004e 0xb42d6808b047e 0x8ec00085c10bc2 0x1c06a859e8013)))) (q (q (q (w 0x2405480bb106e 0xb42d6808b003a 0x16d400c80010bc2 0x5c11d823f0b82) (w 0x1702002c0050b96 0x67410340098db6 0x112a00bc27301c2 0x153415640198756)) (q (w 0x11941a1401d8a6e 0x9e13680de8047 0x174a011c0230415 0x41c03c4037800a) (w 0xee1e1815a8073 0xe4a021c29f100d 0x11c43bb404d8a02 0x14e09a82a080a3))) (q (q (w 0x19a02ac0a30b81 0x7fc2e04059828a 0x1761d383dc80b7 0x55202fc2cf0259) (w 0x2b416d8343032a 0x1702031c2650926 0x4cc2e040678526 0x1b610b85c080d3)) (q (w 0x1702037c21b0b81 0x2742e04071843a 0x1e605285c080eb 0x170203dc4a50b81) (w 0x4dc2e040818946 0x21611e85c08107 0x1702043c1fb0b81 0x4f42e040898272))))) (q (q (q (q (w 0x27609f85c0812b 0x170204fc6570b81 0x6a42e040a18392 0x29631a85c08147) (w 0x1702053c2810b81 0x7c2e040ad901a 0xd601a85c0803f 0x9a057c14b0b81)) (q (w 0x125c011402784c2 0x2d619e84388047 0x9a424b84cf0686 0x2e637f820e816f) (w 0x1f4408181290169 0xf1c01c40b58312 0x193c09580f48073 0x25c1e480b30f32))) (q (q (w 0xf4c23d854e817b 0x8e1348022817f 0x30e06482cb0065 0xb5a00cc0190ef5) (w 0x2cc156405380a6 0x1041ba85530726 0x25403840418bfa 0x66438080b8812b)) (q (w 0xb5416d83ab074e 0x9a42f88343022a 0x17205cc48f095e 0x2b42da40c9878a) (w 0x9c278870e815b 0x3242b0832500a6 0x14e25781170d0a 0x172044c0890b69)))) (q (q (q (w 0x12a402f405d820e 0x32624b87d080bf 0x16d2034c0690b69 0x10c42da40cb8866) (w 0x12e02585b4819b 0x16d2041c0830b69 0x5642da4085810a 0x3460af85b4819f)) (q (w 0x16d2027c04f0b69 0x5fc2da40d382ba 0x35e0be85b481ab 0x7206cc1810b69) (w 0x2d40304017802e 0x24428b85110e16 0xb2c0a08583024e 0x7613484970186))) (q (q (w 0x1840ef83ab005d 0x24c28885190a8a 0x17424c80970122 0x6dc24b811504d2) (w 0xd4c020402f8c96 0x1db4327813b0036 0xf243a287bb01ca 0x34106401b895e)) (q (w 0x1c2006c097018a 0x44098405d80f6 0x98c0f980c90416 0x302008c5290a6e) (w 0xd441c9409384c6 0x3bc06a40b5872a 0xf2400940c18462 0x4c4295857e8027))))))) (q (q (q (q (q (q (w 0x2ae0cd80aa8187 0x1f402b80650659 0x30c05b406581b6 0x24c379802280fb) (w 0x12cc03e80c88047 0x1a1401180970316 0x6dc008854503be 0x18c249878105ae)) (q (w 0x35a008c269022a 0x1a011c22d01de 0x252025c04b009e 0x1b32027c08100ce) (w 0x75c00e406784c6 0x7608a8781021a 0x7c411180ab0e6d 0xe438c407d822a))) (q (q (w 0x97403e403984de 0x1f608a80f10306 0x14ea01cc10f0071 0x202204ac26304e6) (w 0xe9c03340ab8226 0x3401d87aa816f 0x540f880b30c9e 0xf240a4400d8792)) (q (w 0x2f605e81208077 0x1f3a061c0cf0461 0x114405f40c583e2 0x97406240bf8626) (w 0x33e0f8822304ca 0x18f40ca829f0189 0x1f406782db05ae 0x7c411181150926)))) (q (q (q (w 0x1c024806480fb 0x24c00b404980fe 0x1dbc01e40178926 0x10201ec3c9024a) (w 0x5c01e85fd016e 0x3943b682370276 0x12bc24980bd0792 0xf601880b90062)) (q (w 0x3c414f809100d5 0x18c32582690242 0x12c06c4041822a 0x16bc2e680d10116) (w 0xfc018404b819a 0xd1c02b859e807f 0xbc1b380b10156 0x11841e0801107be))) (q (q (w 0xb4c26382fd00a2 0x192c14e811500c6 0xcb2017c2690f02 0xfc01780bf001e) (w 0x10d42ee80cd0096 0x40c04683a50246 0x62c04980670192 0xa740db81d50082)) (q (w 0x454325878100c6 0x124c01e803704d2 0x1a5a016c031005a 0x14441928095074e) (w 0x3400b80970066 0x2e400a82370276 0x4c1e580e50792 0x1ca006c493095e))))) (q (q (q (q (w 0x941ef40138756 0x840634017878e 0xcc3ee844908ce 0xeac1d380130f56) (w 0x5e00b8091012e 0x45400b84250021 0x62c049806700fa 0x1e04031807d036e)) (q (w 0xdc13481150c96 0xc4249802d001a 0xc4134801c801b 0x122006c037001a) (w 0x209c0604011828a 0x21c04483010196 0x5e00680ad010a 0x7602d807500dd))) (q (q (w 0x2cc247803b0035 0x209c35b401b8062 0x178c28483010196 0xf04014840b08da) (w 0x1e5c00a878b016a 0x19d400181f706ee 0x1cdc063800b0132 0x22426381150072)) (q (w 0x6c0598031091e 0x560028037001a 0x1fea00dc00d0039 0xddc3cb878b016a) (w 0x14ec059855b0a22 0x10c00582cb021a 0xc4059801d80ee 0x5601b8015022a)))) (q (q (q (w 0x172a00bc0d3002d 0x5c0034015802a 0x21400f80810036 0x5e0068089010e) (w 0x663b687010031 0x21c0b180bb0fe5 0x164354401b801a 0x17412d878103aa)) (q (w 0x17c00d8007013a 0x22c16285e3014e 0x13c01a85dd0032 0x4540868055010e) (w 0x131c284800d0062 0x5400b80310012 0x16b2004c037001a 0xc400ac48f0072))) (q (q (w 0x1b2004c009006e 0x340374017801a 0x6e00680708033 0x1e200fc00d00a9) (w 0x3403d4021801a 0xa60068086804b 0x282016c00d013d 0x34051402f801a)) (q (w 0xd6006814e8067 0x1c0a001c00d0005 0x34052403b801a 0xfe00680ae807b) (w 0x212020c00d0105 0x340344049801a 0x840208018801b 0xe9c36a4021804a)))))) (q (q (q (q (w 0x1bfc3bd83df00a6 0x12bc1e481150276 0x1401885d3091e 0x10600485d6800b) (w 0x4c10780270e45 0x10dc3ea4027874e 0xd54342802707ba 0x12541f180430136)) (q (w 0x182013c117084a 0x11429185210026 0x26c063800b004e 0x12541f1811506aa) (w 0x172c21280470166 0x1882009c0410062 0xfa003c007006a 0xa411a802f01a6))) (q (q (w 0x179425480250092 0x84000872b000a 0x9e00980290092 0x12401482cd0185) (w 0xfc003402f8952 0xd600285e2800f 0x1e2548025000d 0x8c4054866d0065)) (q (w 0xf400380d3046a 0x131c01a84a9005e 0xb4c0128021004e 0x124014840507ce) (w 0x4e0048013022a 0xb1c00680230059 0x34c11a82310056 0x94010803d000e)))) (q (q (q (w 0xbc25480490052 0x1e2c08d8796800f 0x26433a800306ee 0x45439b80c70016) (w 0x13439940038166 0x19d43d3822708d6 0x31c03b800b011e 0x2cc00181090e76)) (q (w 0x177a001c0130b96 0x2400283e7000e 0x8c015803e800f 0x9400680170032) (w 0x1fa43af8035058e 0x4c169800701a2 0x1400180490052 0x6ec3194003806e))) (q (q (w 0x72003c18b0036 0x2e00180b3022a 0x20dc0ee81770075 0xc2006c0030ed2) (w 0x2e01b85cb0016 0xb6c12d8261000d 0x46400881d50f8a 0x7c045800f0b3e)) (q (w 0xe400a82cb001a 0x1a740188115021a 0x9400085d9006e 0x2c0148221006a) (w 0x480050006 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h36 h42 h56 h59 h64 h79 h81 h100 h108 h120 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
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
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u106 := (R (R (R Z4120 u42 42) u56 56) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have u107 := (R u108 (R u106 (R u100 Z2251 100) 106) 108)
  have u112 := (R u108 (R u106 (R u100 Z2260 100) 106) 108)
  have u124 := (R u108 (R u106 (R u100 Z2263 100) 106) 108)
  have u76 := (R u108 (R u106 (R u100 Z2264 100) 106) 108)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have u12 := (R (R (R Z3936 u56 56) u76 76) u120 120)
  have u43 := (R (R (R Z4129 u56 56) u107 107) u120 120)
  have u48 := (R (R (R Z4137 u56 56) u112 112) u120 120)
  have u60 := (R (R (R Z4162 u56 56) u120 120) u124 124)
  have good : Claims4 f s2726544 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u121 Z1274 121),Z2591,(R u1 Z9 1)⟩,⟨(R u1 Z408 1),Z1532,(R u121 Z2939 121),(R u1 Z408 1)⟩,⟨(R u79 Z775 79),(R u106 (R u100 Z1752 100) 106),Z3263,(R u79 Z775 79)⟩,⟨Z1038,(R u106 Z2152 106),Z3816,Z1038⟩⟩,⟨⟨(R u1 Z91 1),Z1341,Z2646,(R u1 Z91 1)⟩,⟨(R u106 Z503 106),Z1557,(R u121 (R u106 Z2980 106) 121),(R u106 Z503 106)⟩,⟨(R (R Z829 u76 76) u112 112),(R u37 Z1875 37),Z3353,(R (R Z829 u76 76) u112 112)⟩,⟨(R u85 Z1103 85),(R u101 Z2317 101),Z3916,(R u85 Z1103 85)⟩⟩,⟨⟨(R u12 Z155 12),Z1431,Z2799,(R u12 Z155 12)⟩,⟨(R u12 Z570 12),Z1588,(R u121 Z3143 121),(R u12 Z570 12)⟩,⟨(R Z930 u81 81),(R u101 Z1939 101),Z3525,(R Z930 u81 81)⟩,⟨(R u85 Z1156 85),Z2382,(R (R Z4046 u56 56) u120 120),(R u85 Z1156 85)⟩⟩,⟨⟨(R Z298 u69 69),Z1504,(R u57 Z2923 57),(R Z298 u69 69)⟩,⟨Z698,Z1641,Z3206,Z698⟩,⟨Z972,(R u101 Z1999 101),Z3661,Z972⟩,⟨(R Z1206 u56 56),(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176),(R (R Z4163 u56 56) u120 120),(R Z1206 u56 56)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z1310 u28 28) u154 154),Z2606,Z35⟩,⟨(R u65 Z447 65),Z1538,(R u121 Z2943 121),(R u65 Z447 65)⟩,⟨(R u12 Z789 12),(R u106 Z1758 106),(R (R (R Z3316 u112 112) u120 120) u124 124),(R u12 Z789 12)⟩,⟨(R u21 Z1046 21),(R u106 Z2168 106),Z3823,(R u21 Z1046 21)⟩⟩,⟨⟨(R u1 Z104 1),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u60 Z2656 60),(R u1 Z104 1)⟩,⟨Z512,Z1566,(R u121 Z3038 121),Z512⟩,⟨Z898,(R u101 Z1891 101),Z3489,Z898⟩,⟨(R u85 Z1107 85),(R u48 Z2333 48),Z3945,(R u85 Z1107 85)⟩⟩,⟨⟨(R u100 Z174 100),(R (R Z1446 u76 76) u124 124),Z2823,(R u100 Z174 100)⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u79 Z1595 79),Z3178,(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140)⟩,⟨Z941,Z1958,Z3557,Z941⟩,⟨(R u85 Z1166 85),(R u48 (R u43 Z2388 43) 48),Z4058,(R u85 Z1166 85)⟩⟩,⟨⟨(R u79 Z335 79),Z1513,(R u57 Z2927 57),(R u79 Z335 79)⟩,⟨Z706,Z1647,Z3210,Z706⟩,⟨Z989,(R u48 Z2020 48),Z3668,Z989⟩,⟨Z1219,Z2541,Z1219,Z1219⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1322,(R (R Z2616 u59 59) u179 179),(R u1 Z43 1)⟩,⟨(R u12 Z462 12),Z1542,(R u60 (R u57 Z2948 57) 60),(R u12 Z462 12)⟩,⟨(R u12 Z794 12),(R (R Z1788 u33 33) u36 36),Z3321,(R u12 Z794 12)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R (R (R u43 Z2191 43) u44 44) u59 59) u171 171),Z3866,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u65 Z126 65),Z1389,(R u100 Z2683 100),(R u65 Z126 65)⟩,⟨(R u43 (R u12 Z521 12) 43),(R Z1579 u15 15),(R u57 Z3111 57),(R u43 (R u12 Z521 12) 43)⟩,⟨(R Z906 u17 17),(R u37 Z1906 37),Z3501,(R Z906 u17 17)⟩,⟨(R u85 Z1112 85),(R Z2354 u42 42),Z4018,(R u85 Z1112 85)⟩⟩,⟨⟨(R u100 Z186 100),(R u85 Z1482 85),Z2849,(R u100 Z186 100)⟩,⟨(R u79 Z647 79),(R u79 Z1599 79),(R (R Z3182 u64 64) u190 190),(R u79 Z647 79)⟩,⟨Z954,(R u37 Z1969 37),Z3611,Z954⟩,⟨(R u85 Z1171 85),(R u79 Z2424 79),Z4072,(R u85 Z1171 85)⟩⟩,⟨⟨(R Z349 u69 69),Z1517,(R u121 Z2931 121),(R Z349 u69 69)⟩,⟨Z722,Z1655,(R (R (R Z3233 u59 59) u64 64) u191 191),Z722⟩,⟨Z1001,(R u100 Z2050 100),Z3691,Z1001⟩,⟨(R u57 Z1239 57),(R Z2567 u178 178),(R u57 Z1239 57),(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1337,Z2642,(R u65 Z67 65)⟩,⟨(R Z484 u42 42),Z1546,(R u57 Z2955 57),(R Z484 u42 42)⟩,⟨(R u79 Z805 79),(R u108 (R u100 Z1846 100) 108),Z3327,(R u79 Z805 79)⟩,⟨(R u21 Z1080 21),Z2276,Z3900,(R u21 Z1080 21)⟩⟩,⟨⟨Z141,Z1393,(R (R Z2776 u53 53) u56 56),Z141⟩,⟨(R u79 Z550 79),Z1584,(R Z3129 u53 53),(R u79 Z550 79)⟩,⟨Z924,(R u37 Z1910 37),Z3519,Z924⟩,⟨(R u21 Z1133 21),(R u106 Z2373 106),Z4034,(R u21 Z1133 21)⟩⟩,⟨⟨Z290,Z1496,(R (R Z2856 u117 117) u120 120),Z290⟩,⟨Z671,(R (R (R Z1631 u28 28) u64 64) u160 160),Z3199,Z671⟩,⟨Z967,(R u101 Z1988 101),Z3641,Z967⟩,⟨Z1193,(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176),Z4146,Z1193⟩⟩,⟨⟨Z402,Z1521,(R u121 Z2935 121),Z402⟩,⟨(R u79 Z762 79),Z1712,Z3259,(R u79 Z762 79)⟩,⟨Z1016,(R u121 (R u106 Z2096 106) 121),Z3749,Z1016⟩,⟨(R Z1256 u17 17),Z2586,(R Z1256 u17 17),(R Z1256 u17 17)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u121 Z1277 121),Z2593,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u65 Z434 65),Z1533,(R u121 Z2940 121),(R u65 Z434 65)⟩,⟨(R u79 Z776 79),(R u106 (R u100 Z1753 100) 106),Z3294,(R u79 Z776 79)⟩,⟨Z1039,(R u108 (R u106 Z2154 106) 108),Z3817,Z1039⟩⟩,⟨⟨(R u1 Z92 1),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2647,(R u1 Z92 1)⟩,⟨(R u106 Z504 106),Z1558,(R u121 Z2981 121),(R u106 Z504 106)⟩,⟨Z883,(R u37 Z1879 37),Z3359,Z883⟩,⟨(R u85 Z1104 85),Z2325,Z3917,(R u85 Z1104 85)⟩⟩,⟨⟨(R u12 Z158 12),(R (R Z1443 u76 76) u124 124),(R (R Z2802 u117 117) u120 120),(R u12 Z158 12)⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u79 Z1589 79),(R u121 Z3144 121),(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140)⟩,⟨(R Z932 u81 81),(R u101 Z1940 101),Z3545,(R Z932 u81 81)⟩,⟨(R u85 Z1157 85),(R u48 (R u43 Z2383 43) 48),Z4049,(R u85 Z1157 85)⟩⟩,⟨⟨(R u79 Z331 79),Z1507,(R u57 Z2924 57),(R u79 Z331 79)⟩,⟨Z701,Z1642,Z3207,Z701⟩,⟨Z979,(R u101 Z2000 101),Z3663,Z979⟩,⟨Z1213,(R u57 Z2490 57),(R (R Z4164 u56 56) u120 120),Z1213⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z1311 u28 28) u154 154),Z2610,(R u1 Z37 1)⟩,⟨Z455,Z1539,(R u121 Z2944 121),Z455⟩,⟨(R u48 (R u12 Z790 12) 48),Z1765,Z3317,(R u48 (R u12 Z790 12) 48)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u43 Z2181 43),Z3824,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u65 Z116 65),Z1375,(R u60 Z2662 60),(R u65 Z116 65)⟩,⟨(R u12 Z515 12),Z1571,(R u121 Z3040 121),(R u12 Z515 12)⟩,⟨Z899,(R u101 Z1895 101),Z3491,Z899⟩,⟨(R u85 Z1108 85),(R u48 Z2343 48),Z3946,(R u85 Z1108 85)⟩⟩,⟨⟨(R u100 Z177 100),(R u21 Z1449 21),Z2824,(R u100 Z177 100)⟩,⟨Z618,(R u79 Z1596 79),(R (R Z3179 u64 64) u190 190),Z618⟩,⟨Z944,(R u37 Z1959 37),Z3598,Z944⟩,⟨(R u85 Z1167 85),(R u48 Z2390 48),(R (R Z4061 u56 56) u120 120),(R u85 Z1167 85)⟩⟩,⟨⟨Z336,Z1514,(R u57 Z2928 57),Z336⟩,⟨Z718,Z1650,Z3211,Z718⟩,⟨Z990,(R u48 Z2026 48),Z3670,Z990⟩,⟨Z1222,(R Z2562 u178 178),Z1222,Z1222⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1328,(R (R Z2618 u59 59) u179 179),(R u1 Z44 1)⟩,⟨(R u12 Z470 12),Z1543,(R u60 (R u57 Z2950 57) 60),(R u12 Z470 12)⟩,⟨(R u48 (R u12 Z795 12) 48),(R u100 Z1797 100),Z3322,(R u48 (R u12 Z795 12) 48)⟩,⟨Z1076,(R (R (R (R u43 Z2193 43) u44 44) u59 59) u171 171),Z3868,Z1076⟩⟩,⟨⟨(R u65 Z128 65),Z1390,(R u100 Z2689 100),(R u65 Z128 65)⟩,⟨(R u43 (R u12 Z522 12) 43),Z1580,(R u57 Z3112 57),(R u43 (R u12 Z522 12) 43)⟩,⟨Z920,(R u37 Z1907 37),Z3505,Z920⟩,⟨Z1129,(R u106 Z2361 106),Z4019,Z1129⟩⟩,⟨⟨Z284,(R u85 Z1488 85),Z2850,Z284⟩,⟨(R u79 Z648 79),Z1606,(R (R Z3184 u64 64) u190 190),(R u79 Z648 79)⟩,⟨Z956,(R u37 Z1970 37),Z3612,Z956⟩,⟨Z1180,(R u79 Z2428 79),(R (R Z4075 u56 56) u120 120),Z1180⟩⟩,⟨⟨Z372,Z1518,(R u121 Z2932 121),Z372⟩,⟨Z723,Z1656,(R (R (R Z3234 u59 59) u64 64) u191 191),Z723⟩,⟨(R (R Z1011 u28 28) u148 148),Z2064,Z3694,(R (R Z1011 u28 28) u148 148)⟩,⟨(R u57 Z1242 57),Z2571,(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1338,Z2643,(R u65 Z69 65)⟩,⟨(R u106 Z492 106),Z1550,(R u121 Z2977 121),(R u106 Z492 106)⟩,⟨(R u79 Z806 79),(R u108 (R u100 Z1858 100) 108),Z3328,(R u79 Z806 79)⟩,⟨(R u21 Z1081 21),(R u37 Z2278 37),Z3902,(R u21 Z1081 21)⟩⟩,⟨⟨(R u12 Z146 12),Z1421,(R (R Z2777 u53 53) u56 56),(R u12 Z146 12)⟩,⟨(R u79 Z555 79),(R u79 Z1585 79),(R u121 Z3132 121),(R u79 Z555 79)⟩,⟨Z925,(R u37 Z1911 37),Z3521,Z925⟩,⟨(R u21 Z1140 21),(R u106 Z2374 106),Z4035,(R u21 Z1140 21)⟩⟩,⟨⟨Z291,Z1500,(R u57 Z2915 57),Z291⟩,⟨Z690,(R (R (R Z1632 u28 28) u64 64) u160 160),Z3200,Z690⟩,⟨Z969,(R u101 Z1995 101),Z3645,Z969⟩,⟨Z1196,(R (R u48 (R Z2457 u44 44) 48) u176 176),Z4147,Z1196⟩⟩,⟨⟨Z403,Z1527,(R u121 Z2936 121),Z403⟩,⟨(R u79 Z771 79),(R (R (R Z1734 u33 33) u36 36) u42 42),Z3260,(R u79 Z771 79)⟩,⟨Z1017,(R u121 (R u106 Z2100 106) 121),Z3756,Z1017⟩,⟨(R u121 Z1265 121),Z2588,(R u121 Z1265 121),(R u121 Z1265 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1288,Z2594,(R u65 Z19 65)⟩,⟨(R u65 Z437 65),Z1536,(R u121 Z2941 121),(R u65 Z437 65)⟩,⟨Z777,(R u100 Z1754 100),(R (R (R Z3311 u112 112) u120 120) u124 124),Z777⟩,⟨Z1040,(R u108 (R u106 Z2156 106) 108),Z3820,Z1040⟩⟩,⟨⟨(R u1 Z102 1),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u60 Z2649 60),(R u1 Z102 1)⟩,⟨(R u106 Z505 106),Z1560,(R u121 (R u106 Z2982 106) 121),(R u106 Z505 106)⟩,⟨Z894,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3417,Z894⟩,⟨(R u85 Z1105 85),Z2329,Z3943,(R u85 Z1105 85)⟩⟩,⟨⟨(R Z164 u36 36),(R (R Z1444 u76 76) u124 124),(R (R Z2803 u117 117) u120 120),(R Z164 u36 36)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u79 Z1591 79),(R Z3155 u117 117),(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,⟨(R Z934 u81 81),(R u101 Z1941 101),Z3546,(R Z934 u81 81)⟩,⟨(R u85 Z1158 85),(R u48 Z2385 48),Z4050,(R u85 Z1158 85)⟩⟩,⟨⟨Z333,Z1511,(R u57 Z2925 57),Z333⟩,⟨Z702,Z1643,Z3208,Z702⟩,⟨Z980,Z2009,Z3665,Z980⟩,⟨Z1214,(R u121 Z2516 121),Z4167,Z1214⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1312 u28 28) u154 154),Z2613,(R u1 Z38 1)⟩,⟨Z459,Z1540,(R u121 Z2945 121),Z459⟩,⟨(R u48 Z792 48),(R u43 Z1782 43),Z3318,(R u48 Z792 48)⟩,⟨(R u85 Z1062 85),(R u43 Z2183 43),Z3825,(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1384,(R u100 Z2676 100),(R u65 Z117 65)⟩,⟨(R u43 (R u12 Z516 12) 43),(R Z1574 u15 15),Z3105,(R u43 (R u12 Z516 12) 43)⟩,⟨Z901,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3495,Z901⟩,⟨(R u85 Z1109 85),(R u48 Z2344 48),(R (R Z3957 u56 56) u120 120),(R u85 Z1109 85)⟩⟩,⟨⟨(R u100 Z180 100),(R u21 Z1458 21),(R (R Z2829 u53 53) u56 56),(R u100 Z180 100)⟩,⟨(R (R Z644 u5 5) u15 15),Z1597,(R (R Z3180 u64 64) u190 190),(R (R Z644 u5 5) u15 15)⟩,⟨Z945,(R u37 Z1960 37),Z3608,Z945⟩,⟨(R u85 Z1168 85),(R u43 Z2394 43),Z4064,(R u85 Z1168 85)⟩⟩,⟨⟨(R u79 Z344 79),Z1515,(R (R (R u57 Z2929 57) u59 59) u185 185),(R u79 Z344 79)⟩,⟨Z720,Z1653,Z3231,Z720⟩,⟨Z992,(R (R Z2034 u36 36) u56 56),Z3689,Z992⟩,⟨Z1225,(R Z2563 u178 178),Z1225,Z1225⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1335,(R (R Z2619 u59 59) u179 179),(R u1 Z45 1)⟩,⟨(R u12 Z471 12),Z1544,(R u57 Z2951 57),(R u12 Z471 12)⟩,⟨(R u48 (R u12 Z796 12) 48),(R u100 Z1798 100),Z3323,(R u48 (R u12 Z796 12) 48)⟩,⟨(R u21 Z1077 21),(R (R (R (R u43 Z2194 43) u44 44) u59 59) u171 171),Z3871,(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z129 65),Z1391,Z2753,(R u65 Z129 65)⟩,⟨(R u43 Z528 43),(R u79 Z1582 79),(R u57 Z3117 57),(R u43 Z528 43)⟩,⟨Z922,(R u37 Z1908 37),Z3506,Z922⟩,⟨(R u21 Z1130 21),(R u106 Z2362 106),(R (R Z4030 u56 56) u120 120),(R u21 Z1130 21)⟩⟩,⟨⟨Z287,(R u85 Z1490 85),Z2852,Z287⟩,⟨(R u79 Z660 79),(R (R (R Z1628 u28 28) u64 64) u160 160),Z3187,(R u79 Z660 79)⟩,⟨(R Z957 u17 17),(R u37 Z1972 37),Z3613,(R Z957 u17 17)⟩,⟨Z1182,(R (R Z2429 u107 107) u112 112),Z4078,Z1182⟩⟩,⟨⟨Z400,Z1519,(R u121 Z2933 121),Z400⟩,⟨(R u79 Z751 79),Z1657,(R (R (R Z3236 u59 59) u64 64) u191 191),(R u79 Z751 79)⟩,⟨(R (R Z1013 u28 28) u148 148),(R u57 (R u43 Z2076 43) 57),Z3742,(R (R Z1013 u28 28) u148 148)⟩,⟨(R u57 Z1245 57),Z2574,(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨Z88,Z1339,Z2644,Z88⟩,⟨(R u106 Z495 106),Z1553,(R u121 (R u106 Z2978 106) 121),(R u106 Z495 106)⟩,⟨(R u79 Z811 79),(R u108 (R u100 Z1859 100) 108),Z3351,(R u79 Z811 79)⟩,⟨(R u21 Z1083 21),(R u37 Z2284 37),Z3903,(R u21 Z1083 21)⟩⟩,⟨⟨(R u12 Z149 12),Z1422,Z2796,(R u12 Z149 12)⟩,⟨(R (R Z562 u76 76) u107 107),Z1586,(R u121 Z3137 121),(R (R Z562 u76 76) u107 107)⟩,⟨Z927,(R u37 Z1913 37),Z3522,Z927⟩,⟨(R u21 Z1142 21),Z2375,Z4042,(R u21 Z1142 21)⟩⟩,⟨⟨Z293,Z1501,(R u57 Z2917 57),Z293⟩,⟨(R Z692 u142 142),Z1634,Z3204,(R Z692 u142 142)⟩,⟨Z970,(R u101 Z1996 101),Z3649,Z970⟩,⟨Z1199,(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176),(R (R Z4150 u56 56) u120 120),Z1199⟩⟩,⟨⟨Z404,Z1529,(R u121 Z2937 121),Z404⟩,⟨(R u79 Z773 79),(R u106 (R u100 Z1749 100) 106),Z3261,(R u79 Z773 79)⟩,⟨Z1036,(R u108 (R u106 Z2144 106) 108),Z3810,Z1036⟩,⟨(R u121 Z1268 121),Z2589,(R u121 Z1268 121),(R u121 Z1268 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R Z1309 u28 28) u154 154),Z2604,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u65 Z441 65),Z1537,(R u121 Z2942 121),(R u65 Z441 65)⟩,⟨(R u12 Z788 12),(R u106 Z1755 106),(R (R (R Z3315 u112 112) u120 120) u124 124),(R u12 Z788 12)⟩,⟨Z1041,(R u108 (R u106 Z2158 106) 108),Z3821,Z1041⟩⟩,⟨⟨(R u1 Z103 1),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2651,(R u1 Z103 1)⟩,⟨(R Z506 u76 76),Z1562,(R u121 Z3036 121),(R Z506 u76 76)⟩,⟨Z897,(R u101 Z1889 101),Z3447,Z897⟩,⟨(R u85 Z1106 85),(R u48 Z2332 48),Z3944,(R u85 Z1106 85)⟩⟩,⟨⟨Z173,(R (R Z1445 u76 76) u124 124),Z2806,Z173⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z1592,Z3158,(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140)⟩,⟨Z936,Z1957,Z3547,Z936⟩,⟨(R u85 Z1159 85),(R u48 (R u43 Z2387 43) 48),Z4057,(R u85 Z1159 85)⟩⟩,⟨⟨(R u79 Z334 79),Z1512,(R u57 Z2926 57),(R u79 Z334 79)⟩,⟨Z705,Z1645,Z3209,Z705⟩,⟨Z982,Z2011,Z3666,Z982⟩,⟨Z1216,(R (R (R Z2537 u81 81) u97 97) u117 117),Z1216,Z1216⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1314 u28 28) u154 154),(R (R Z2615 u59 59) u179 179),(R u1 Z39 1)⟩,⟨(R u12 Z460 12),Z1541,(R u60 (R u57 Z2947 57) 60),(R u12 Z460 12)⟩,⟨(R u48 Z793 48),(R u43 Z1785 43),Z3319,(R u48 Z793 48)⟩,⟨(R u85 Z1066 85),(R u43 Z2188 43),Z3854,(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z118 65),Z1388,Z2677,(R u65 Z118 65)⟩,⟨(R u12 Z520 12),(R Z1577 u15 15),(R u57 Z3106 57),(R u12 Z520 12)⟩,⟨Z903,Z1905,Z3500,Z903⟩,⟨(R u85 Z1111 85),(R u48 Z2345 48),Z3960,(R u85 Z1111 85)⟩⟩,⟨⟨(R u100 Z183 100),(R u85 Z1475 85),(R (R Z2830 u53 53) u56 56),(R u100 Z183 100)⟩,⟨(R u79 Z645 79),(R u79 Z1598 79),(R (R Z3181 u64 64) u190 190),(R u79 Z645 79)⟩,⟨Z946,(R u37 Z1961 37),Z3610,Z946⟩,⟨(R u85 Z1170 85),(R u43 Z2399 43),Z4071,(R u85 Z1170 85)⟩⟩,⟨⟨(R u79 Z346 79),Z1516,(R u121 Z2930 121),(R u79 Z346 79)⟩,⟨Z721,Z1654,(R (R (R Z3232 u59 59) u64 64) u191 191),Z721⟩,⟨Z995,(R u100 Z2044 100),Z3690,Z995⟩,⟨Z1235,(R Z2565 u178 178),Z1235,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1336,Z2641,(R u65 Z62 65)⟩,⟨(R u12 Z473 12),Z1545,(R u57 Z2953 57),(R u12 Z473 12)⟩,⟨(R u48 Z797 48),(R u100 Z1801 100),Z3325,(R u48 Z797 48)⟩,⟨(R u21 Z1078 21),(R (R (R (R u43 Z2195 43) u44 44) u59 59) u171 171),Z3896,(R u21 Z1078 21)⟩⟩,⟨⟨Z139,Z1392,Z2771,Z139⟩,⟨(R u43 Z532 43),Z1583,(R u57 Z3118 57),(R u43 Z532 43)⟩,⟨Z923,(R u37 Z1909 37),Z3517,Z923⟩,⟨(R u21 Z1131 21),(R u106 Z2372 106),Z4033,(R u21 Z1131 21)⟩⟩,⟨⟨Z288,(R u85 Z1493 85),(R (R Z2855 u117 117) u120 120),Z288⟩,⟨(R Z669 u69 69),(R (R (R Z1629 u28 28) u64 64) u160 160),Z3198,(R Z669 u69 69)⟩,⟨(R Z959 u17 17),(R u101 Z1986 101),Z3635,(R Z959 u17 17)⟩,⟨Z1187,(R u48 Z2439 48),(R (R Z4144 u56 56) u120 120),Z1187⟩⟩,⟨⟨Z401,Z1520,(R u121 Z2934 121),Z401⟩,⟨(R u79 Z757 79),Z1658,Z3252,(R u79 Z757 79)⟩,⟨(R (R Z1015 u28 28) u148 148),(R u57 (R u43 Z2080 43) 57),Z3746,(R (R Z1015 u28 28) u148 148)⟩,⟨(R u57 Z1251 57),Z2580,(R u57 Z1251 57),(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z1340,Z2645,(R u1 Z90 1)⟩,⟨Z502,Z1554,(R u121 Z2979 121),Z502⟩,⟨Z817,(R u100 Z1867 100),Z3352,Z817⟩,⟨(R u21 Z1085 21),(R Z2299 u173 173),(R (R Z3914 u56 56) u120 120),(R u21 Z1085 21)⟩⟩,⟨⟨(R u12 Z152 12),Z1425,Z2797,(R u12 Z152 12)⟩,⟨(R u12 Z566 12),(R u79 Z1587 79),(R u121 Z3138 121),(R u12 Z566 12)⟩,⟨Z929,(R u101 Z1937 101),Z3524,Z929⟩,⟨(R u21 Z1144 21),(R Z2379 u112 112),Z4043,(R u21 Z1144 21)⟩⟩,⟨⟨(R Z296 u69 69),Z1503,(R u57 Z2918 57),(R Z296 u69 69)⟩,⟨(R Z693 u142 142),Z1640,Z3205,(R Z693 u142 142)⟩,⟨Z971,(R u101 Z1998 101),Z3651,Z971⟩,⟨(R Z1205 u56 56),(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176),Z4153,(R Z1205 u56 56)⟩⟩,⟨⟨Z405,Z1530,(R u121 Z2938 121),Z405⟩,⟨(R u79 Z774 79),(R u100 Z1750 100),Z3262,(R u79 Z774 79)⟩,⟨Z1037,(R u106 Z2150 106),Z3813,Z1037⟩,⟨(R u121 Z1271 121),Z2590,(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
