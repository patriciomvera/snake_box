import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2755941 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227927) (lf 57349) (lf 57349)) (node (lf 8191210140627843104910) (lf 126455917625396) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 103916399665309) (lf 123709890977949)) (node (node (lf 110511187370119) (lf 3408193) (lf 110511187370119) (lf 110511187370119)) (node (lf 99517145063557) (lf 138552693194836) (lf 99517145063557) (lf 99517145063557)) (lf 1614019) (lf 1013431976714698912)) (node (node (lf 46732801122323) (lf 3244397) (lf 46732801122323) (lf 46732801122323)) (lf 3288703013) (lf 745549) (lf 2056427)) (node (node (lf 101715631349909) (lf 98966515908636) (lf 101715631349909) (lf 101715631349909)) (lf 169328347742228) (lf 123709085556937) (lf 16712007864))) (node (node (node (lf 872488965) (lf 3522845) (lf 872488965) (lf 872488965)) (node (lf 35736342732817) (lf 17046683702) (lf 35736342732817) (lf 35736342732817)) (lf 1564735) (lf 9298167940976811344028)) (node (node (lf 9887797121270329483268) (lf 3375433) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 88859811120685952352403462) (lf 15301697636) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 125907840344261) (lf 128108474179749)) (node (node (lf 117110136283283) (lf 3219847) (lf 117110136283283) (lf 117110136283283)) (lf 1433647) (lf 1679437) (lf 9298226494919463764140)) (node (node (lf 87421711769747) (lf 10940039198) (lf 87421711769747) (lf 87421711769747)) (lf 106115288703145) (lf 51132995510293) (lf 139105067180253))) (node (node (node (lf 4764803079) (lf 3195179) (lf 4764803079) (lf 4764803079)) (node (lf 123708011454623) (lf 14228676692) (lf 123708011454623) (lf 123708011454623)) (lf 96114251527134608588390430) (lf 140202833862875)) (node (node (lf 96217938927759) (lf 3293521) (lf 96217938927759) (lf 96217938927759)) (node (lf 10920940892388331929608) (lf 139654620758136) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 98530627489893313900199942) (lf 66527500755045)) (node (node (lf 30238247673875) (lf 9664225296) (lf 30238247673875) (lf 30238247673875)) (lf 8781505959783715618958) (lf 14832738445) (lf 16040960177)) (node (node (lf 85837127663781805736280076) (lf 442403) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 4228358203) (lf 118211594469526) (lf 3162371))) (node (node (node (lf 1122313) (lf 3522869) (lf 1122313) (lf 1122313)) (node (lf 319523) (lf 117661166649416) (lf 319523) (lf 319523)) (lf 1441187619047702576) (lf 9371954918371161129118)) (node (node (lf 1204243) (lf 3318163) (lf 1204243) (lf 1204243)) (lf 385069) (lf 12101424440460528091144) (lf 128108608430249)) (node (node (lf 711652314142883974) (lf 10200989720) (lf 711652314142883974) (lf 711652314142883974)) (lf 11879686313) (lf 16040714383) (lf 137454121795762)) (node (node (lf 1302559) (lf 16643981347) (lf 1302559) (lf 1302559)) (lf 68723570860085) (lf 68725987057755) (lf 3178765)))) (node (node (node (node (lf 9518817198302440767492) (lf 3408153) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 18144022470681) (lf 548918) (lf 18144022470681) (lf 18144022470681)) (lf 106115557138589) (lf 123709890928845)) (node (node (lf 110510650499205) (lf 3522881) (lf 110510650499205) (lf 110510650499205)) (node (lf 125906229502117) (lf 126458199326806) (lf 125906229502117) (lf 125906229502117)) (lf 1613893) (lf 123709823778976)) (node (node (lf 29138736029701) (lf 3211631) (lf 29138736029701) (lf 29138736029701)) (lf 7315234853) (lf 745539) (lf 13429720636300764741676)) (node (node (lf 828750302635278484) (lf 13087506460) (lf 828750302635278484) (lf 828750302635278484)) (lf 103915996995749) (lf 123709085556881) (lf 16980598971))) (node (node (node (lf 78582687194285503361908741) (lf 3309861) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 53328528744465) (lf 116561118134336) (lf 53328528744465) (lf 53328528744465)) (lf 35738356211759) (lf 1826911)) (node (node (lf 112709673787525) (lf 3490121) (lf 112709673787525) (lf 112709673787525)) (node (lf 783718705347707014) (lf 139653278580836) (lf 783718705347707014) (lf 783718705347707014)) (lf 125908377247941) (lf 1062975421309026468)) (node (node (lf 99516071190661) (lf 3473789) (lf 99516071190661) (lf 99516071190661)) (lf 7449485359) (lf 5436448781) (lf 13503584176538449985582)) (node (node (lf 120407060603027) (lf 109961766567966) (lf 120407060603027) (lf 120407060603027)) (lf 136901614280873) (lf 1531274456545656852) (lf 139104999932092))) (node (node (node (lf 4764917767) (lf 3326251) (lf 4764917767) (lf 4764917767)) (node (lf 106113677893777) (lf 15301640259) (lf 106113677893777) (lf 106113677893777)) (lf 106115691307167) (lf 123710025162911)) (node (node (lf 927828394321764486) (lf 3473749) (lf 927828394321764486) (lf 927828394321764486)) (lf 92919941079177) (lf 113812943986823) (lf 66527500754985)) (node (node (lf 30238247673863) (lf 123154966773776) (lf 30238247673863) (lf 30238247673863)) (lf 35737416622097) (lf 5436465223) (lf 130857723298000)) (node (node (lf 121506572230797) (lf 1597603) (lf 121506572230797) (lf 121506572230797)) (lf 12819341499) (lf 6376104027) (lf 3252619))) (node (node (node (lf 40134925950983) (lf 3522871) (lf 40134925950983) (lf 40134925950983)) (node (lf 1859747) (lf 13422649416) (lf 1859747) (lf 1859747)) (lf 106115691421857) (lf 53332555735073)) (node (node (lf 10134659219) (lf 3440993) (lf 10134659219) (lf 10134659219)) (lf 483375) (lf 114912455614661) (lf 136904835899593)) (node (node (lf 18143619751945) (lf 116558433779736) (lf 18143619751945) (lf 18143619751945)) (lf 12953460905) (lf 44535523123217) (lf 991287)) (node (node (lf 86441664234464075638292494) (lf 17046683683) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 68723839311925) (lf 68725987057749) (lf 3162383)))) (node (node (node (node (lf 1597573) (lf 3522841) (lf 1597573) (lf 1597573)) (node (lf 35736342749209) (lf 14362001462) (lf 35736342749209) (lf 35736342749209)) (lf 139101174472861) (lf 123709890863261)) (node (node (lf 92919001391241) (lf 3227973) (lf 92919001391241) (lf 92919001391241)) (node (lf 8412526037914533249156) (lf 138552827412566) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 46734143692805) (lf 59930430971973)) (node (node (lf 46732801187861) (lf 3375481) (lf 46732801187861) (lf 46732801187861)) (lf 15906250925) (lf 1794253) (lf 15906676909)) (node (node (lf 17044376608787) (lf 123155772080156) (lf 17044376608787) (lf 17044376608787)) (lf 846777897163571364) (lf 15101206673) (lf 9372081034554964132026))) (node (node (node (lf 13221568645) (lf 3260711) (lf 13221568645) (lf 13221568645)) (node (lf 88521357631633) (lf 126456722931776) (lf 88521357631633) (lf 88521357631633)) (lf 69823350956079) (lf 53332690001999)) (node (node (lf 95118293049477) (lf 3244363) (lf 95118293049477) (lf 95118293049477)) (node (lf 26940786663461) (lf 138553901154406) (lf 26940786663461) (lf 26940786663461)) (lf 7822338331541218279556) (lf 131407277777095)) (node (node (lf 117108525670533) (lf 3383707) (lf 117108525670533) (lf 117108525670533)) (lf 12819243183) (lf 14027432133) (lf 17114718415)) (node (node (lf 981886983952629915) (lf 125354929586206) (lf 981886983952629915) (lf 981886983952629915)) (lf 136902151184537) (lf 117112082825364) (lf 1720444884026638398))) (node (node (node (lf 11208302727) (lf 3244337) (lf 11208302727) (lf 11208302727)) (node (lf 123705863905425) (lf 1925187) (lf 123705863905425) (lf 123705863905425)) (lf 140200551768223) (lf 140202699612375)) (node (node (lf 44533509398537) (lf 3391835) (lf 44533509398537) (lf 44533509398537)) (lf 128104447385737) (lf 127008023109831) (lf 57731139051561)) (node (node (lf 84023517546408279781031942) (lf 136349106503696) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 11215841098488869093392) (lf 6375989319) (lf 130857454665904)) (node (node (lf 103914654638221) (lf 14228414548) (lf 103914654638221) (lf 103914654638221)) (lf 12819325083) (lf 16846135515) (lf 3318163))) (node (node (node (lf 22541666230281) (lf 3195197) (lf 22541666230281) (lf 22541666230281)) (node (lf 29139809902597) (lf 139651399532616) (lf 29139809902597) (lf 29139809902597)) (lf 106115288670369) (lf 12986944728738600452128)) (node (node (lf 10403111059) (lf 3391845) (lf 10403111059) (lf 10403111059)) (lf 1433773) (lf 1044949476249747652) (lf 16712016041)) (node (node (lf 1261021641035644936) (lf 126454038577176) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 12550840499) (lf 53331750363153) (lf 843863)) (node (node (lf 88521357615255) (lf 105564391079976) (lf 88521357615255) (lf 88521357615255)) (lf 68723570810925) (lf 68725987057693) (lf 3522833)))) (node (node (node (node (lf 1335443) (lf 3326235) (lf 1335443) (lf 1335443)) (node (lf 53330676293663) (lf 876598) (lf 53330676293663) (lf 53330676293663)) (lf 139100905906333) (lf 139103053717661)) (node (node (lf 6198790635083801870468) (lf 3211591) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 56628003282983) (lf 136354475212896) (lf 56628003282983) (lf 56628003282983)) (lf 97926090784102505085681668) (lf 1603340847951945764)) (node (node (lf 99516071190675) (lf 3473785) (lf 99516071190675) (lf 99516071190675)) (lf 12684992653) (lf 1925327) (lf 139104127590605)) (node (node (lf 10404224882845128286226) (lf 15771861020) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 846777897163456660) (lf 14698602707) (lf 208915598770236))) (node (node (node (lf 13221666949) (lf 3457321) (lf 13221666949) (lf 13221666949)) (node (lf 106113677910169) (lf 138551351017536) (lf 106113677910169) (lf 106113677910169)) (lf 69823216672815) (lf 53332689936415)) (node (node (lf 9961593097067841052678) (lf 3178833) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 26940786647049) (lf 16912449643) (lf 26940786647049) (lf 26940786647049)) (lf 1630279) (lf 1044962122311188646)) (node (node (lf 7822122132367603810436) (lf 86871082516496) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11745419407) (lf 14832738501) (lf 140203773452463)) (node (node (lf 51131384569883) (lf 136350046027806) (lf 51131384569883) (lf 51131384569883)) (lf 1116998273120764056) (lf 122609976631447) (lf 140204511707326))) (node (node (node (lf 11208417415) (lf 3391797) (lf 11208417415) (lf 11208417415)) (node (lf 8264866511433774596240) (lf 16913031292) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 35738356260913) (lf 122609976598687)) (node (node (lf 7674638247921714299016) (lf 3293533) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 8560081976655523119240) (lf 8486466157489704943750) (lf 128108608659625)) (node (node (lf 118208171548823) (lf 86871619387416) (lf 118208171548823) (lf 118208171548823)) (lf 106114751783057) (lf 14966972615) (lf 2056371)) (node (node (lf 8117288054694580748428) (lf 15302156388) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1548349) (lf 16846119067) (lf 3449251))) (node (node (node (lf 84122371432583) (lf 3244351) (lf 84122371432583) (lf 84122371432583)) (node (lf 88253503491431971867082756) (lf 126458065109076) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 869299194036617376) (lf 123710025212065)) (node (node (lf 15944596496403) (lf 3539301) (lf 15944596496403) (lf 15944596496403)) (lf 1925295) (lf 1044949476249747592) (lf 909419)) (node (node (lf 84122774184073) (lf 139648178307096) (lf 84122774184073) (lf 84122774184073)) (lf 33538661720085) (lf 14027448521) (lf 25233924200)) (node (node (lf 105014032031887) (lf 139649252048936) (lf 105014032031887) (lf 105014032031887)) (lf 95509714816837451367415836) (lf 105181121517887267174711324) (lf 3293461))))) (node (node (node (node (node (lf 155653) (lf 3277079) (lf 155653) (lf 155653)) (node (lf 8191210140627843072142) (lf 136351522422836) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 139100906021045) (lf 139103053766869)) (node (node (lf 110512261111943) (lf 3440961) (lf 110512261111943) (lf 110512261111943)) (node (lf 125906229469349) (lf 139652204838996) (lf 125906229469349) (lf 125906229469349)) (lf 1630403) (lf 123709958095008)) (node (node (lf 15944596496389) (lf 3309933) (lf 15944596496389) (lf 15944596496389)) (lf 4094042157) (lf 876621) (lf 1941613)) (node (node (lf 101715094446217) (lf 10469425180) (lf 101715094446217) (lf 101715094446217)) (lf 1387141674136010772) (lf 14027432137) (lf 16712007864))) (node (node (node (lf 1409359877) (lf 3359007) (lf 1409359877) (lf 1409359877)) (node (lf 53328528777233) (lf 12885450816) (lf 53328528777233) (lf 53328528777233)) (lf 35738356244535) (lf 9298167940976811278492)) (node (node (lf 9887797121271134814221) (lf 3408201) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 96218610196615) (lf 15772450916) (lf 96218610196615) (lf 96218610196615)) (lf 125908377215173) (lf 1062977070778040516)) (node (node (lf 86321931657349) (lf 3391869) (lf 86321931657349) (lf 86321931657349)) (lf 3288719399) (lf 5436448837) (lf 1957999)) (node (node (lf 102815008792731) (lf 10603642910) (lf 102815008792731) (lf 102815008792731)) (lf 106115288703129) (lf 186923151433796) (lf 139104127525053))) (node (node (node (lf 1543626759) (lf 3244331) (lf 1543626759) (lf 1543626759)) (node (lf 88521223381137) (lf 14362001475) (lf 88521223381137) (lf 88521223381137)) (lf 96114251522628260181950494) (lf 123710025195679)) (node (node (lf 113810124972175) (lf 3342673) (lf 113810124972175) (lf 113810124972175)) (node (lf 10920940892388331913224) (lf 139654889193596) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 98531217821735768159698950) (lf 57731273498697)) (node (node (lf 17044108140551) (lf 109960827043856) (lf 17044108140551) (lf 17044108140551)) (lf 1450033) (lf 15906480269) (lf 16040927441)) (node (node (lf 85837127663781805736230924) (lf 1335350) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 4094124059) (lf 122060220711062) (lf 3187075))) (node (node (node (lf 13745036271623) (lf 3359031) (lf 13745036271623) (lf 13745036271623)) (node (lf 1351843) (lf 123158724870216) (lf 1351843) (lf 1351843)) (lf 1441187619047702560) (lf 1843297)) (node (node (lf 1543675923) (lf 3342687) (lf 1543675923) (lf 1543675923)) (lf 483373) (lf 12101532526851584983048) (lf 16712016101)) (node (node (lf 963853893275631750) (lf 105563317338136) (lf 963853893275631750) (lf 963853893275631750)) (lf 106114751766673) (lf 8781650092566125265038) (lf 1040505)) (node (node (lf 52231030431771) (lf 16644333688) (lf 52231030431771) (lf 52231030431771)) (lf 68723570860061) (lf 53332555816989) (lf 3195149)))) (node (node (node (node (lf 1106053) (lf 3424537) (lf 1106053) (lf 1106053)) (node (lf 35736342749213) (lf 1597494) (lf 35736342749213) (lf 35736342749213)) (lf 139101174472885) (lf 139103322218709)) (node (node (lf 92919001325701) (lf 3547567) (lf 92919001325701) (lf 92919001325701)) (node (lf 125906229436549) (lf 14362173526) (lf 125906229436549) (lf 125906229436549)) (lf 46734412161093) (lf 15504023779)) (node (node (lf 46730922074117) (lf 3285391) (lf 46730922074117) (lf 46730922074117)) (lf 7315365933) (lf 12175328519692063703106) (lf 13429788191944845393964)) (node (node (lf 828746454143238280) (lf 109961632350236) (lf 828746454143238280) (lf 828746454143238280)) (lf 99517816152213) (lf 14027432081) (lf 17114816731))) (node (node (node (lf 9463472261) (lf 3326245) (lf 9463472261) (lf 9463472261)) (node (lf 53330676293657) (lf 117660629778496) (lf 53330676293657) (lf 53330676293657)) (lf 35738356211743) (lf 53332690034775)) (node (node (lf 95118293082253) (lf 3539273) (lf 95118293082253) (lf 95118293082253)) (node (lf 1035920284480454790) (lf 15435915366) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 117111747289221) (lf 1062977070777794724)) (node (node (lf 117108257235077) (lf 3506557) (lf 117108257235077) (lf 117108257235077)) (lf 4228243495) (lf 6241755205) (lf 17114718439)) (node (node (lf 120409073901723) (lf 116558836432926) (lf 120409073901723) (lf 120409073901723)) (lf 136901614280857) (lf 121510330671253) (lf 1139548160517701820))) (node (node (node (lf 4765048839) (lf 3440943) (lf 4765048839) (lf 4765048839)) (node (lf 123705863938193) (lf 15302418532) (lf 123705863938193) (lf 123705863938193)) (lf 140200686117039) (lf 140202833862863)) (node (node (lf 927837191354310790) (lf 3490133) (lf 927837191354310790) (lf 927837191354310790)) (lf 128104447402149) (lf 127008023060679) (lf 57731273269289)) (node (node (lf 47830433718279) (lf 125353990062096) (lf 47830433718279) (lf 47830433718279)) (lf 35737416605737) (lf 6376005711) (lf 130857723297968)) (node (node (lf 121508719730843) (lf 13422362659) (lf 121508719730843) (lf 121508719730843)) (lf 12685107355) (lf 6376087579) (lf 3260675))) (node (node (node (lf 13745036271621) (lf 3359035) (lf 13745036271621) (lf 13745036271621)) (node (lf 1351717) (lf 15772221512) (lf 1351717) (lf 1351717)) (lf 106115691389089) (lf 1585320401457348688)) (node (node (lf 10403094675) (lf 3490145) (lf 10403094675) (lf 10403094675)) (lf 876591) (lf 128106595147973) (lf 136904835899561)) (node (node (lf 10330320810210796666888) (lf 117657945423896) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 11879653521) (lf 53331750412305) (lf 1040487)) (node (node (lf 86441664369572614550798358) (lf 17046986878) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 35738221912093) (lf 53332555767837) (lf 3211535)))) (node (node (node (node (lf 1204359) (lf 3244315) (lf 1204359) (lf 1204359)) (node (lf 53328528793625) (lf 15033172022) (lf 53328528793625) (lf 53328528793625)) (lf 103915996946589) (lf 139103322218653)) (node (node (lf 110511187435657) (lf 3293509) (lf 110511187435657) (lf 110511187435657)) (node (lf 8412526040113556504708) (lf 139652339056726) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 55530236715013) (lf 59930430971941)) (node (node (lf 46732801122309) (lf 3408249) (lf 46732801122309) (lf 46732801122309)) (lf 12684992677) (lf 1925325) (lf 16980484301)) (node (node (lf 32437673631771) (lf 125354795368476) (lf 32437673631771) (lf 32437673631771)) (lf 846777897163571348) (lf 14430150867) (lf 2072701))) (node (node (node (lf 11074117765) (lf 3326247) (lf 11074117765) (lf 11074117765)) (node (lf 106113677910173) (lf 12885778496) (lf 106113677910173) (lf 106113677910173)) (lf 69823350956063) (lf 69825498701911)) (node (node (lf 112710479093893) (lf 3260747) (lf 112710479093893) (lf 112710479093893)) (node (lf 22542605918217) (lf 139653412798566) (lf 22542605918217) (lf 22542605918217)) (lf 8412634141899923931268) (lf 128108608413863)) (node (node (lf 117110136348821) (lf 3539327) (lf 117110136348821) (lf 117110136348821)) (lf 11879702671) (lf 14832771277) (lf 17114718383)) (node (node (lf 981886983952621714) (lf 126454441230366) (lf 981886983952621714) (lf 981886983952621714)) (lf 136901614182553) (lf 990909030104334484) (lf 140204578824415))) (node (node (node (lf 13355786375) (lf 3309873) (lf 13355786375) (lf 13355786375)) (node (lf 123708011454617) (lf 16643981379) (lf 123708011454617) (lf 123708011454617)) (lf 864796144299262110) (lf 122610245099679)) (node (node (lf 82208726765350394861289480) (lf 3178845) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 128105521160329) (lf 118211393151111) (lf 66527500509225)) (node (node (lf 87421443301523) (lf 138548129792016) (lf 87421443301523) (lf 87421443301523)) (lf 11215908654132681342992) (lf 14027448519) (lf 129757943038128)) (node (node (lf 121508719763613) (lf 14362632278) (lf 121508719763613) (lf 121508719763613)) (lf 12550824091) (lf 14832853147) (lf 3326211))) (node (node (node (lf 40133852274697) (lf 3277117) (lf 40133852274697) (lf 40133852274697)) (node (lf 55528894308389) (lf 117661971955796) (lf 55528894308389) (lf 55528894308389)) (lf 869299194305118384) (lf 1585320401457250336)) (node (node (lf 12013723795) (lf 3424613) (lf 12013723795) (lf 12013723795)) (lf 1532077) (lf 936859236700815496) (lf 15638012073)) (node (node (lf 1261025489527685128) (lf 15771828248) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 12148170899) (lf 12396576851988690042896) (lf 843831)) (node (node (lf 105014166282395) (lf 126455112319016) (lf 105014166282395) (lf 105014166282395)) (lf 68723570810909) (lf 68725718556749) (lf 3178773)))) (node (node (node (node (lf 1597587) (lf 3391773) (lf 1597587) (lf 1597587)) (node (lf 18143888220177) (lf 1925174) (lf 18143888220177) (lf 18143888220177)) (lf 7084401006900703232156) (lf 139103053652125)) (node (node (lf 7379454313395251101828) (lf 3227975) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 30239321546759) (lf 138553498501216) (lf 30239321546759) (lf 30239321546759)) (lf 97926681079912863791333380) (lf 1603338648727093284)) (node (node (lf 117108257235091) (lf 3506553) (lf 117108257235091) (lf 117108257235091)) (lf 15906349229) (lf 1794243) (lf 139104127590573)) (node (node (lf 10404368998033204142098) (lf 136349911810076) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 34638307581975) (lf 14430134419) (lf 208915598639164))) (node (node (node (lf 13221798021) (lf 3506473) (lf 13221798021) (lf 13221798021)) (node (lf 123705863954585) (lf 139650862661696) (lf 123705863954585) (lf 123705863954585)) (lf 69823216672799) (lf 69825498701855)) (node (node (lf 9961593105863934074886) (lf 3211601) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 10920688686960707141640) (lf 17046683755) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 56630151028807) (lf 1071984270166769830)) (node (node (lf 7822230220957683957892) (lf 10939924496) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 16040452263) (lf 15906480325) (lf 140203773255855)) (node (node (lf 33537050976269) (lf 138549069316126) (lf 33537050976269) (lf 33537050976269)) (lf 1116994424494424216) (lf 122609976533143) (lf 140204511576254))) (node (node (node (lf 13355901063) (lf 3424565) (lf 13355901063) (lf 13355901063)) (node (lf 8265006124671624773784) (lf 17046683715) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 35738356162593) (lf 140202699579551)) (node (node (lf 7674638256168252850316) (lf 3162463) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 8560118005452542083208) (lf 1646665) (lf 16712016103)) (node (node (lf 118207768879239) (lf 10939990040) (lf 118207768879239) (lf 118207768879239)) (lf 12953460911) (lf 16040714439) (lf 1859795)) (node (node (lf 8117414157133615939732) (lf 15435874339) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35738222026805) (lf 9224371956933029675162) (lf 3457285))) (node (node (node (lf 92918464454791) (lf 3277119) (lf 92918464454791) (lf 92918464454791)) (node (lf 88255274414894044026257412) (lf 14227955796) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 869298094524989600) (lf 123710025113761)) (node (node (lf 29138736029715) (lf 3359079) (lf 29138736029715) (lf 29138736029715)) (lf 1532067) (lf 1044949476249731208) (lf 1941739)) (node (node (lf 88520954929289) (lf 86871887822876) (lf 88520954929289) (lf 88520954929289)) (lf 1387141674136010772) (lf 15101206735) (lf 2040040)) (node (node (lf 7010483411371519295630) (lf 12080037940) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 106115557187765) (lf 105181121531399715324264476) (lf 3326229))))) (node (node (node (node (node (lf 286725) (lf 3293463) (lf 286725) (lf 286725)) (node (lf 8191210140077751713934) (lf 138550545711156) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 139100906021021) (lf 121510733455517)) (node (node (lf 84122371432581) (lf 3473729) (lf 84122371432581) (lf 84122371432581)) (node (lf 125905424130181) (lf 123159664394326) (lf 125905424130181) (lf 125905424130181)) (lf 1728707) (lf 1013431976714698912)) (node (node (lf 29139004497941) (lf 3342701) (lf 29139004497941) (lf 29139004497941)) (lf 3288702989) (lf 745551) (lf 68726792429645)) (node (node (lf 6789122479188201341064) (lf 105563585773596) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1387141674136010772) (lf 114912724066449) (lf 17114833147))) (node (node (node (lf 4630585349) (lf 3490079) (lf 4630585349) (lf 4630585349)) (node (lf 53330676293661) (lf 13087801408) (lf 53330676293661) (lf 53330676293661)) (lf 35738356244511) (lf 9298154428528259072156)) (node (node (lf 9887797121271134789636) (lf 3424585) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 127005338443943) (lf 136354743648356) (lf 127005338443943) (lf 127005338443943)) (lf 117111478853765) (lf 1062977070778040484)) (node (node (lf 99516339658901) (lf 3416479) (lf 99516339658901) (lf 99516339658901)) (lf 4228259887) (lf 6241787981) (lf 13503584176538450182222)) (node (node (lf 120407194837147) (lf 105563719991326) (lf 120407194837147) (lf 120407194837147)) (lf 136902151184565) (lf 186923151433748) (lf 139105000063196))) (node (node (node (lf 2617368583) (lf 3260715) (lf 2617368583) (lf 2617368583)) (node (lf 106113677893785) (lf 14362894422) (lf 106113677893785) (lf 106113677893785)) (lf 106115691405471) (lf 123710025162959)) (node (node (lf 96217938911367) (lf 3391829) (lf 96217938911367) (lf 96217938911367)) (lf 97318121824421) (lf 118211393167559) (lf 57731273498665)) (node (node (lf 30238650343447) (lf 116557896908816) (lf 30238650343447) (lf 30238650343447)) (lf 35737416622121) (lf 8707854109071898083468) (lf 16040927409)) (node (node (lf 88521223397525) (lf 12886237248) (lf 88521223397525) (lf 88521223397525)) (lf 4228341787) (lf 999917328870719638) (lf 3195139))) (node (node (node (lf 22541666164743) (lf 3408183) (lf 22541666164743) (lf 22541666164743)) (node (lf 1368227) (lf 125357748158536) (lf 1368227) (lf 1368227)) (lf 1441187619047604256) (lf 53332690051153)) (node (node (lf 1812111379) (lf 3375457) (lf 1812111379) (lf 1812111379)) (lf 876589) (lf 12101532530700077023240) (lf 15638241481)) (node (node (lf 963857191810515078) (lf 13087473688) (lf 963857191810515078) (lf 963857191810515078)) (lf 12953460909) (lf 1712209) (lf 991335)) (node (node (lf 52231030431767) (lf 16912449571) (lf 52231030431767) (lf 52231030431767)) (lf 35738221977645) (lf 68725718605909) (lf 3244301)))) (node (node (node (node (lf 1204357) (lf 3473689) (lf 1204357) (lf 1204357)) (node (lf 53328528793629) (lf 13422362678) (lf 53328528793629) (lf 53328528793629)) (lf 106115557073053) (lf 123709890928797)) (node (node (lf 110511187370117) (lf 3178821) (lf 110511187370117) (lf 110511187370117)) (node (lf 6641602578041397330052) (lf 15772336214) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 55530505183301) (lf 8634112179769926238370)) (node (node (lf 46732801155093) (lf 3482023) (lf 46732801155093) (lf 46732801155093)) (lf 11879686309) (lf 1695949) (lf 16980484325)) (node (node (lf 828750302635278472) (lf 116558702215196) (lf 828750302635278472) (lf 828750302635278472)) (lf 103916265447589) (lf 15101206729) (lf 17114816699))) (node (node (node (lf 10000343173) (lf 3211559) (lf 10000343173) (lf 10000343173)) (node (lf 53330676293649) (lf 123158187999296) (lf 53330676293649) (lf 53330676293649)) (lf 69823350956087) (lf 69825498701915)) (node (node (lf 112710479126669) (lf 3162443) (lf 112710479126669) (lf 112710479126669)) (node (lf 1035923583015338118) (lf 15772467302) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 125907840311429) (lf 1892455)) (node (node (lf 117110136316053) (lf 3539325) (lf 117110136316053) (lf 117110136316053)) (lf 91277957943850287122137102) (lf 7315497029) (lf 16040911055)) (node (node (lf 837756402579759250) (lf 117658348077086) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115288604825) (lf 120960574963908) (lf 139104060407996))) (node (node (node (lf 9597689991) (lf 3178801) (lf 9597689991) (lf 9597689991)) (node (lf 123708011454621) (lf 15435874371) (lf 123708011454621) (lf 123708011454621)) (lf 140200686117023) (lf 123710025097375)) (node (node (lf 26939175837705) (lf 3539285) (lf 26939175837705) (lf 26939175837705)) (lf 97318121808009) (lf 118210990497927) (lf 66527500738633)) (node (node (lf 47832447000599) (lf 126453501706256) (lf 47832447000599) (lf 47832447000599)) (lf 35737416605713) (lf 7449747535) (lf 1071986469257216176)) (node (node (lf 103914654638229) (lf 13423108168) (lf 103914654638229) (lf 103914654638229)) (lf 16845873339) (lf 1558297154291458074) (lf 3285391))) (node (node (node (lf 22541666164741) (lf 3522875) (lf 22541666164741) (lf 22541666164741)) (node (lf 29140078370853) (lf 136352864600136) (lf 29140078370853) (lf 29140078370853)) (lf 106115557171361) (lf 12986944728738600452128)) (node (node (lf 12013707411) (lf 3514795) (lf 12013707411) (lf 12013707411)) (lf 876603) (lf 128107132035271) (lf 128108474212521)) (node (node (lf 10330320810210796666888) (lf 123155503644696) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12953460881) (lf 53331750395977) (lf 1040471)) (node (node (lf 86441664369572614550798350) (lf 98967321215016) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 68723839311917) (lf 68725987057741) (lf 3244303)))) (node (node (node (node (lf 1335431) (lf 3277083) (lf 1335431) (lf 1335431)) (node (lf 35736342749201) (lf 15301640246) (lf 35736342749201) (lf 35736342749201)) (lf 139100905971885) (lf 139103053717709)) (node (node (lf 110512261177481) (lf 3342661) (lf 110512261177481) (lf 110512261177481)) (node (lf 1368103) (lf 125359358771296) (lf 1368103) (lf 1368103)) (lf 55531042086981) (lf 59930162274341)) (node (node (lf 83418980840616371454885892) (lf 3424633) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 11611185293) (lf 1695939) (lf 16980484269)) (node (node (lf 50029859676187) (lf 126454307012636) (lf 50029859676187) (lf 50029859676187)) (lf 828761849185206420) (lf 14698586323) (lf 68726792364093))) (node (node (node (lf 13221601413) (lf 3408169) (lf 13221601413) (lf 13221601413)) (node (lf 123705863954589) (lf 15772155968) (lf 123705863954589) (lf 123705863954589)) (lf 34638576148511) (lf 53332690001951)) (node (node (lf 112711552966797) (lf 3293515) (lf 112711552966797) (lf 112711552966797)) (node (lf 26940786663433) (lf 16643981419) (lf 26940786663433) (lf 26940786663433)) (lf 8412670170696942895236) (lf 1071984270166999238)) (node (node (lf 117110136283269) (lf 83572547584016) (lf 117110136283269) (lf 117110136283269)) (lf 16040468655) (lf 15906513101) (lf 16040714415)) (node (node (lf 1286173) (lf 10604077086) (lf 1286173) (lf 1286173)) (lf 864792845361676440) (lf 120960574849172) (lf 140203773386943))) (node (node (node (lf 11208351879) (lf 3326257) (lf 11208351879) (lf 11208351879)) (node (lf 123708011454609) (lf 16644595832) (lf 123708011454609) (lf 123708011454609)) (lf 1144019871287689390) (lf 140202699612319)) (node (node (lf 6493974569610265067656) (lf 3244381) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 6789194545579406164104) (lf 127008023044231) (lf 15638257893)) (node (node (lf 118207768879251) (lf 139647641436176) (lf 118207768879251) (lf 118207768879251)) (lf 106114751783081) (lf 14966989007) (lf 2056419)) (node (node (lf 103914386137229) (lf 15033720928) (lf 103914386137229) (lf 103914386137229)) (lf 16845856923) (lf 16846151899) (lf 3350935))) (node (node (node (lf 40134926016521) (lf 3162431) (lf 40134926016521) (lf 40134926016521)) (node (lf 55528088969221) (lf 123159530176596) (lf 55528088969221) (lf 55528088969221)) (lf 869299194305118368) (lf 1585320401323032608)) (node (node (lf 7748434236364146507923) (lf 3457381) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1433763) (lf 8560226109437932765320) (lf 9150634525732254580904)) (node (node (lf 1261025489527668744) (lf 136349643374616) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 12550824083) (lf 12396644407632502292496) (lf 712759)) (node (node (lf 105014166282391) (lf 136350717116456) (lf 105014166282391) (lf 105014166282391)) (lf 68723570745373) (lf 68725718556701) (lf 3195157)))) (node (node (node (node (lf 873787397950718084) (lf 3440925) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 35736342732825) (lf 16643981366) (lf 35736342732825) (lf 35736342732825)) (lf 9298023808194401697964) (lf 9298167940976811344076)) (node (node (lf 7379454317793297612932) (lf 3293511) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 56628540153895) (lf 139653010145376) (lf 56628540153895) (lf 56628540153895)) (lf 97926681115943859833552900) (lf 13134568226422339960868)) (node (node (lf 99516339626131) (lf 3539321) (lf 99516339626131) (lf 99516339626131)) (lf 15906218125) (lf 1925339) (lf 130307497500845)) (node (node (lf 10404369013426366930962) (lf 138548935098396) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 3691307031) (lf 14698569875) (lf 1711436585126035516))) (node (node (node (lf 1105927) (lf 3522857) (lf 1105927) (lf 1105927)) (node (lf 106113677910161) (lf 13422362691) (lf 106113677910161) (lf 106113677910161)) (lf 96114251527134608856891438) (lf 105785658223678075989245982)) (node (node (lf 9961593105864873598982) (lf 3244369) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 10920940892388331929636) (lf 17047576702) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 43435608825863) (lf 1071983720075411622)) (node (node (lf 1237015) (lf 9664118800) (lf 1237015) (lf 1237015)) (lf 12819226767) (lf 13758931085) (lf 9372022478413690945710)) (node (node (lf 85837127537679366701088780) (lf 139648580960286) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 1116998273120665752) (lf 122060220809414) (lf 140203706269886))) (node (node (node (lf 13356032135) (lf 3473717) (lf 13356032135) (lf 13356032135)) (node (lf 8265006124671624773776) (lf 17047249022) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 35738221944865) (lf 140202699514015)) (node (node (lf 7674638256168252850312) (lf 3211615) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 8560118009301034123400) (lf 44535120453641) (lf 15638257865)) (node (node (lf 118208171532435) (lf 92369177608216) (lf 118208171532435) (lf 118208171532435)) (lf 11879702673) (lf 13893165199) (lf 1859763)) (node (node (lf 8117414155484147122316) (lf 15436374118) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 35738222026781) (lf 1810525) (lf 3514795))) (node (node (node (lf 110510650499207) (lf 3350935) (lf 110510650499207) (lf 110510650499207)) (node (lf 99517413531813) (lf 15772319828) (lf 99517413531813) (lf 99517413531813)) (lf 565315) (lf 123709890896033)) (node (node (lf 46730922074131) (lf 3178861) (lf 46730922074131) (lf 46730922074131)) (lf 1053944579064430754) (lf 647245) (lf 1958123)) (node (node (lf 101715631349911) (lf 10469269532) (lf 101715631349911) (lf 101715631349911)) (lf 169328817643556) (lf 123709085573265) (lf 16712007864)) (node (node (lf 8191075032088930599054) (lf 116560312827956) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 106115557187741) (lf 123709890978005) (lf 3162391))))) (node (node (node (node (node (lf 286727) (lf 3375385) (lf 286727) (lf 286727)) (node (lf 1318945) (lf 12885426230) (lf 1318945) (lf 1318945)) (lf 106115557138605) (lf 139103053766813)) (node (node (lf 92918464454789) (lf 3506497) (lf 92918464454789) (lf 92918464454789)) (node (lf 99517413499013) (lf 125358687682646) (lf 99517413499013) (lf 99517413499013)) (lf 1859779) (lf 123709957996704)) (node (node (lf 46731190542357) (lf 3162479) (lf 46731190542357) (lf 46731190542357)) (lf 7315267629) (lf 876623) (lf 68726792429613)) (node (node (lf 720660063086346376) (lf 10469531676) (lf 720660063086346376) (lf 720660063086346376)) (lf 101716973740181) (lf 15101206733) (lf 16980599003))) (node (node (node (lf 4630683653) (lf 3522847) (lf 4630683653) (lf 4630683653)) (node (lf 35736342700049) (lf 109964048269376) (lf 35736342700049) (lf 35736342700049)) (lf 69823350956091) (lf 9298167940976408625308)) (node (node (lf 86321394720901) (lf 3457353) (lf 86321394720901) (lf 86321394720901)) (node (lf 127004935774343) (lf 138553766936676) (lf 127004935774343) (lf 127004935774343)) (lf 125907571875973) (lf 1044961022799544484)) (node (node (lf 117108525703317) (lf 3441021) (lf 117108525703317) (lf 117108525703317)) (lf 3288719375) (lf 7315529805) (lf 13503516619794991923246)) (node (node (lf 102814874558611) (lf 10603749406) (lf 102814874558611) (lf 102814874558611)) (lf 101716973658265) (lf 186922681532436) (lf 139105000063164))) (node (node (node (lf 2617434119) (lf 3309867) (lf 2617434119) (lf 2617434119)) (node (lf 123705863938201) (lf 15033983072) (lf 123705863938201) (lf 123705863938201)) (lf 140200686117051) (lf 140202833862871)) (node (node (lf 113811198828687) (lf 3424597) (lf 113811198828687) (lf 113811198828687)) (lf 101716168335525) (lf 127007486189767) (lf 66527500755017)) (node (node (lf 47830836387863) (lf 117657408552976) (lf 47830836387863) (lf 47830836387863)) (lf 26941189333009) (lf 1695823) (lf 15906709713)) (node (node (lf 86322065875085) (lf 1335363) (lf 86322065875085) (lf 86322065875085)) (lf 1414164371881811994) (lf 1794139) (lf 3227907))) (node (node (node (lf 40133852209159) (lf 3506487) (lf 40133852209159) (lf 40133852209159)) (node (lf 1466531) (lf 126457259802696) (lf 1466531) (lf 1466531)) (lf 1441187618913386528) (lf 53332689952801)) (node (node (lf 1812127763) (lf 3408225) (lf 1812127763) (lf 1812127763)) (lf 385059) (lf 12101532530700077006856) (lf 15638241449)) (node (node (lf 1253401) (lf 109961363914776) (lf 1253401) (lf 1253401)) (lf 11879686289) (lf 53331750412361) (lf 991319)) (node (node (lf 86440483642843358226989070) (lf 16912769148) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 35738221977629) (lf 53332555767885) (lf 3326221)))) (node (node (node (node (lf 1335429) (lf 3490073) (lf 1335429) (lf 1335429)) (node (lf 18144022437905) (lf 14227767350) (lf 18144022437905) (lf 18144022437905)) (lf 139101174472877) (lf 139103322218701)) (node (node (lf 110512261111941) (lf 3195205) (lf 110512261111941) (lf 110512261111941)) (node (lf 8412490009117514285188) (lf 136353804124246) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 55531042054213) (lf 1876069)) (node (node (lf 29139004465157) (lf 3252619) (lf 29139004465157) (lf 29139004465157)) (lf 12685025453) (lf 1679555) (lf 15906676941)) (node (node (lf 828750302635262088) (lf 117658213859356) (lf 828750302635262088) (lf 828750302635262088)) (lf 103916265447573) (lf 14027399313) (lf 16846119099))) (node (node (node (lf 11074084997) (lf 3227943) (lf 11074084997) (lf 11074084997)) (node (lf 88521357631641) (lf 125357211287616) (lf 88521357631641) (lf 88521357631641)) (lf 35738356146207) (lf 53332690034719)) (node (node (lf 112711552868493) (lf 3195211) (lf 112711552868493) (lf 112711552868493)) (node (lf 1384489) (lf 136354877866086) (lf 1384489) (lf 1384489)) (lf 125908377182341) (lf 13208364209916567142438)) (node (node (lf 99516339626117) (lf 3359103) (lf 99516339626117) (lf 99516339626117)) (lf 11879702695) (lf 7315628109) (lf 16040911023)) (node (node (lf 981871590655615122) (lf 123155906297886) (lf 981871590655615122) (lf 981871590655615122)) (lf 136902151184553) (lf 120960574963860) (lf 2089087))) (node (node (node (lf 10134560903) (lf 3211569) (lf 10134560903) (lf 10134560903)) (node (lf 106113677861009) (lf 15436636262) (lf 106113677861009) (lf 106113677861009)) (lf 140200551866527) (lf 140202833862815)) (node (node (lf 44533509398541) (lf 3359067) (lf 44533509398541) (lf 44533509398541)) (lf 101716168319113) (lf 127007083520135) (lf 66527500738601)) (node (node (lf 84023517546404981246148614) (lf 15771762704) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 35737416572945) (lf 5436465167) (lf 130857723101360)) (node (node (lf 121506840682645) (lf 14227767331) (lf 121506840682645) (lf 121506840682645)) (lf 12819325107) (lf 14967087323) (lf 3293443))) (node (node (node (lf 40133852209157) (lf 3178813) (lf 40133852209157) (lf 40133852209157)) (node (lf 55528357437477) (lf 138551887888456) (lf 55528357437477) (lf 55528357437477)) (lf 106115557105825) (lf 1585320401457348640)) (node (node (lf 14161191059) (lf 3539297) (lf 14161191059) (lf 14161191059)) (lf 10994736881380318609442) (lf 114912455614601) (lf 16712016073)) (node (node (lf 1261025489527685140) (lf 125354526933016) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 7084346957107568115856) (lf 53331750395921) (lf 1040439)) (node (node (lf 86441664369572614550765582) (lf 11274731560) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 68723839311901) (lf 53332555702301) (lf 3260687)))) (node (node (node (node (lf 1597575) (lf 3293467) (lf 1597575) (lf 1597575)) (node (lf 53328528793617) (lf 15435874358) (lf 53328528793617) (lf 53328528793617)) (lf 139100905971869) (lf 121510330736797)) (node (node (lf 110512261243017) (lf 3162439) (lf 110512261243017) (lf 110512261243017)) (node (lf 30239724216359) (lf 126458870415456) (lf 30239724216359) (lf 30239724216359)) (lf 55531042021381) (lf 1603340847951945796)) (node (node (lf 86321931657363) (lf 3449251) (lf 86321931657363) (lf 86321931657363)) (lf 15906218149) (lf 1794255) (lf 15906480301)) (node (node (lf 50031738740763) (lf 10469859356) (lf 50031738740763) (lf 50031738740763)) (lf 846776247694688404) (lf 14295916691) (lf 208915598770268))) (node (node (node (lf 11074183301) (lf 3424553) (lf 11074183301) (lf 11074183301)) (node (lf 88521357598865) (lf 136352327729216) (lf 88521357598865) (lf 88521357598865)) (lf 34638307647519) (lf 69825498701903)) (node (node (lf 918828892453707908) (lf 3342667) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 57727649128487) (lf 16644923512) (lf 57727649128487) (lf 57727649128487)) (lf 8412670172895966150788) (lf 1071984270166999206)) (node (node (lf 6641530511650192507012) (lf 85771570872336) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12819226791) (lf 14027432077) (lf 140203773452495)) (node (node (lf 51129237069845) (lf 15771877406) (lf 51129237069845) (lf 51129237069845)) (lf 1116998273120764072) (lf 1761367) (lf 140204511707358))) (node (node (node (lf 13355835527) (lf 3375413) (lf 13355835527) (lf 13355835527)) (node (lf 7084274890716363292816) (lf 16912449603) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 1581121) (lf 140202699579599)) (node (node (lf 7674566190327676371080) (lf 3277149) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 8560118009301034123428) (lf 8486430125394151096454) (lf 128108608659657)) (node (node (lf 87421443301511) (lf 85772107743256) (lf 87421443301511) (lf 87421443301511)) (lf 11879702697) (lf 16040730831) (lf 2056403)) (node (node (lf 6936696433977169445004) (lf 15301640227) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 9224227824150620029082) (lf 14967070875) (lf 3416479))) (node (node (node (lf 40134926082057) (lf 3211583) (lf 40134926082057) (lf 40134926082057)) (node (lf 55528894275589) (lf 125358553464916) (lf 55528894275589) (lf 55528894275589)) (lf 869299194305052832) (lf 123710025212113)) (node (node (lf 1220629) (lf 3506533) (lf 1220629) (lf 1220629)) (lf 1532079) (lf 1044945627757707400) (lf 893035)) (node (node (lf 88520954929301) (lf 138548666662936) (lf 88520954929301) (lf 88520954929301)) (lf 1482805) (lf 123709085573321) (lf 2039929)) (node (node (lf 105014032031895) (lf 138549740404776) (lf 105014032031895) (lf 105014032031895)) (lf 95507501207548606221221916) (lf 105181121531399715726983196) (lf 3277077)))) (node (node (node (node (lf 1089541) (lf 3490077) (lf 1089541) (lf 1089541)) (node (lf 53328528777241) (lf 16912449590) (lf 53328528777241) (lf 53328528777241)) (lf 9298023808194401632412) (lf 8265136760400524181660)) (node (node (lf 15944059559941) (lf 3342663) (lf 15944059559941) (lf 15944059559941)) (node (lf 56627600613383) (lf 126459138850916) (lf 56627600613383) (lf 56627600613383)) (lf 117111747322053) (lf 130307766132933)) (node (node (lf 117108525670547) (lf 3187075) (lf 117108525670547) (lf 117108525670547)) (lf 8707709976289488437388) (lf 1053962173398220994) (lf 139104127393965)) (node (node (lf 10404369013426501148690) (lf 139648446742556) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1396149973036613654) (lf 1744981) (lf 1711436585126035516))) (node (node (node (lf 1543577607) (lf 3162411) (lf 1543577607) (lf 1543577607)) (node (lf 123705863954577) (lf 14227767363) (lf 123705863954577) (lf 123705863954577)) (lf 96114251527134608856891422) (lf 123710025195735)) (node (node (lf 87420906365063) (lf 3260753) (lf 87420906365063) (lf 87420906365063)) (node (lf 10920940888539839889416) (lf 138555109113976) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 56629748359175) (lf 1908841)) (node (node (lf 17044108140563) (lf 105562780467216) (lf 17044108140563) (lf 17044108140563)) (lf 16040583343) (lf 15906611405) (lf 16040960209)) (node (node (lf 85837127663781805736280084) (lf 12080930868) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1531963) (lf 122060220809366) (lf 1148555359906676926))) (node (node (node (lf 7305658333200028598407) (lf 3506485) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 303139) (lf 116561655005256) (lf 303139) (lf 303139)) (lf 11806208975238779502624) (lf 8265145767599913156766)) (node (node (lf 7674638256168252833928) (lf 3293535) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8560118009301034107016) (lf 12101532530700077023300) (lf 15638257833)) (node (node (lf 118208171532423) (lf 98966247473176) (lf 118208171532423) (lf 118208171532423)) (lf 106114751766697) (lf 16040845519) (lf 1728691)) (node (node (lf 8117414157133615890572) (lf 1925283) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 68723839311931) (lf 53332555817045) (lf 3547567))) (node (node (node (lf 92919001325703) (lf 3375425) (lf 92919001325703) (lf 92919001325703)) (node (lf 125905692598437) (lf 136353669906516) (lf 125905692598437) (lf 125905692598437)) (lf 581699) (lf 123709958095056)) (node (node (lf 29139004465171) (lf 3195245) (lf 29139004465171) (lf 29139004465171)) (lf 1417261) (lf 630851) (lf 1925347)) (node (node (lf 88520954912905) (lf 10940022812) (lf 88520954912905) (lf 88520954912905)) (lf 169328817643540) (lf 14027448465) (lf 2039992)) (node (node (lf 8191210140627843104918) (lf 117659824472116) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139101174472891) (lf 139103322218715) (lf 3211543))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b16105842b08c5 0x2b1e405891711d1 0x104c1cc4ac98cde 0xbf2565c12f050e) (w 0x23c2566c4470896 0x4341bf48f1924a 0x2b4632b85bc959f 0x201c431c93110c5)) (q (w 0x2b56492892295a7 0x14e40ee4ad791ce 0x1b40044ad98a7a 0x1d5c3db4adb80ca) (w 0x1c3401c84b295bb 0x1e1c3d285ad0b5e 0xf2c0d94adf8b2a 0x27d2570c1d903be))) (q (q (w 0x1e403f8951069e 0x2b963ab85ae95c7 0x1e143d24ae78f4a 0x2bae0ac85be95d3) (w 0x170a576c931125d 0x16c2577c645098a 0xdfa578c135094a 0xcdc1564af3820a)) (q (w 0x20c6485883095eb 0x27c651b83b313e1 0x2a6c51c82411375 0x111422482fc95ef) (w 0x2be611c818c8893 0x1ea240dc9251035 0x4b42d74afb8f0a 0x26e41208a3695fb)))) (q (q (q (w 0x245c40e4aff9532 0xdec0e1881d90b6 0x2c06492888086f7 0x1e0c581c3b113e1) (w 0x2c1e49088ae960b 0x27c458183ad13e9 0x2c0e2c6867e93e3 0x27d2584c40b15f5)) (q (w 0x216a585c3a70756 0x196c2df485b922e 0x17e266805e961b 0x1ee2587c44d0f75) (w 0x24944624b118e56 0x1a8a58ac8e71627 0x23b44754b178dda 0x216258cc88711d7))) (q (q (w 0x2c7622f8b1b9602 0x170258fc8590701 0xebc4ba4b218996 0x25764f8895d12c6) (w 0x16b24f8c917118d 0xecc5014b23893e 0x1e9a4f6cb0b13da 0x13342e14b0b8f0a)) (q (w 0x1f363e687ee964b 0xe123f7c93110fd 0x117c593c88310b6 0x2cae37787829653) (w 0x2cb64c0812d1319 0x16d2597c35f05f9 0xda423d4b31893e 0x2cd611781fc9667))))) (q (q (q (q (w 0x1eb259bc58d0d11 0x1f444024b398e1a 0x1f763ee881e8fa3 0x142c42388e11169) (w 0x1ccc17e480585de 0xdcc1c9481f8dfa 0x11ca59ec1211677 0x133400e4b3f86d2)) (q (w 0x2d0e20587a89683 0x2d1611c844d08f1 0x212617787d51091 0x1ea25a3c5930b5d) (w 0x1e2417e4b49882e 0x2d3621084649697 0x2002575c65b15d5 0x49c4fe4801921e))) (q (q (w 0x16ba596cb2d024a 0x14c427c4b4f8c32 0xc3417e4b5189ee 0x2d56492885896a7) (w 0x29564f18a550039 0x186c5abc7130f59 0x2d6e476885e96b3 0x169c1c08b5d9196)) (q (w 0x2d8658a867496bf 0x127c30b811f0b69 0x2d963c28b4896c7 0x119a3f7c7ef125d) (w 0x2d842d4492f9636 0x232e47688ca96c3 0x1df25b3c5e912ed 0x120c5a04b698752)))) (q (q (q (w 0x2dae1b482de9683 0x220c48ac9171229 0x2dbe32485c296db 0x1d2247dc93111f5) (w 0x1e1c2ed4b718e1a 0x2dd6307867e96e7 0x1a1a423c84705dd 0x2d225bbc23b0c9e)) (q (w 0x6a42ed4b798c26 0x4940c741a98b3a 0xda416e4b7b848a 0x104423d4b7d8de6) (w 0x1dbc5384b7f848a 0x216e42d89269703 0x2e163cd8b8386fe 0x2e1e08285f107e6))) (q (q (w 0x1e6a5c4c917124d 0x17c43cd4b8b90b6 0x2e3e2e88760971b 0xdfa5c8c6171661) (w 0x24c0c34b939636 0xd0c1038466972b 0x25a41d589fc972f 0x25841d589fa93fb)) (q (w 0x2c0658089229733 0x249441a4b9b88c6 0x48c0c74b9d90b2 0x20dc48b8882973f) (w 0x2e8e25186a69743 0x13ea5d2c78f0ec1 0xdf25d3c49f0b06 0x2ea61f985f11716)))))) (q (q (q (q (q (w 0x2eae4b5877512c1 0x16bc3cd80f71705 0x2ebe10c8958975b 0x22925d8c43308c9) (w 0x2ece47488a5922e 0x2ede3398bb589ca 0x24d25dcc7850f6d 0x243c3e34bbb80ea)) (q (w 0x2efe0048843177b 0x20da5e0c41505f9 0x100c5e04837922e 0x245de88b09783) (w 0x248c3cd4bbd8a16 0x2b5c3cd49238fae 0x228a5e1c67515af 0x168a5e2c8c5124a))) (q (q (w 0x181c2ed4bc7962a 0x106417e4bc9834a 0x9cc34d4419880a 0x7f41e884549797) (w 0x1f543e944558406 0x1f5c46285a28fa7 0xaa25e6c8a30fab 0x2f4602e8bcf84ca)) (q (w 0xaf259dc11d1675 0x1e1c3b04bd384e6 0x17ac08885a497ab 0x1f6446385a297af) (w 0x1a6a3ecc79b124e 0x1dea463c2730da2 0x2c6423146b38d66 0x123c5134bd98cde)))) (q (q (q (w 0x2c543374bdb945e 0x2f7e1ec847697bb 0x118a5cdcb9b0f35 0x2f861bf8b1b9636) (w 0x1d225f1cad70cdd 0x1c845f2c7510622 0x1e3417e4be78e92 0x2fae580879897d3)) (q (w 0x22a25f6c3e908ce 0x20ee41d88a991da 0x5d4408c7df1021 0x11e4206844897df) (w 0x5ca5f8c23308f6 0x123c2d14bf3827a 0x2606083898097eb 0x16a45fbc9f1124d))) (q (q (w 0x1a9c38184890f2e 0x2e2c5674bf98d4a 0x232c2d24bfb87d2 0x24ae3cd892b17fb) (w 0x2ffe08685e907d2 0x30063e487c70011 0x217a601c3e91709 0x30161c08bfd97fa)) (q (w 0x2f162d48bc509c1 0x1c82564cac902e9 0x301e3a587510a6a 0x138a604c6d109c5) (w 0x302e03b86d1179a 0x7fa606c7030f2d 0xf643cd4c0f8346 0x304e03881729823))))) (q (q (q (q (w 0x302260ac5991749 0x123c5064c1780ee 0x14b43cb4c19942a 0x307607b85a89837) (w 0x21a241ec7df1079 0xa9417e48698fbe 0x30860868380983f 0xbba3efc7df10c1)) (q (w 0x1dbc5034861977e 0x308e5d98674977f 0x142a421c84305dd 0xfec17e48b19162) (w 0x104c20082fc984b 0x2d243ac8396984f 0x6942ed4c29882e 0x5d2615c78b0caa))) (q (q (w 0x17ac5b04c2d80c2 0x30be38686a496c3 0x2164618c9251011 0x30d647888a29867) (w 0x20d261bc5330e91 0xbc04e4c3991e2 0x30f618983929877 0x229a61fc3af0ef9)) (q (w 0x310640688a7921a 0x5d24c0c10d1301 0x29c0ef4c439882 0x311e4418464988b) (w 0x5d4624cac70ce9 0x1f243e38ada9897 0x313e38d86a4989b 0x2612628c4890b4d)))) (q (q (q (w 0x5ca629c22b043e 0x2c4c4044c5595a6 0x2262cc5a718af 0x287a3e0c7c30f82) (w 0x30c458f47c38ede 0x7fa58fc27302ea 0x23142d24c318342 0x1dd450f48c58fae)) (q (w 0x243441c4c5b9522 0x19ba62ec80d1073 0x87c3374c5f8bd6 0x2fa63808be898c3) (w 0x318e2d28c5702dd 0x2202632cc570b49 0x5240b94c679246 0x1f1c56d800918d3))) (q (q (w 0x245c40547c78f92 0xaea405c8830f93 0x1e143dc42bb84d6 0x2b6e2f58982922f) (w 0x2a0a0a3c1471345 0x12bc3534c6b8ede 0x31be03b817298db 0x5d2638c42d1735)) (q (w 0x1b4415f4c738212 0x2ac06d4c7584e6 0x1f5c42c837e98ef 0x21663ba8a928faf) (w 0x2d6e4078b5b06fd 0x36a620cc4102e5 0x12bc2da4c7986ce 0x31f603b8c7498f7))))))) (q (q (q (q (q (q (w 0x23ba63fc44f0f7d 0x2fbe33780f717de 0x19d2640c85f06fd 0x21406b4c839632) (w 0x321e3ba8a90990b 0x32261f981111709 0x16fa58dcb1b06f9 0xf4c3b04c8b8b26)) (q (w 0x216451043d387aa 0x142c58388dc90b3 0x29c64248dd8c7a 0xf2e1e5841c960f) (w 0x119a20ec78d18fd 0x101c6124c7f869e 0x32163ba8a84984b 0x138a646c7751425))) (q (q (w 0x1dc24782c11076 0x323e2a986809077 0x119a648c5930b61 0x3222649c3ef043a) (w 0x17d44954c898bea 0x1d4429a874a9257 0x325e03b82c0992b 0x11e423a83591849)) (q (w 0x326e08389829933 0x1df264ec5f50b49 0xd8c5664c9f8dc6 0x1024650c47508f6) (w 0x1d6418683909947 0x11e2652c3110f4e 0x30406e4ca786b6 0x64c0ca88049953)))) (q (q (q (w 0x32ae2c684f2832b 0x1df20b6cc5702d9 0x2ac0ef477d8db6 0x41c0b685a6995b) (w 0x2e244794caf8412 0x2e2632285bc91e7 0x32c62cc863f0b79 0xe62659c48f0b4d)) (q (w 0x250a65ac47b061a 0xbf265bc07700e2 0x1eea65cc3fd081a 0xd9423d4cbb8c9e) (w 0x223e490888e997b 0xa3c1c84cbf9176 0x11ea660c2f306e2 0x9ac1cc4cc3849a))) (q (q (w 0x331e61a84e2998b 0xe0a664c0510319 0x332e088838387e6 0x1a2265ec4071979) (w 0x1e72666c60f0b02 0x1b8c50a4ccf97ee 0x11ec1b2844899a3 0x15ec3434cd388ea)) (q (w 0x335e324868699ab 0x33662bd86450d0d 0x1a0a66dc6110d11 0x2e7a66ec63f0c02) (w 0x12e435e4cdf811a 0x1a74479879c99c3 0x23ce42e8cca8f3b 0x622665c90d11e9))))) (q (q (q (q (w 0x11e2671c18d005a 0xd8c2244ce5865e 0x231a673c47508f6 0x123c479890d11ea) (w 0x68c1eb48f384e6 0xb4017839891eb 0x331607b8cc499d3 0x33ae36986c914cd)) (q (w 0xaa619b80590551 0x2d4a676c70d0f4d 0x32744cd4b538662 0x1ae2677c0f7024a) (w 0xdc45a94cf180a6 0x33ce23d83930732 0x1e5a67ac12d0b61 0x1ee25fbc5a317ee))) (q (q (w 0x329a67bc6bd0eaa 0x1d741c84ca7959a 0x33ee39587b699f3 0x33d267ec75d0729) (w 0xcd43dc4cff8b26 0x1b942c687509a03 0x1f4e3e980089a07 0x1d3a682c63f0b85)) (q (w 0x341e1ad8479067e 0x342634586d50d71 0x372685c07509cd 0xa2c1ca4d0d817e) (w 0x30f661e83949a1f 0x592688c6470b7d 0x2222689c00d0016 0x164406f48899116)))) (q (q (q (w 0x345e5f487b89a2b 0xe542d884a3051d 0x5b60b685a89a33 0x346e028805501a9) (w 0x2fa268ec60b0b5d 0xffc17e4d1f866a 0x44464e4d21881e 0x349634586b49a47)) (q (w 0x209a693c0310b61 0x2db423248279116 0x287c1f789829a53 0x1eec3998be89a57) (w 0x113c3dd4d2d8f7a 0x1e9a697cbe905fa 0xe4c67987590df6 0x2a9a679c40b08ea))) (q (q (w 0x592698ca6f091e 0xc54147416586e6 0x9941544d338066 0x34ce1318d328553) (w 0x1e42155c2650555 0x1bf439e47018e02 0x136624184d88e7b 0x1a3226bc48309ad)) (q (w 0x120425b468d890e 0x12c624084b0896f 0x12d2259c4810965 0x99415644b58902) (w 0x1c8637d8720855b 0xa32147c263051d 0x98c148428d84c6 0xa4e13182928523)))))) (q (q (q (q (q (w 0x2d4a3c8c26515e9 0x1bdc3854af584c6 0x1c2637b87088e17 0x1272150c2610541) (w 0x11f424d449d88fa 0x130623f84c08937 0x9e2261c47f0985 0x1be4394427984be)) (q (w 0x126623e84988e53 0x1c9a392c6f90e49 0x97c13d47278df2 0x2d4e1d18b7a84f7) (w 0x1dfa583c243160d 0x1ddc5824b7b874a 0x329620a8ca4960b 0x339a17dc2fb1981))) (q (q (w 0x146c56f4cc1847a 0x20ee368883a95bf 0x223e7c7cf0011 0x1f2c00447c58f8a) (w 0xa63ed80288013 0xbba3e5c83f05dd 0x211417747db9082 0xcb6425832c85df)) (q (w 0xf1a41fc86b078d 0x22b428543c790da 0x2116457850a9083 0x142a425c8b30a15) (w 0x22dc285486b916a 0x21b646785cc8a17 0x208a2e6c8d10b99 0x24c441f48239262)))) (q (q (q (w 0x21b6498886c907f 0xa22e6c9250b99 0x23b44074029921a 0x20964768824901f) (w 0x1fc2410c88b1041 0x222c1e347f19116 0x21d648f8874878f 0x1ff23f4c91f0fd1)) (q (w 0x247c44b47fd923e 0x225e48f88da9117 0x1f2a456c91f120d 0x247c42047cb923e) (w 0x1f8e49087e29083 0x21c23fac9210fe9 0x248447f48719242 0x1f1649087c4915f))) (q (q (w 0x21123edc9210fb5 0x243c41748459242 0x22464878890905f 0x22fa44dc90f1135) (w 0x242c00448b39216 0xbbe48582ee8013 0x1fe2425c90b1095 0x238440b47f991c2)) (q (w 0x224e4708892902f 0x230244ec8e11139 0x238446c48b591c2 0x22fe47088de916f) (w 0x21aa3e7c8e10f9d 0x21f4415486b91c2 0x206643e88189057 0x1fea419c87d1065))))) (q (q (q (q (w 0x21f43f347fb90fa 0x215643e88548fcf 0x7228ac5150039 0x120400e4485890a) (w 0x120e241801c8903 0x72243c4870039 0x146c00e450f8a1e 0x21f6525801c8a37)) (q (w 0x72460ca410039 0x296400e48cf944a 0x236652e801c91a3 0x7246dca450039) (w 0x293c00e48df9416 0x23b64b2801c91c3 0x7247fca470039 0x6c28f401d9312))) (q (q (w 0x241e4e4851e8037 0x147a008c0110a3d 0x277c4834017802e 0x1a36134868c8a3f) (w 0x21f2243c269090d 0x2744460487d93b2 0x233e4e288ce9183 0x2362468c9e711a1)) (q (w 0x274c46d48d993d6 0x237e4e188de91b7 0x23b2470c9dd11c1 0x275447f48ed92b6) (w 0x764bf801c91ff 0xe02483c51115bd 0x44242490b84e6 0x2b74398890d802e)))) (q (q (q (w 0x9cc1be490f8b2e 0x243c325890c923f 0x165c2ca86fb0e26 0x243630585af15ce) (w 0x243e1f383e91339 0x248636986cf14c9 0x249637284a309f5 0xbc14749318b1a)) (q (w 0x247a4b2c395187a 0x6c52a498996aa 0x272655b8011002e 0x1d224e8c8f10d31) (w 0xe4a4eac70f0b0e 0x1d643c68c3d083e 0x282e5b6846293bf 0x1bdc183852d1009))) (q (q (w 0x114a512c6990d36 0x1e145dc87bb067e 0x2aa42478a709483 0x10cc2158a20948b) (w 0x292e1408394948f 0x293e50a86cd1419 0x192c52cc57b0cfd 0x26a42158a0c94bb)) (q (w 0x1ef41878d1e95bf 0x113423c84750f76 0x24bc1be4ae78cb6 0x339e24485b2925f) (w 0x347e198833d01a9 0xdc469ac0370721 0xcc417e82fb85f6 0x33cc23d8475194a)))))))) (q (q (q (q (q (q (q (w 0x34de69981de99e7 0x16a269cc76f1581 0x315c2d44d3b820e 0x41c69fc1751a7b) (w 0x308c2734d418bd6 0x350e63281749847 0x1eb43d483111695 0xa6414f88608623)) (q (w 0x35163c287ba9697 0xe4a679c40b19e5 0xbf217dc37105f6 0x37a1b1c36306b2) (w 0x9ac69982c300c2 0x5046004d47855e 0x352e073819a9a93 0x5d26a6c7570b81))) (q (q (w 0x18bc3374d4f8206 0x23d61b888f49aa3 0x354e23b83630f12 0x35560b9839b0581) (w 0x355e130825f0579 0x1e1c32985991791 0x166c0ae80f49793 0x356608e81a106e6)) (q (w 0x24f450d89c306c5 0x20f44088d549ab7 0x200e00488029aab 0x357e0238d5d82a2) (w 0x5cc160810b01fa 0x20f46ab881102ea 0x358e08385a49ac3 0x9244c14d658bd6)))) (q (q (q (w 0x5243e94d67927a 0x5d40b9810b01fa 0x50407e816e9ad3 0x1b403287d29ad7) (w 0x24626b6cd6b1ad2 0x27846ab87791072 0x35c614b88429adf 0x19ba6b9c5df0b45)) (q (w 0x35de2ef8d758c5a 0x10fe21f82e90881 0x1106510844d1345 0x5ba6bcc5df1aa1) (w 0x35f607e8d7b827e 0x19bc6bfc8c511cd 0x360e32889c89b03 0x361648b8d450abe))) (q (q (w 0x1a6a6c3c14518c5 0x11f452485a7198a 0x3dc1358396998b 0xfe417788729b13) (w 0x363605f84809b17 0x363e32d844d1a89 0x35d26c8c0090fed 0x57c2404d758bc6)) (q (w 0xa3a6c9c3730b7e 0x364c1cb8d47061a 0x1774252866f0c52 0x164c15785af0b62) (w 0x246c475891d107a 0x3e40818d5e9a8f 0x20440ba81730582 0x9d424c4d5f907a))))) (q (q (q (q (w 0x6f26c9c6970d32 0x4cc2d74d9581f2 0x36662c986191b2f 0x366e0a080f902dd) (w 0x10a46aa8c4d1085 0x119c1f584650846 0x366c41e8d571112 0xc2c6c54c4d9022)) (q (w 0x355403b8a6c9b3b 0x361429f87a89b3f 0x2b426c2c7851616 0x18545914da1898a) (w 0x369609a85ae9b47 0x369e32c86531391 0x233a6d4c0f90f9d 0x36ae00880170036))) (q (q (w 0x139a6d6c5e71009 0x23626d7c077091e 0x36c655e8011002e 0x36ce053808901bd) (w 0x34326dac4771349 0x2fc02f4d0d80fa 0x113423b4db780fa 0x36ee10f89829b73)) (q (w 0x7846dec44108ed 0x42c24b80289b7f 0x5ca6e0c27500da 0x24f26e1c0650286) (w 0x92449c4dc5847a 0x97c34c89d69b8f 0x35260a48d489b93 0x372e4c584cb1329)))) (q (q (q (w 0x5bc240813d1649 0x16b407b8121026a 0x57c5924dcd8b5e 0x37462f486749b9f) (w 0x374e37b87991571 0x132c6eac7651561 0x14f401a84b29baf 0x376609981df0b66)) (q (w 0x376e2c98d971309 0xb0c34e806d0931 0x377e32c85c29bbb 0x29521f1c3e30f35) (w 0x27226f0cdb31a1a 0x36843028de38c2e 0x379609985930b5e 0x379e0ae815f14a9))) (q (q (w 0x24f446f858f1b65 0x37a64d18d5902be 0x346a6f5c47d0b45 0x57c68dc05f0156) (w 0x2364224807d017e 0x25542c78db31aa6 0x356420b89eb157a 0x1d8c58589bd1bdb)) (q (w 0x84c10387030686 0x233a6f7c4170452 0x163c6d98d591a1a 0x37bc6f8c93f134a) (w 0x84c11582070686 0x1da46dd4def8452 0x1f026f7cdef1be7 0x5cc15f8261008e)))))) (q (q (q (q (q (w 0x1c408580fd0d2a 0x22d42b985a50b46 0x152c38588fd1206 0x37ac33a866f0a4e) (w 0x36cc68688d09beb 0x26ec4a98d590b1e 0x8a46f78df7933a 0x37d4103821f0426)) (q (w 0x20f44088343060e 0x23ac4898b13123a 0x37be26d87791236 0x112403e80bf1a35) (w 0x163c6d98d5311be 0x37a449e8a1b1386 0x37b268dcd59082e 0x2c2a6a9c4171b72))) (q (q (w 0x26f45668de98e2a 0x354c6da89b71342 0x84c11582070ec6 0x81c6f884170452) (w 0x354e11482130456 0x37ca6dac7230e9d 0xbac1a94d539aa6 0x37146e342e585ca)) (q (w 0x21046bb8d791b7a 0x230c42a8d6d05ca 0x105c1a185731172 0x1da46df42e588ae) (w 0x2ef26dfc4170466 0x268c6bc8dc78286 0x2b346a24ded9432 0x26f46f8cb0b0e2a)))) (q (q (q (w 0x37b40a289b71342 0x5cc07e87631b7e 0xd0c172807102ea 0x246c475891d1022) (w 0x18a424b84950ef2 0x2862172c4170a96 0x22ec46188451ada 0xe6224bc91d1022)) (q (w 0x11c15f4dbf877a 0x20f4408806502e6 0x36fc13586989bdb 0xb942d280f71bf3) (w 0x37ac1578167082e 0x23c46e484db1626 0x19bc4898def0faa 0x23ac1a18d530cea))) (q (q (w 0x267a6fdc7791236 0x35e42208d651a8a 0x230c24b8d6d1aee 0x244c589891d1022) (w 0x260a24bc91b11d6 0x265c6bb850b1ada 0x37f46f8899e9bfb 0x5d4083897f1332)) (q (w 0x102c24b857300e2 0x246c475891d1022 0x261224bc54b0c52 0x1c41a78175020e) (w 0x35b46b289829bfb 0x125c6fe85731186 0x19d4337854b1bf6 0x247440883431aa6))))) (q (q (q (q (w 0x2c4c6f5891b11d6 0x12544788dc909b6 0x1de44898def0faa 0x84c1148df69aa7) (w 0x287a6fbc207043e 0x37f64618dfb9ada 0x2ae46bb8dfb0a15 0x37fe1198db89bf7)) (q (w 0x2b0c50f81451376 0x15cc03881731bf6 0x37ee2a584091bfa 0x28e41a78dfd0ae5) (w 0x152c6b2899d1bf6 0x354c6fb86750cde 0x37bc6e487d5092a 0x2474408834309b6))) (q (q (w 0x37ac48d88eb11e2 0x354e3bc89131626 0x26a26f7c7691419 0x1f542478a451b1e) (w 0x84c3bc89130ec6 0x37ec5ed87d49bf7 0x37ee11587791226 0x2c4c6fd8d310b45)) (q (w 0x1c2a6fdc7791226 0x149c6fec84111fa 0xb92700c6f7060e 0x23c46e487d5091e) (w 0x19d44898b131bd6 0x1de448d88eb0cde 0x35dc52285a285cb 0x37ac3818e011616)))) (q (q (q (w 0x291633a866f0a96 0xb942478495092d 0x102c5228dc90faa 0x244c5898deb11e2) (w 0x246c475866f0cea 0x2fd46fa42e58ef2 0x35b460c4497860e 0x2f6c1a785731186)) (q (w 0x19bc2a5849505ca 0x37ac4788dc90cea 0x23ac24b87d5091e 0x204441e8b131236) (w 0x34c43bc8913123a 0x244c6a98dfb0faa 0x1b415f42e58ef2 0x291637b8dfc892f))) (q (q (w 0x26aa68dcd1b1345 0x1da468d4d539b32 0x84c1038df31a37 0x112423b4df58452) (w 0x18646ed4dfb8e2a 0x8ac10f8a2918a6 0x31aa6facdf71bea 0x366423b8a0f089a)) (q (w 0xd0c6f9840b1aa6 0x37626a9c213040e 0x314c2c98619082e 0x8ac1038d531452) (w 0x36661838a449aa7 0x37f61a987cb1099 0x287a700c0270d39 0x37d46a98e038ed2))))))) (q (q (q (q (q (q (w 0x22e26a9c2e50686 0x364a6fac5731082 0x38162b988bb111e 0x1c2a703c4cb0b79) (w 0x22bc7028e09860e 0x136c2a585731176 0x1a5a705c91311e2 0x382c2918e0d8a4e)) (q (w 0x382e3bc891311e2 0x1334262801b0901 0x16bc2d885c30c06 0x270c2c98af11b46) (w 0x2252707ca0f1436 0x11f401384990fa6 0x4f43b48e0e9c23 0x1c40ba817301ee))) (q (q (w 0x18a448e88111c16 0x246c47586750cde 0x1cac5dc4e0b8ef2 0x5d2707ca171442) (w 0xb947054e13804e 0x270c6f842e59aa6 0x18a46f8ca211436 0x11f460b4e0b8816)) (q (w 0x1da47054e1588fe 0x246c475866f0ec6 0x1a5460b4e0b8ef2 0x1ff40a88ded0092) (w 0x1c2c52288fd0c5e 0x246c4548e15060e 0x1dc0b9817501c6 0x237270bc91d1022)))) (q (q (q (w 0xf646fc4e199432 0x59c70c81e508c6 0x54424988029bf3 0x244c4788ded0d3a) (w 0x38c48d88a91c2a 0x204403b817302ea 0x35145104803923a 0x1bf419d8bc09c33)) (q (w 0x108470c4e1b84ca 0x9ac6df83d908c6 0x281c6fc862f1006 0x5cc07b8e171b92) (w 0x1dc2b68e1502ea 0x22241578167141a 0x244c478891d1022 0x18a43bc891b1152))) (q (q (w 0x382c3b487630a96 0x354c33a866f05ca 0xb963bc891b11d6 0x380a401cdc711b9) (w 0x215428542e585ca 0x10246de485586a6 0x81c6dd8a071aa7 0xe7a6dec2130456)) (q (w 0x36f26e3c3250646 0xd0c6fcc7630ed2 0x385e13a82be9c17 0xafa70cc6f70f2d) (w 0x15ca70ec26104be 0x22d43cb870517ea 0x387e2a5835310a6 0x1c1c710c3030f3d))))) (q (q (q (q (w 0x123c45985729c47 0x35941fb85a310e6 0x19d42a58ad50f36 0x244c589891b11d6) (w 0x12543ea4e258ef2 0x387c1748e24892b 0x19d456a8e231626 0x244c24a891b11d6)) (q (w 0x123c3ea4e1f8ef2 0x123c45a85729c4b 0x1e6c1ef85a3108e 0x1e6a713c54b1c32) (w 0x389c33a4e2987be 0x1cac36e874c9c4f 0x130439486af13b6 0x272c45c888b115a))) (q (q (w 0x387438180770ae6 0x98400389e91b92 0xd0c70f83451c4e 0x23c4589891d107a) (w 0x2b54711891111f6 0x23ac33a854b0aca 0x1de448984951236 0x37b43b48d5c800f)) (q (w 0x1e5c6bc85a30d2a 0x38746e080fd1006 0x1c4067817502e6 0x24646f58495000e) (w 0x2c4c48e883d1022 0x152c4898ad51c32 0x1de448d88eb0cea 0x43b48150800f)))) (q (q (q (w 0x38c08a862f019f 0x38540ba8173108a 0x1e5c382857300ee 0xf8c3fa87fd116a) (w 0x37f4427884d10a6 0x22a448e881106a6 0x244c56a8e231c32 0x246c47586750a96)) (q (w 0x322c50744c18ef2 0x20440b9813d0e53 0x36541fb47f5923a 0x1f8c43887c50142) (w 0x1b403285731176 0x1da43fa47e380ee 0x1e6c2e587e30feb 0x2474410837711ba))) (q (q (w 0x1de44898ad51c32 0x36e23fec54b0c52 0x269c612888b847a 0x2944511894114b6) (w 0x30023fec7fd138e 0xafc09f814304ea 0x22e42b9807702e6 0x1d3a48cc8411162)) (q (w 0x293438189c78e56 0x11f452d86af0d2e 0x23ec48988f108fe 0x18bc48c49119222) (w 0x247441e88110ffa 0x152c4898ad51c32 0x23ac33a85651222 0x1e5a3fec7791236)))))) (q (q (q (q (q (w 0xc8c3fe49198e0a 0x130419082e90652 0x2464711834306ee 0x1de44898ad51c16) (w 0x126444988528653 0x387434d835300ee 0xca4002825f05ce 0x2464711891d107a)) (q (w 0x1de448988f115aa 0xfbc067811485cf 0x2014071862f0f36 0x1dc70a817502e6) (w 0x1fe43e888b50ae6 0x22a448e8811108e 0x19d448c854b1c32 0x2b54714891b11d6))) (q (q (w 0x15ca067c7791226 0x1dc24c8329997e 0x1412f8e1d0d36 0xddc1738345019e) (w 0x152c711891d107a 0x23ac70586751232 0x244c4788ad51236 0x364408a40058ef2)) (q (w 0x26346ff8a8285cf 0x28a2260cc8b1356 0x13023e8c34f1916 0x2b541f1879b07b2) (w 0x4f431487791226 0x30040a487288983 0x14243cd83f70206 0x210c45f886f0c7a)))) (q (q (q (w 0xddc26088470f96 0x1de44898ad51c32 0x1306071813d0c52 0x387440182750d35) (w 0x5140a18e111412 0x38c3e884c10c5e 0x5d40b98e1d027a 0x1c41a78571068e)) (q (w 0x1d8c0038919000a 0x18a470586750a96 0x20f4408834306ee 0x246c47588f1123a) (w 0x2b541728e231c32 0x28ea002c7791226 0x36fa003c9a50cb6 0x37e433742e584d6))) (q (q (w 0x1de448d88eb000a 0x383c50f40058686 0x1b408581748983 0x1ff60368e128fa3) (w 0x5d40b980e30fa5 0x2672429c2b904ea 0x24724e5c40b0812 0x196c4dd4a519022)) (q (w 0x36462918498997f 0x1d4265fccbf1585 0x6740f64d958e56 0x37e613a8e009b73) (w 0x24143e08853092d 0x159c458449791fa 0x5cc09f87c49c03 0x370c4294e0f9b86))))) (q (q (q (q (w 0x7bc2a780ba90a7 0x21441a982e3087a 0x10f2428c8790fda 0x213443d835305c6) (w 0x153c05d87e90f9a 0x300407281eb03d2 0x5cc0b7806d10a2 0x14042b940bb9b86)) (q (w 0x6c46f443d8a0a 0x195c3e6c011002e 0x2c2c6f885cf0a7e 0x288450d840b15f6) (w 0x2912428ca1f140e 0x289434c82e30a5e 0x14ac297869c90f3 0x3f407c85f8944b))) (q (q (w 0x212c60088d7148b 0x168434b48d79162 0x37ec3d64df19b26 0xe5c3ac87a89bf7) (w 0x36662978d989c27 0x45270fc8491209 0x13022f1c5df0bc6 0x225c31e4e238eca)) (q (w 0xb9c08a81430fe6 0x172427e85e70bde 0x168470844fd81c6 0x376e6ed8a288fe7) (w 0x3846192832703dd 0x1ef2528ca510ef1 0x1da44284e278e56 0x224446a85f89c57)))) (q (q (q (w 0x16843f9849901f2 0x23563b18e2a8fe7 0x1b74716c4cb0d69 0x18a47114e2f8e56) (w 0x37c2718c7631c47 0x22ec44788af1c12 0x164c2d9488f8ae6 0x38ce32d89a29be3)) (q (w 0x1d9471aca210982 0x38e650c850a9c6f 0x214c00487f70bc6 0x9d41bb8e371b86) (w 0xae40b9817501c6 0x8ac3bc891d1022 0x118c1e181ec8bc7 0x370c6008843084a))) (q (q (w 0x141c2a78e370fef 0x1471886730bc6 0x22241a583450ec6 0x9d448d88eb104e) (w 0xae40b9817501c6 0x8ac3bc891d1022 0x13f433945e391aa 0x5cc0ba85e30a4a)) (q (w 0x141bb82b904ea 0x2474408822b0ec6 0x23543bc891b11d6 0x178e2e4887889fb) (w 0x23ac2f1888f0ce5 0x244c4788a251236 0x20440b9807702de 0x2912429c779123a))))))))) (q (q (q (q (q (q (q (q (w 0x38244818497116e 0x214c28287f30d3a 0x5bc03b806d056a 0x37b441e881102e6) (w 0x244c4788a25123a 0x382434c42b58ef2 0x28942b988bb115e 0x1fce3b282a0892f)) (q (w 0x5d407187c5105a 0x125c3394853857e 0x163c27a44978bc6 0x2acc4aa86dd0996) (w 0x1fdc6ae45e394e2 0x21e409f8e3490f3 0x388c339854f0eca 0x214c03b84970a0e))) (q (q (w 0x20f440888890696 0x37b448d88eb104e 0x1de448988f1123a 0x8ac1a78345056a) (w 0x125e3fe869a856b 0x1d8c00284fd056a 0x23c448e88110456 0x1da446a87791226)) (q (w 0x1e1438187a4856b 0x27944f48dc909fb 0x296c27e869690a7 0x214c15a847d14ae) (w 0x1d8c3bc891311e2 0x139215ac0050bba 0x1c1c34e44fd80ee 0x213444683530932)))) (q (q (q (w 0x214e37b86988933 0xc0e38383030f31 0x365a43cc42708c5 0x28fc4c3888f8b26) (w 0x164c0998ce691ab 0x273c4be869b13cb 0x38cc510497d84be 0x50c673c729148b)) (q (w 0x4f407182e70292 0xddc705817302ea 0x25f43b1891d1022 0x1de446a891311e2) (w 0xae42ee85e90be2 0x38c17342b984ea 0x153e2a786729b2f 0x357428586390fee))) (q (q (w 0x12023fbc22b0fa6 0x223c4bd4dc98076 0x4fc6734e099356 0x22242f085ed0fee) (w 0x235447588271022 0x17a42f8897d1236 0x244c47888530bba 0x1de448e822b1bda)) (q (w 0x1dc0ba47f7827a 0x204424b87f699cf 0x2474115891311e2 0x2d1c50747f78ef2) (w 0xf7c21284629c17 0x5bc07b8e0a9c47 0x17a440887f71c63 0x1de448e822b0bba))))) (q (q (q (q (w 0xe6c3ca84628fef 0xd2c3b487f69c67 0xad415c8763068a 0x354c4c147f7800a) (w 0x36e26e2ce091b8a 0x18e41748325064e 0x1f0440a850b0932 0x371409f80090fa6)) (q (w 0x365c0ba80771bb6 0x214c4be834306ee 0x125c1734db9892e 0x36e4038817501c6) (w 0x19ca24bc97d06ee 0x126442086390176 0x1c4036807710a6 0xc9c0f340bb82e6))) (q (q (w 0x39405d81e7864a 0x1c46ed82e71b8a 0x125c0b9816f00da 0xd0c1bb8dbd1bda) (w 0x2ee4be88271022 0x2ea193c57109cd 0x1d8c15c87f70ed2 0x246c47888eb11aa)) (q (w 0x17c43bc891d1226 0xad42f485ed0bc2 0x2aa2002c0050bba 0x48443e40bb8ec6) (w 0x170457885af099a 0x3dc2d742b58b26 0x285215cc59302de 0x36240ba44978ed2)))) (q (q (q (w 0x126640880651bda 0x125a3fbc06518d1 0x3f42d24005800a 0x6c00b887c92fb) (w 0xc1c7104c698022 0x18dc0f284429b13 0x19cc2b38d929b73 0x1f6c44688771b72)) (q (w 0x244c47888050f96 0x20f46ab891b11d6 0x222423384650782 0x1efa446c779123a) (w 0x196c3944d938e56 0x2a0c0998dbe9b73 0x38246dc8dbd933e 0x10bc19582bd04d6))) (q (q (w 0x59c09e888d0862 0xf6441e8457055e 0x2474444846508ce 0xfb44088e310ef2) (w 0x1de448e888908ce 0x265c4f28696911b 0x17c43ca888d14f6 0x23c42ee85ed0bc2)) (q (w 0x247444484671226 0x37b43f9488d8ef2 0x1f6c418826f057a 0x20f46ab887710f6) (w 0x1fcc3b184428fe7 0x222423284670782 0x22523f9c779123a 0x20c66ee82a11066)))))) (q (q (q (q (q (w 0x20ce13a806d0585 0x17742f888d51119 0xfe407c8d7a90ef 0x1f2c423886f0f9e) (w 0x1d9403b8830911b 0xc2c15e82c3144a 0x1fcc6e1888d04de 0x355c48988f11022)) (q (w 0x222423384650782 0x1de448e883d1066 0x164c24485ac8fe7 0x20c637b8a7b0d2e) (w 0x38da446c5931641 0x22242328431085e 0x1c2a4cbc779123a 0x235434b83eb1c3e))) (q (q (w 0x265c3f9847d09fe 0x17741bb88771062 0x20f46ab891311e2 0x222423384650782) (w 0x1fce3b48779123a 0x362c137830b0d31 0xf046ab891311e2 0x17a43bc891d107a)) (q (w 0x20c61bb8a190bd6 0x375c2c786dd09e9 0x2bec53789531562 0x3f42d384890bc6) (w 0x1dc03280710f82 0x35843b2886f00c2 0xb84218842f07f2 0x17741bb8a091062)))) (q (q (q (w 0xf646ab89131626 0x222423384650782 0x1de448e883d1066 0x143f985eb0bd2) (w 0xe6c2d0816e85c3 0x9bc18582bd0d3a 0x3314004887307f2 0xb846b587f7077a)) (q (w 0x20cc3f985e90bd6 0x11946ab83d90782 0x20f458988f108ce 0x247448988891022) (w 0xddc0b384570ef2 0x365a170c005055e 0xb040b98175008e 0x4cc705430b9aae))) (q (q (w 0x17c42f1c983141e 0x203c0b747f38bba 0x21de528816e9063 0xb0a4cbc76310a1) (w 0x28960ba89e598ba 0x265a662c8a91235 0x1aea3f9c2e10fe6 0x2fc46049978e56)) (q (w 0x1da43f94d7b9ab2 0x28e45b28a3a8fe7 0xb0c07b82e496cb 0x1d8c5b242e582ea) (w 0x17ac2f485dd130a 0x11dc19e82fc96cb 0xdb43c4871501ba 0x359c5a487ad0b1e))))) (q (q (q (q (w 0x287c4c18a0d127a 0x1c44e58a1b1386 0x287a6e2c06100ee 0x1a6a6ebc9cb1c26) (w 0x37b641a8ddd91e2 0x375c1358e1f8586 0x37140ba80f70b42 0x145b28a510bba)) (q (w 0x1fcc2f585e905c2 0x168611981b285c3 0xdb41ad893b05f9 0xb863b482e08fe7) (w 0x24ee115821f1bb5 0xdb46d98d7b01b9 0x223c4a28a5f0b1e 0x3740908d8c96cb))) (q (q (w 0x164c57885af0b5a 0x24dc4c6858f06da 0x2d965b2898b12fe 0x363603080771c12) (w 0x297c03e80891181 0x37164478d59128a 0x164c2d781210039 0x24dc4c6808900fa)) (q (w 0x38245b28dc51316 0x164c09985b28113 0x37163b48a0e96cb 0x224273848916ca) (w 0x37cc3bc891b1152 0x8a4334893b1b1a 0x1774103821f0426 0x34dc6df408985c2)))) (q (q (q (w 0x37419783109277 0x57c03e858f00be 0x24ec09788cf017e 0x28e45138d59082e) (w 0x271451a89a5127e 0x8ac103816718a6 0x37ea02fc2290426 0x29ac4a189a906da)) (q (w 0x37da4a1ca6f139a 0x29ae114895306da 0x1c543c487f31a35 0x250c3d68b490df6) (w 0x29ac6f982071396 0x8a410f89cb1286 0x17c37dc2070426 0x22a404485e91b5e))) (q (q (w 0xb8433487791236 0x2512044c2af0bba 0x98c6e442e1911e 0x382421585e28cd3) (w 0x222423282e10462 0x204446a830b00e2 0x1de448e883d1066 0x12023f9c3771bb6)) (q (w 0x16bc2d681211b9e 0x263412d859315e2 0x59c3f9898b12fe 0x23ac33786290cc6) (w 0x80a12dc7791236 0x4f40f28e091af6 0x3dc099812f02de 0x10840b3893b05c2))))))) (q (q (q (q (q (q (w 0x164c6e642e18c52 0xb844c5897f131a 0xc2c314807104b6 0x20cc46a866f07b2) (w 0x20f4475846708ca 0x247448d88891022 0xabc1bb8ddb0ef2 0x1de212dc089000a)) (q (w 0x1fce23382e196da 0x2474408883d0615 0xf643f98a230ef2 0x387c13582751b7e) (w 0x59c0998b650912 0xc2a46ac2af06ee 0x204441e89439066 0x28fc4e5c779123a))) (q (q (w 0x23544c389ca94d7 0xddc12d807714d6 0x4f4645425b800a 0x18a45a380f702de) (w 0x246c40888eb0cde 0x170a46ac779123a 0x313450749cb8c52 0x29ec5148779123a)) (q (w 0x357a535c8d5147e 0x38543378d5503ca 0x23ac23281731aae 0x2224408883d1152) (w 0x1dc3bc891d1236 0x204441e82e496db 0x702172c2af02ce 0x142c3f285cb0142)))) (q (q (q (w 0x159c2b88c010fa6 0x11c071826f0ada 0xb0c16086750cde 0x23ac0b981751066) (w 0x246c408883d1042 0x346e03b8779123a 0x96a69bca351b55 0x96e044800514d6)) (q (w 0x1ca22f1c7690bc5 0x4f431487c50282 0xb041fa8d708e53 0x22f42b980710f36) (w 0x20443fb8d9b1802 0x19bc2a5891d107a 0xf8c48d88eb0cea 0x29ae3bc891315aa))) (q (q (w 0x28fc4e78919141e 0x20cc4898ad514f6 0x35c63bc891d107a 0x102c57d87631505) (w 0x235646a8d711502 0x138c6b8c4b90b89 0x4f43148df10912 0x5d40b9866f01ee)) (q (w 0x246c40888a911d6 0x164c03b8779123a 0x22412d85e311aa 0x1d7c2df4d7b800a) (w 0x4f41358629072e 0x5cc161866f01ee 0x204441e88eb02ea 0x346c48e891b07b2))))) (q (q (q (q (w 0x28fc53d80770ef2 0x178c46a8d7b139e 0x96e12d8089000a 0x15cc07e8c011179) (w 0x37ac03280710b4a 0x273e60882e491ab 0x1f4456a849511aa 0x244c589891d1022)) (q (w 0x1f526bdc54b0ef2 0x105c51c4d8d8a46 0xb941ec87f3130a 0x358c40887d111aa) (w 0x19bc2a58d7b1b1a 0x246c58988eb0cea 0x1de46b7891d1226 0x4f425c89ca9ac7))) (q (q (w 0x23ac0b984e30cde 0x1dc24788111152 0x1de46b1891d1236 0x96c4e5c089000a) (w 0x168c34a87969ac7 0x1f4446a8d7b8586 0x2f40694d9b8a96 0xa5c05285731b57)) (q (w 0x1f943f688bd028a 0x3dc0838c011bae 0x25f4135826f008e 0x5cc16182c102ea) (w 0x366c46a8deb0fa2 0x19d43378d8d0a96 0x2c4c56a88eb0fa2 0x246c408883d0fe2)))) (q (q (q (w 0x1de46b7891d1226 0x26ec65f8b0e8fcb 0x143f247ed9586 0x1f966b1825b0112) (w 0x123c3bc87d51225 0x22412d87e5117b 0x178e10f85e284b7 0x36ec6a9836d1279)) (q (w 0x8a410982070ed2 0x178e2f1825a8fcb 0x5c4467813d1b6d 0x358e6ac80f7025e) (w 0x1e7a0b4c1690b49 0x36fc1ec87d50d2a 0xb0413582951ac6 0x2c4c56a81690586))) (q (q (w 0x24744898811107a 0x59c513805f0ef2 0x84c4d28c53055e 0x22f4114822b127e) (w 0x20f40b48d7a80bf 0x244c56a8b13123a 0xdb44aa41698ef2 0x17c0b486fa9ac7)) (q (w 0x1412d85e3117a 0x36e44d5405f8112 0x3dc6df41699916 0x36f40b4813d02de) (w 0x10a419582bd04d6 0xf641f687db0862 0x59c3f984651c52 0x355c4088889055e)))))) (q (q (q (q (q (w 0x19bc314891d107a 0x2b5470c891b11d6 0x351a0b4c7791226 0x1e6c118813307b2) (w 0x289c49f89a5130a 0x140b48a29138a 0x24642b988bb0aca 0x19bc2a5891315aa)) (q (w 0x1de448d88eb0cea 0xfbc3f941698112 0xfd42e587e284b7 0x96c511879b108a) (w 0x20841bb816907c6 0x1448e883d1aae 0x1c42b988bb1c32 0x152c4898ad51232))) (q (q (w 0x246c47586750cde 0x11920b4c0890ef2 0x288c067825b885e 0x18bc70288410e0e) (w 0x1c42b988b902d2 0x20f46ab888906ee 0x19bc2a58005123a 0x23ac33a89191c32)) (q (w 0x244c4788ad51236 0x2472067c0890ef2 0x1de44898ad5139e 0x5a403b80ce82d3) (w 0xca2067c089000a 0x36720b4cd910a46 0xaf4429869d0656 0x20f46ab891311e2)))) (q (q (q (w 0x362a194c3c1123a 0x15cc31e85030862 0x21cc44b88b3087a 0xca413783f910de) (w 0x152c48e883d1aae 0x1f9c46143298782 0x28629480a10ae6 0x22cc00484ff0ae5)) (q (w 0x39c2e5819f102a 0x3dc0b780a1037a 0xfac34d826b1b7e 0x19403881690652) (w 0x11941ec83c105ca 0xabc1bb81670fe6 0x23c441088111112 0x20f44198d571226))) (q (q (w 0x19d4337854b123a 0x263bc891b11d6 0x170c0ae815f0a29 0x180c69b8af1098a) (w 0x269451c85930c2a 0x2451489c5144e 0x246c475866f0c52 0x9ac34d40098ef2)) (q (w 0x1c407b81691b7e 0xf640f282e502de 0xabc0b387f308ca 0x20cc48988f11112) (w 0x2474408854b107a 0x1da450341bd8ef2 0x1400481bd0653 0x23ac337867500be))))) (q (q (q (q (w 0x33c04487791236 0x2db45198d1a8013 0x3854172830b07b2 0x2241bb800900ee) (w 0x355c48d88a91022 0x1de448e883d1066 0x359c6a94009800a 0x18b41cf89831ab6)) (q (w 0x282202fc8450e52 0xf0402f80cf8ed2 0x9bc15983f7077e 0x355c43483771bba) (w 0x115c48e883d1066 0x1de44898ad51c32 0x17e438807100ca 0x29ac21c85090c79))) (q (q (w 0x152c48e883d1aae 0x246c47586750cde 0x1de44898ad51c32 0x28246ba8844837b) (w 0xf8c3ed81bd087e 0x386448e883d1aae 0x19d42a5879b07ea 0x2b5448d88eb0cde)) (q (w 0x28220dec7791226 0x1c946ba88410ede 0xacc3b281bd065a 0xf8c1fa87db1bba) (w 0x22b405c879b00be 0x22e443a87e9112e 0x1c40b485731176 0x20cc6ab891500ca)))) (q (q (q (w 0x19bc2a5891d107a 0x19d448c8e1908ae 0x244c56a891b11d6 0x322c51f405f8ef2) (w 0x5cc09e83770616 0x1f6c14b8a088173 0xa5c6d541bd8f8a 0x1ffc45d81510ae6)) (q (w 0x1e6c0dd81bd0fd6 0x38c13780b907c6 0x5d416182c1008e 0x1fc4408805f02e6) (w 0x247441e88331aae 0x3864337854b0c52 0x246c47586751232 0x17e3bc891315aa))) (q (q (w 0xdb41598db51221 0x1c0c42289410d36 0x5a42b98e051176 0x159448988f100e2) (w 0x51450488028173 0x18bc05c8173027e 0x386448c805f0c76 0x355c4898ad51022)) (q (w 0x152c48e883d1066 0x246c47586750cde 0x18b4715405f8ef2 0x152c2b988bb108a) (w 0x1bdc34b40b99c1a 0x54422b80b882a3 0x20cc2a5807102d2 0x247441e891311e2)))))))) (q (q (q (q (q (q (q (w 0x22bc38540b98ef2 0x1a6c2b9826f1176 0x5a405c84ff0d2e 0x20cc48988f100e2) (w 0x152c3bc891d107a 0x2e43fa87788173 0x19d4337805f0c52 0x17e3bc891b11d6)) (q (w 0x22a470a87691abd 0x20f403b891b1aae 0x38e205cc779123a 0x1f4c05c862f028a) (w 0xb04185804701c6 0x38542b6817302ea 0x152c004805f00ee 0x355c41986750cde))) (q (q (w 0x204441e88a911d6 0xddc3bc891d1236 0x188a004c089000a 0x2ee202fc5b10a72) (w 0x10546f440b98e62 0x6ee4e5800882d3 0x34a0dec45710a1 0x9bc14b80bd014a)) (q (w 0xb0c1608145020e 0x1f84038817302ea 0x1f143e085730fd6 0x35b43fb8d6b1186) (w 0x23546b040a58fa2 0x366c05281bd0c76 0x19d43378d8d0a96 0x2b5447587d11bd6)))) (q (q (q (w 0x204441e87f11626 0x35bc48e89131236 0x2240028779117a 0xca2002c1bb0012) (w 0xbec17e40098456 0x2961b3835d0113 0x12004c0090009 0x36a002c0090fca)) (q (w 0x19642bf81fd0392 0x260af80bf002e 0x2f6061857f01b5 0x15fc39684d10ac5) (w 0x12069c6590186 0x4f415a40058ec6 0x6c24141bb8572 0x7262938796837b))) (q (q (w 0x8cc696836508ed 0x35f45de41fd889a 0xace3e88d791b86 0xae643589030e11) (w 0xb96261889b1161 0x163c6d98d0d10f9 0x160028496865b 0x13c339856509f1)) (q (w 0x3a424088e90c52 0x1f2457885af0b7a 0x164c0dd82b50b5a 0x35f443041bb93b2) (w 0x204471187d11b86 0xad61a583451112 0x38a40e4854b1009 0x24b433a866f1af2))))) (q (q (q (q (w 0xd2c1a282b511de 0xaa42e242b58bd2 0xd0c6ca43c18f7e 0xd3c4a5858f0176) (w 0x1b2454f8a2f07c7 0xfd636786bf1242 0x35f421783ed10c1 0x119c71187d11b86)) (q (w 0x23bc444881108ca 0x2f021fbc5e90cde 0x2a9c57d8917066e 0x18a432d89b107ee) (w 0x1ad43aa875b0782 0x276415789970e56 0x29244eb8aa11546 0x6ec53b83f50176))) (q (q (w 0x1b2454f84cb0d7e 0x143678a2f1242 0xfd656381728377 0x1704314813d0cde) (w 0xf8a20ac5930b7a 0x1b3c3648a9f0d7e 0x163c4a543e39242 0x1054030807109f2)) (q (w 0x119421087b8882b 0x18a433788ef1112 0x1ad43aa875b0782 0x2ec15789970e56) (w 0x28bc0dd85dd07c6 0x1b2454f84cb0d7e 0x6ee00289210d9e 0xf043288017179d)))) (q (q (q (w 0x1d543ad857905e2 0x1ad43a88c95180e 0x132c4cb872b1612 0x1d5456687b88783) (w 0x1cac1e086b506ca 0x276415780bb0996 0x325430e43c19546 0x2b342e7836502d2)) (q (w 0x1ad43aa87b90f6e 0x177420a80bb0e56 0x1afc33181bb0782 0x2a7c2658aa313b2) (w 0x1449086cf0d92 0x35641b6832c8177 0x264c51789b11296 0x87c11582130452))) (q (q (w 0x248436780bb040e 0x1d8c5494005800a 0x6ee3b28a888177 0x2f02196c72b0d6d) (w 0xf0657d8bb90e66 0x211a1f1c3df10f1 0x284220ac3450696 0x1600284398ed2)) (q (w 0x6c008801711b5 0x2b34696443d951a 0x19cc5d984e6887f 0x1f2441b8942892f) (w 0x1c9a27fc4671106 0x3782281c7b10ed6 0x26e46ac85098462 0x163c6f28a7f056a)))))) (q (q (q (q (q (w 0xd0c5298ab513c2 0x4522f1c34f12a2 0x5cc0ba87fd01c6 0x29b403b8daf1846) (w 0x20441bb81b50bc6 0x1fe447488a511de 0x239c56a8e29082a 0x1bee4f08ab50cea)) (q (w 0x266c385c3ef0f35 0x19d44738ad50df6 0x38a45808e228df7 0x1052392c80511ba) (w 0x78c1e2863d117e 0x222441084630382 0x1c14294879f125a 0x7061f7854b0a02))) (q (q (w 0x11941f6842f0e49 0xacc3e4888308ce 0x38a43ed41e391ba 0x15cc4f888bb124e) (w 0x1c9e036807111aa 0x1ad2221c87b0885 0x132c39585c50eb6 0x35740b947298dba)) (q (w 0x1f8663384668f83 0xf8a2e6c1990b99 0xb021f1ce291602 0x28723f1c4651742) (w 0x38cc15f47e5800a 0x5d46cb82751bf2 0x20f447887f702e6 0x22ac45188891022)))) (q (q (q (w 0x29b4244807709ce 0x29fc4cd8de516ca 0x17742f485f10cca 0x1fa652989e106ee) (w 0xf1a3f5c3ef15ad 0x1e6c3ed892d0846 0x1c942b985cb1176 0x1fac33a854b0382)) (q (w 0x29b42f1899b07de 0x2a3c5298ab513c2 0xd2c1a2834f1582 0x210c70b8c008383) (w 0x5cc21181410736 0x204441e84630fee 0x1fc63cd892d1112 0x246998c3b01bd))) (q (q (w 0x4cc49d8dbf0c2e 0x20243e340098462 0x34fc3ea810b01fa 0x243e3ca7f091e) (w 0xf7c1f788431336 0x18bc4dc87f107b2 0x152c2b687250b8e 0x136c03b86fb0aca)) (q (w 0xd141a589510382 0x2ad44f08343069e 0x59c1578a53156e 0x28dc3f28ac10fd2) (w 0x7060028aa5151e 0x211c53f8d6b0f9d 0x38a421483ed1bca 0x119c3fb88331336))))) (q (q (q (q (w 0x20f46268ad508ca 0x23bc47388891022 0x1fd65298ab513c2 0x35b421588e30c79) (w 0x1254440880908ca 0x125633a854b03c6 0x300413589e50fed 0x3dc07e810b0732)) (q (w 0x18f642187271a86 0x2b543e488371b35 0x119444088831626 0x1254280863d0852) (w 0xfb44cd8de514fe 0x1f841ec83df07de 0x29b43fa86750a96 0x1fa45298ab513c2))) (q (q (w 0xc2a24aca8f1582 0x123c408883d189a 0x19d461188ef0926 0x10a43f1430b80ee) (w 0x294004463d852e 0x171c31789b90f8e 0x266c31e88430e4a 0xf641ef83ef07da)) (q (w 0x15b42b887e112a2 0x1dc18585650a96 0x1fa40e0849509b6 0x2ad44f089e306ee) (w 0x2a945478a53156e 0xabc3f283bd146e 0x260028ac102ce 0x5cc0a281410335)))) (q (q (q (w 0x21fc441883f0f92 0x2961ef842308c6 0x18f427f83ed108d 0x142c40c80a5082a) (w 0x1dc24b856710d6 0x37946f88a6d0912 0x178453f899b0266 0x17742f485f10bda)) (q (w 0x294c55a89e106ee 0x5140a085cc814b 0x1dc2b3817310d6 0x205c4cd85e314da) (w 0x1bec20a87eb1232 0x20445298ab513c2 0x239c56a8e2911de 0x11920e0c0a50cde))) (q (q (w 0x22240e087f51b3e 0x24052866f11de 0x28dc5478aa51582 0x1f943b787e5000a) (w 0x29fc447899a8013 0x2962ee85e90be2 0xaa40e0c7550f7d 0x1cac4cb87290d6a)) (q (w 0x21a41cf42a98996 0x26e4477842b028a 0xa54314865b0cde 0x34e426589970552) (w 0x2abc53680a5143a 0x2435f86c50da2 0x28dc5528a8f055e 0x30f468c4009800a))))))) (q (q (q (q (q (w 0x29657883730242 0x27242c1849f09e5 0x16f42e08651009e 0x125626685931b42) (w 0x171227fc88908c5 0x2ed433a45c78b26 0x178e3b58aae8b9b 0x12640ba87d111ad)) (q (w 0x109c28146fb9022 0x140e42288051212 0x1e92044cbc10111 0x2724389874f0a66) (w 0x1ee432886570662 0x5a404487331772 0x2afc55b89e30f0a 0x1f2444184628113))) (q (q (w 0x1c9e07b8c428e4b 0x34e23e3c48f14fd 0x59c3f283bd0112 0x140048a8f055e) (w 0x22640581748013 0x1f8623287ef0f61 0x1f9630d86071391 0x1fa66f38da70b85)) (q (w 0x31023f5c81102e5 0x12244dc84e7028a 0x266c2048b651bfe 0x1fbe2ee85f10cca) (w 0x19d42b8856d10a9 0x218c4748d891b8e 0x202440387c915aa 0x514317863902e6)))) (q (q (q (w 0x1fe63b98aae8feb 0x11343de87fd8e56 0x2ad43fa89b90fff 0x29b403b845714a6) (w 0x1b443f787f58c52 0x28745368077154a 0x1fd23f7c3431582 0x28743f78a7f0bd2)) (q (w 0x271c55747ef9582 0x1e5c14e85650e06 0x20e447482c10cea 0x202440687c915aa) (w 0x123417247f582e6 0x139c272829d0536 0x203441c88a70582 0x514317863902e6))) (q (q (w 0x1fd2172c0770da2 0x26e40a282e50cca 0x1fbc3fe87bd089a 0x2a943688a53156a) (w 0xd9450e8a6d00ee 0x2b045478629087e 0x1400489e3156e 0xb940b48abe85cb)) (q (w 0x2adc4f18629087e 0xb9600280091582 0x1fbe40688a709cd 0x5144a881730ae2) (w 0x376424489b90492 0x164c2048b651bfe 0x17a42f88a7f1336 0x1a623faca6d0bba))))) (q (q (q (w 0x200e47883070602 0x213c0f581971089 0x200c6fe8353086a 0x19b42b885670ada) (w 0x1f2441188e91c22 0x5140b98809100e 0x26e432d87fe832f 0x27841a187f5032e)) (q (w 0x1b4422b8a53156a 0x28745368077154a 0xd6c5668d16832f 0x134435e435386ca) (w 0x1c5c3aa878b1392 0x2adc4f1843f0f6e 0x16b43e384e2886b 0x1ee467b87570972))) (q (w 0x1c5c29d853f159a 0x10d432886571392 0xa742b28aaf0e9e 0x23a4160866d052a) (w 0x20343e48839114e 0x2adc36887fd06a6 0x43593c6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,614087174935532993782779027481),(3,8228216236355917185054),(4,5030602140398645898297601169817625),(8,1053962173398220933),(11,1053962173398220935),(13,1053962173398220947),(14,702641815212294172),(20,128450877253388956818538501),(47,623989487800172860193413234836),(68,1445673074249859080),(80,24483625863555102978187268),(82,527425932757521644618452844691),(92,140204712902863),(93,139652339015766),(94,7637744768021773295756),(103,991299),(105,1040449725315408017),(163,711616573504430103),(168,1603340298196131908),(178,7896021713497137275014),(180,140204712566957),(182,227806659411078104409348145160),(202,17613853160286055090968586459025743899),(203,1563331048143904298586629258743599714226022713678532706329),(212,9224371956933029240979),(221,126458199482454),(222,579421832443704368047410167940),(224,1148548762098712766),(228,1711436584052203597),(241,9718083526868462428523564682446909519446936550994171599650413477410111513),(243,86440004095051986280595478),(254,77077212224099429976891549),(301,11806208967541325561887),(316,10773132750418941878276),(317,10773348927599370608644),(326,810742502202318980),(327,1026915284316102788),(328,1026919682362613892),(329,1026919682631049348),(336,10847144912193109417990),(340,77077581330136385262788776),(341,126455112851590),(342,126455515504774),(345,32156158269903500675845639862292422335080144560153),(346,1393940870750352041390638252023289298980954137),(348,269902968788186869195566759980),(349,10921215611965601529864),(368,21542936680),(370,337597995040380918967343175622860803932185),(371,1703885830509216145507382959587332),(375,14794766160564486242338),(381,8412562077158187901096),(385,1711436584655921197),(389,649855940593132268893185843347361071432785583346337185817),(392,76473192157747075364536482),(403,99135754568056224505536520),(404,12885893184),(406,1148545463832297638),(425,9408911462958999412898),(433,8633945523490613641361),(445,227799103071321209012989624332),(449,11363757328497979400212),(480,77078356106898280281448610),(483,1950092727538901018),(485,9298023808193998979227),(489,124258908332187),(497,4686035995257544859680),(506,1589788262325731336),(507,11419163613188379689935629776353675937587967287321),(522,122105418783587037975224354),(524,9335106447525364908189),(526,1148548761762881695),(538,14112488032196214545904007064931231649999477448776531696680968),(540,14362288214),(542,981902380337037398),(543,9408893441963420123298),(544,869299739899117598),(545,120897230824728158263427102),(548,8633945526239057166495),(554,628940642424295230179183345806),(576,887298196832829572),(577,896305396087570564),(578,950348591616016516),(579,124804368744580),(586,77078171553884201188122744),(587,257520848090832965900827885576),(588,8782748878546405443401636015972359),(589,11953940561512800755716),(590,11953940565911115702276),(600,954875284611965060),(601,1026932878649892996),(602,1026937276696404100),(603,1026937276964839556),(608,999868394831134774),(609,12027736550504854511622),(619,1035941177416278150),(620,1035945575865442438),(638,99135754491495030974652441),(639,1950094376940568608),(641,4259615213975922570278424086425014243451830306),(644,5030552625516973389041000359534712),(645,15053020595190753755202),(647,923326993851793540),(650,932334193106534532),(653,986377388634980484),(655,119860593524899),(679,12986944728737727643663),(720,65893578449967793822720146),(739,999917329072046230),(742,257520848017045989606123896840),(753,136354877923448),(798,257511175245285881634546253832),(820,108312969494662),(838,128658297356515),(857,136904701436071),(893,1459284461164057018032843293014923955947161699116604148982500240334856),(896,1144052860663316666),(900,1639370194458083372),(901,1711436584052072477),(912,1135037413527748780),(914,1265547233580253216),(915,1481766193168850952),(916,9408879931166014644374),(926,1144045712428351662),(958,16711999672),(968,126456656355462),(974,309517654655852345188548050980),(992,3122221395895734342180180285575048573921312772),(993,16912474236),(994,14499438098204019703812),(996,3449113),(997,14352044302795457003554),(998,1053962173398220854),(999,14942159955973048942596),(1000,10330559509787811454981),(1001,15089733908562725355524),(1002,229254349103172),(1003,229252201357332),(1004,563000536661000252),(1005,14499618255385133416482),(1006,3514653),(1007,3547445),(1008,38387453479834795660148768),(1009,257511175503540295367743766536),(1010,9335169515514481582200),(1011,3350797),(1012,74961333834901890245099640),(1013,1950076232515371016),(1014,76171550976138523995766814),(1015,10367538587771379154952),(1016,6277751591327273840317427753998487661145900379651569841545224),(1017,4464580475937112850464),(1018,104913370696866726002865495151918974034558146394075640974018813960),(1019,10330424401798990340103),(1020,136354877866039),(1021,3350805),(1022,1148554260461322295),(1024,3252503),(1026,2150158270771006118241827568320546),(1031,3514649),(1032,3547417),(1035,3318043),(1036,3350811),(1037,3416349),(1038,2531613),(1039,1148549309102653602),(1040,3547421),(1041,3383583),(1042,3514655),(1043,3547423),(1045,3350821),(1047,3252519),(1048,1932061834005889044),(1052,3481897),(1053,250089580302853539526126911513),(1054,3547433),(1056,14352044320389790793794),(1057,14610298719827390726178),(1058,14499618272979467206722),(1059,14905446625006743552034),(1060,15089914065743839068194),(1061,14794766178158820032578),(1064,7932915172505215828022),(1065,1603340298196131876),(1068,17047404670),(1069,3121461),(1073,3383607),(1076,3547447),(1077,14942340130748496445506),(1078,1860038329325281306),(1083,4464580457792821968916),(1092,3547457),(1093,9408708775685859303569),(1094,1040449725718405270),(1095,990910129817165981),(1096,3252549),(1097,3318085),(1102,3318087),(1106,3449161),(1107,3481929),(1108,3514697),(1112,14610298737421724516418),(1114,3318097),(1115,3318109),(1120,954843394345042004),(1122,229254349103124),(1123,13134536684180303421481),(1125,3514709),(1127,864771401797632064),(1128,1134987379439861884),(1132,1143994578694602878),(1134,2555846082063747991168796903096350),(1135,80273342496822),(1136,1035908187637710950),(1141,3514721),(1142,684627416702812184),(1144,3416421),(1145,37782658488106155097006109),(1146,75564874335441879479607453),(1149,3383655),(1151,1008886589873487968),(1155,1139531666702377160),(1157,1387164214124421140),(1158,9408979012006949699732),(1159,1134992872366907445),(1162,3449209),(1163,140204713033918),(1164,1711436584656273485),(1167,1387164214594281513),(1168,1026930674324283433),(1169,229256563753020),(1170,1031441426616492168),(1173,562996686692261908),(1175,2398346974700163596320),(1176,1031448024021803144),(1198,833231906056503320),(1202,68915560935102388437680265),(1214,1531274456545304595),(1216,810733700538114069),(1220,1878056573977665577),(1227,1148545463832068262),(1252,1117012568181407864),(1256,1878060425221546020),(1258,1071984270032773325),(1263,631425591623309979134427627668),(1270,833250051756556328),(1272,3449173),(1278,9187433413538822389784),(1285,1697892797807820832),(1298,257506036793989633953746812936),(1312,9408979010356273168542),(1314,1004420922859765790),(1315,139642339319839),(1317,6789217068525546537093),(1319,1026930674324283446),(1320,18858582120),(1322,1116972980930379896),(1324,123709958095055),(1326,140202833838287),(1378,11806208974138932191261),(1379,2892057),(1380,29319919527889374464344072),(1381,828761848849604741),(1382,9408893426020367302818),(1383,1387155418501259289),(1384,1148536116574019782),(1385,2547993),(1386,3416445),(1387,194072191664188),(1388,7564052382712138514580),(1389,702614874425565238),(1390,140203706269907),(1391,900806791725064255),(1392,544759509646406076895413289100),(1393,74959046136860937992806449),(1394,138003474981012),(1395,77076953969680199019921567),(1396,140204713017564),(1397,1148536116573626521),(1398,3383679),(1399,1013428127551529110),(1400,959382182841196677),(1401,1387141674135953433),(1402,1053947328648847525),(1403,9297884160865784561694),(1404,7121271962204766388360),(1405,140204712886460),(1406,990909030104211609),(1407,9150310206077084893214),(1409,123709958095049),(1410,1121523860832256040),(1411,7674552683927042113669),(1412,1148557007965921461),(1413,140204713017532),(1414,1148536116573626518),(1415,1148555358832697503),(1416,140204511649982),(1417,3416405),(1418,2892117),(1419,8707894651363880632489),(1420,2892097),(1421,2398355985748044578848),(1422,11400380605617169367072),(1423,30527332484806378459922440),(1424,1040449725517078678),(1425,990909030104408265),(1426,999917328266346631),(1427,1445688469291827220),(1428,160950945671151468505186172948),(1429,16711753912),(1430,689132662241525788),(1431,70729281728435107755532450),(1432,990909029768831124),(1433,869298094524932256),(1434,67101249760377172994998414),(1435,123709823721632),(1436,139103590645948),(1437,846777897163399315),(1438,959370087072440467),(1439,869299194305118377),(1440,7933005284632488460420),(1441,1139548159443738805),(1442,9408708773486836048025),(1443,120960709206164),(1444,1139548159443640477),(1445,17614360195764927671581866039235985412),(1446,1441256888481480736),(1447,1139527817807241364),(1448,1044947826982305928),(1449,869294244422164616),(1450,3416373),(1451,139102986543292),(1452,139101979771037),(1453,154485410668564),(1454,2793781),(1455,382843355278901268),(1456,29319587432472643843104788),(1457,959379434061930643),(1458,8117535783463230546077),(1459,9297843613625530097688),(1460,136904768397481),(1461,8560158546095726952584),(1463,1013428126947205270),(1464,1139541563179573456),(1465,9335052421375286984858),(1466,1139534415682732237),(1467,1148541613997547673),(1468,1139548159779184797),(1469,16711688373),(1470,7416460413525734768776),(1471,9334921797191997825177),(1472,139651399090231),(1473,209460992057364),(1474,563000534983155732),(1475,563003283292266521),(1476,1013428127752904902),(1477,169882935853116),(1478,1711436584387575837),(1479,1017935026519163058),(1480,959379434061930644),(1481,176475643224084),(1482,7416311777694326096017),(1483,1441249198342676540),(1484,1121498015665127448),(1485,4612100385331395133472),(1486,2531625),(1487,6789122481387425824901),(1488,2629929),(1489,8560320698775009566884),(1490,1017933926403367090),(1491,1044952225297277064),(1492,563003283292323869),(1493,14362542104),(1494,66498779337604652276875317),(1495,5829855727766254919704),(1496,11806488200064138477599),(1499,257520848090832965900962103304),(1500,140204713033950),(1501,5608458756888971116553),(1503,12885942336),(1504,9335106447525834768546),(1505,4612122918174146920480),(1506,227806659853984634505198206984),(1507,194069977014340),(1508,1139531116677685405),(1509,13134550210372348321833),(1510,180875837481028),(1511,95668787273862),(1512,109413085282471),(1513,89464348029142593159110694),(1514,1139534965237235890),(1515,1531277205324603421),(1516,29319919527907518889558048),(1517,8412616123095850721344),(1518,1535780805556273184),(1519,869299193499615293),(1520,2398355985748044546068),(1521,4612122919274463854624),(1522,130857454665901),(1523,76171108339870595209101516),(1524,1148555905367113890),(1525,176480005750844),(1526,4612172442924828983328),(1527,45036065872384181066211336),(1528,70729281719427357939589277),(1529,1261090910939324424),(1530,1531279404817883209),(1531,563009333223923780),(1532,574473397570256365454703108116),(1533,4612100396326712680473),(1534,169880721203220),(1535,4612122914324849532953),(1536,14647012050793696116740),(1537,563000535318700052),(1538,414377898519330836),(1539,76171108339870595208839340),(1540,99135643779503741924089864),(1541,250091696365773245791533867033),(1542,208923115102300),(1543,67102393593621030745907350),(1544,208919893876828),(1545,10330361346455935041553),(1546,1017933926738911410),(1547,99135643779503741924089881),(1548,1026930671908069430),(1549,1711436584052170821),(1550,1531305793096949828),(1551,70730683680981960566825122),(1552,1387155418031357977),(1553,257520848017045989605989679112),(1554,8633945525140149616802),(1555,8633927506343123763357),(1556,9335043392731864080532),(1557,9408830389920510238877),(1558,1261083214357930004),(1559,1139538264443338916),(1560,67102393472023290916814995),(1561,2531609),(1562,2924873),(1563,1071986469257322701),(1564,2924841),(1566,828761849185280148),(1567,136904768495785),(1568,1481701871268839432),(1570,66497856775238581375606917),(1571,1891547581784653856),(1572,1265564827779727392),(1573,29319845686869884097691656),(1575,9335097462319832473764),(1576,186930197864468),(1577,864776896871931929),(1578,1400637077976170504),(1579,2793753),(1580,154487088513044),(1581,16913186940),(1582,2433305),(1583,12986944728738130296861),(1584,12986944728738600034329),(1585,3394583733124747935764),(1586,154487558414356),(1587,176480005619772),(1588,8634103167071704154212),(1589,139652204494903),(1590,8560320698775009263749),(1591,10330505466592283009046),(1592,38388006873149807557795872),(1593,10330415389651463372805),(1594,89464237222577360865640456),(1595,62870636653085369849487502),(1596,7674624745369370738828),(1597,1031445275242299525),(1598,89464237222577360865640473),(1599,11806208974137992675345),(1600,235299515310100),(1601,1445708812874547232),(1602,123159664394295),(1603,138552827412535),(1604,68725181423645),(1605,122060220833942),(1606,15033172055),(1607,8302034753246746697888),(1608,118211795779732),(1609,11806479192864883712025),(1610,130857454641328),(1611,89464347903039054343880729),(1612,579414276066945884368210755729),(1613,702608274738061333),(1614,1531292598487195668),(1615,16711983288),(1616,631420149317281386353048944785),(1617,5172593863207021529540788397252753),(1618,1139511872942645421),(1619,631420149317263367007408242848),(1620,62870636662092569238446216),(1621,1013420430366113928),(1622,66497856833787026402869393),(1623,25692182563632427506515976),(1624,123709756727494),(1625,1531279404348022804),(1626,58337607600939421320609940),(1627,900799093062967305),(1628,8633945525139679756445),(1629,1148555359033999519),(1630,869295895300382880),(1631,9298163434072474353694),(1632,70729281737446154495582353),(1633,8301904131263823216797),(1634,3088713),(1635,13171443683126738976776),(1636,6789154008234084974727),(1637,3481957),(1638,1139534414541824160),(1639,1535796199658586172),(1640,136904834842678),(1641,70729281737446154495590559),(1642,123709957988512),(1643,1013428127618302111),(1644,123709488226464),(1645,1013424279126278301),(1646,1013430327111319709),(1647,7416419867934143488133),(1648,1071983720075149383),(1649,828750302635278469),(1650,7121298997547902492832),(1651,10330505466592283009044),(1652,846777897163235461),(1653,1035937873579024425),(1654,139105000005820),(1655,841874186793285181288087486549),(1656,8560329705971109666951),(1657,5132029054578151165235470724776096),(1658,959382182505652377),(1659,9408911461310067622054),(1660,1022420481855627428),(1661,140204511650014),(1662,1022418282630906004),(1663,968391031027835033),(1664,1148555356685082799),(1665,1071982620496699568),(1666,1013430327111630998),(1667,8707800057628622971040),(1668,127008962560166),(1669,99135754491495030840434705),(1671,8449437547608159715461),(1672,1148541614467727510),(1673,117658348609669),(1674,8301827554674377588872),(1678,1139534415078768788),(1679,7047444454062500708488),(1680,9335106449725394895010),(1681,1531292598487392285),(1682,1071984270167023814),(1683,959382179284066437),(1684,1697892797807722528),(1685,1134992872366907446),(1686,1148539963522252962),(1687,77077655076553892289593503),(1688,9298185943824139460677),(1689,125355601207437),(1690,6936804533563976491141),(1691,981897982156210240),(1692,139654620708919),(1693,12544200348022021005337),(1694,1265562078530797588),(1695,27808430103891370167140360),(1696,29319587378409656903999496),(1698,140204712902846),(1700,119988322814686348131360772),(1701,10404368998033204142103),(1702,138003139313814),(1703,10330320812410021150725),(1704,12986944727639021322271),(1706,8782540868951955669640180626825224),(1708,968373436358566035),(1710,1744450650320982405170890815881220),(1712,4828252907237444143471847250874113331575332872),(1713,1144020420103487504),(1714,1531277205324406809),(1716,8296198800007641901093642259603464),(1717,10330559517484392849427),(1720,999917328870326343),(1721,1531277205727518788),(1722,12987079838376621506589),(1723,12987079838376621940768),(1724,12986944727088862855199),(1726,10330559504839942021139),(1727,194069977014292),(1728,3579091739247865233428),(1729,77078171589914098054824056),(1730,77078356169944824760729720),(1731,27808430045344575414018068),(1732,1711436584051941421),(1733,2515281252579394438835855339831324),(1735,1148557007630377119),(1737,1148555359436914878),(1738,1148545463832150192),(1739,1703885830509216145508482672541700),(1740,37480722217145821701881905),(1744,1148536116574019785),(1745,1139527817807634633),(1746,990909030104211589),(1747,9150589481488032718968),(1748,1002751380351690879196421210116),(1750,144295842350413748652658166244084816379938),(1751,812120101569144593535388164121),(1752,9371927887426608054398),(1757,702614871807893529),(1760,128452094959185749134639109),(1761,10330361346456337719303),(1762,14228070484),(1763,1396146124343336982),(1765,7932996253789706584092),(1767,999917328266420359),(1768,12987070831176964505632),(1769,208924121587772),(1770,138553901154425),(1775,968387732626989206),(1777,74961555258889419034435704),(1779,9150553421901131186296),(1781,186923151433795),(1782,1337626270712234020),(1783,13422764104),(1784,990910129817288852),(1786,262470492148165809933201719312),(1792,980480551227314684194674253890),(1793,16912449657),(1795,1040453574143393993),(1797,990910125454295094),(1799,65304004531043492653962202546790531076),(1801,9335043396581295685780),(1802,12101519016052501323801),(1804,208915598762076),(1805,1139542110049312935),(1806,1333122667058061320),(1809,11806479192865621934111),(1810,1878056576125411401),(1811,140203236507838),(1812,1711436584052072507),(1814,8781695141208057897161),(1815,1148544913740849353)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755941,get4 s2755941 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755941 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x26e432d844d0f79 0x1fd421a8173028a 0x278c0cb87fd06a6 0x1dc55286d1156e) (w 0x36120cbca1d14da 0x2afc2058169159a 0x278c56082e5032e 0x240028a8f156e)) (q (w 0x1a6c61c82be832f 0x1dbc50e42e5853a 0x65e0cb8005086b 0x1fe4154c6dd0551) (w 0x1fd662a839e8f8f 0x1ff61b6823d08ed 0x32523e3c2af0f8d 0x1cac1a986dd0e56))) (q (q (w 0x195c4e487f90fff 0x2b0450e87c70ca2 0x145478ab713c6 0x168a004c1970012) (w 0x2c4c56a87970d22 0x1a462c98e06832f 0x2600284350011 0x1ae435a833b05f9)) (q (w 0x1ea438a87550f12 0x4c06547c78f5a 0x17ac0838d809007 0x1b7426584f89017) (w 0x15e42c189c89067 0x10244458d38906f 0x26e450e895106da 0x84c114899b146e)))) (q (q (q (w 0x14004821f0456 0x2615a83f6800b 0x12ca1fbcb131ac9 0x20fe2d785b10a72) (w 0x1dea42ac00d0242 0x1e243d348618db6 0x21ce3b98a6690e3 0x35145dc833f1a5d)) (q (w 0x1b6c439487582d2 0x283403b88798ef6 0x220243dc00500ee 0x224232487d8faa) (w 0x225e3b58aa88113 0x16fc2de805b02c1 0x22b62c988551137 0x18bc31c856d10d5))) (q (q (w 0x17a400488471846 0x35146968a1f05fe 0x10845238425085e 0x286450489c31382) (w 0x221c47581e2915f 0x119431786390ada 0x17a415a80091846 0x5c00d848483c7)) (q (w 0x181c30d87610022 0xf0434683710e62 0x1ab452087851772 0x1ebc0f184c1143e) (w 0x28244e18a1b1382 0x22bc6a089831432 0x78e50a86d11346 0x23a426188a509c5))))) (q (q (q (q (w 0x1f4470782b31132 0xd0c3a842b39b86 0x220c3d884650e46 0xacc40387c915da) (w 0x159c2b286ad0db6 0xace31d84970ada 0x370c6be87d11801 0x13063b58a16856b)) (q (w 0x78c51082b38566 0x22b45078c19115e 0x28244e081671346 0x283450a86d11432) (w 0x138a0f1c00510f6 0x4d445385b10912 0x12e40b98483101a 0x16fc2de813d02be))) (q (q (w 0x1e72457c59310aa 0x1e7613783ed0e0e 0x37c06d804d11bd 0x34cc143830d0462) (w 0x15942b88397127a 0x17a469f8c2301ee 0x1eec50f84130eb2 0x270c50d88751a5a)) (q (w 0x22ce6a089831ab2 0x35dc0cc886d11c9 0x211c40288170c5a 0x1e7407e85670ada) (w 0x1b442f48d3f1846 0x179c37d41999a82 0x1b446d78c231156 0x358446685a290db)))) (q (q (q (w 0x1c0c137869c9173 0x1bec3d6880511f2 0x1f0245ec5dd0bbe 0x42c47788110932) (w 0x22f469f866f01fa 0x75c0fc80da8933 0x24f411883670156 0x308c07b85650ae2)) (q (w 0x17a46138d2f1a7e 0x21d44598a1f08a2 0x35044c189c31436 0x6641a288b88f83) (w 0x66636885e907c6 0x1b4424b863710d9 0xb8c499850287c7 0x19942b384990df6))) (q (q (w 0x1c5417e832107c6 0x2d243d687590f12 0x1b442ee85df0bce 0xd0c41d43e3882e) (w 0x285c06d84bf053e 0x186c00880d30186 0xf446f80a703be 0xf61188bc91436)) (q (w 0x5cc14fcc570b45 0x15c449e803d1aba 0x3dc07e810b0aca 0x105c1f18d3f1846) (w 0x1f045108199143e 0x30646a089831ab2 0x78c0f088af141e 0x270c5048a190da2)))))) (q (q (q (q (q (w 0xabc50a89c11436 0x2f8a0f1c87b141a 0x78c50344998c76 0x16c42ee8bee83c7) (w 0x5c33446658b5a 0x4cc1cb8ad90df7 0x34ac2f88be28f83 0x6cc3e0886d9306)) (q (w 0x1e4c50d87610f1a 0x22ce00884b28f83 0xe3c3e08b0b143d 0x14ec29c85af070e) (w 0x1b6c34686651166 0x194432b877f0ef6 0x164c42a8a1b0c52 0x4cc6958be2870f))) (q (q (w 0x287c2d685b10bba 0x21b64368a1e8f83 0x13063bd86db0981 0x281c1c388b99442) (w 0x4cc29c85ae870f 0x286c3e0886d1166 0x16c429c88b28f83 0x18545ab486d8b5e)) (q (w 0x4d41c788df002e 0x19643e0877f10da 0x164c42a83870ca6 0xe1e50d8a070c52) (w 0x195c57d861b0f99 0x1f0620b8a1b0ca2 0x1f045108a470565 0x27043148009143e)))) (q (q (q (w 0x260c3688a191412 0x35743f540099a82 0x3f408588ef007a 0x105c69f866f01ee) (w 0x24f40cc8a1f07c6 0x356424b85650ae2 0x260c00489a3148a 0xe1c5078c191a82)) (q (w 0x270c5048a190da2 0x285450389c11436 0x1450681e30c52 0x2774457400990f6) (w 0x10841cf829d14ce 0x1b6c26b87310f7a 0x57c2de877b0d7e 0x201c4318167115a))) (q (q (w 0x164c2df813d02e6 0x27ac36888ae807b 0x59c456876f14e2 0xe7c15b84648333) (w 0x299455488af085a 0x59c456819913b2 0x1f24441880710c6 0x164c2df813d02e6)) (q (w 0x1d5435b403d807a 0x66636d872b0f6e 0x1ad20f1c77314f1 0x1cac35987b70eaa) (w 0x34b2159c6db0332 0x104c613838788a2 0x17c41f78b9a87c7 0x78e15981e28f83))))) (q (q (q (q (w 0x21aa3e6cbeb08c5 0x18f23f5c6370c5a 0x2b4c1cf463d868a 0x18dc31688b0917b) (w 0xf40f18c6a917f 0x22bc456403d800a 0x27145138a290da2 0x21ec0b3803d145e)) (q (w 0xacc439403d8012 0x23a42a781ee83c7 0x5cc40387c91046 0x78c5c041ef828a) (w 0x1f3c3ce884683c7 0x17a469f80fd0216 0x2ac22a7c48f0da2 0x1e761598d450ee6))) (q (q (w 0xd3c2b885dd0615 0x34c26889550f8e 0x2af44f586d10db6 0xc2e58985a681a7) (w 0x30040b980fd18b1 0x9d413788431a92 0x36c40698ab305ca 0x105c6ac8bc916b2)) (q (w 0x1e74561899f137a 0x350436883770a9e 0x108c2168421091e 0x21aa13ac4290856) (w 0x10542b3856d1ae6 0x20e445382c11b5e 0x1b44404880d1626 0x1fdc13a479d891e)))) (q (q (q (w 0x374a13ac4230f3a 0x35146aa892908b2 0x54455d88f91996 0x276a22cc42d0842) (w 0x97c4f482e50566 0x293439186ae90e7 0x228415987bd11f6 0x9d423f8e1514b6)) (q (w 0x1084216845910e6 0x1fc213ac48f0da2 0x18f42f4854f07be 0x21d44d944598da2) (w 0xacc5588aad13ba 0x34c5ac8db088ff 0x2acc5e484171ab2 0x11fc561899f137a))) (q (q (w 0x1f8c1a584590ee6 0x123c6a086d106ee 0x34e3fa8149028a 0x34a31ecba108bd) (w 0x295a069c2750ede 0x9ac2ee85e91852 0x5d415f8deb01ee 0x228c408883d1626)) (q (w 0x1b4470a89871156 0x130a357c48f1a82 0x35a4271889f0ee6 0x23e447b88111152) (w 0x1b44069850702a2 0x9d43fa8149091e 0x37b470e40d38d5e 0x9bc161425f84be))))))) (q (q (q (q (q (q (w 0x226444e87db082a 0x36bc27185670986 0x5cc4068839114e 0x123c12f84230736) (w 0xa6c14b829d0da2 0x153c171845884eb 0xe6e368848f04be 0xf040b985dd053d)) (q (w 0x2ac455689dd028a 0x36c21e0c2b308fe 0x13443c384598036 0x2af44f587c71692) (w 0x116223fc41716b2 0x229c60b4459957a 0x22642d184c31192 0x159c07e810b0f8a))) (q (q (w 0x11fc2ee8c231a7e 0x2b0c4cf8ab30db6 0x35041cd83c10ede 0x34c14d8297053a) (w 0xf06368848f04be 0x23c423282b10d35 0x385445588a31112 0x97c06982750782)) (q (w 0x2aea1e0c6d1091e 0xf0455581990ede 0x97c0698295053a 0x34e0f186d1091e) (w 0x2aa43b982b3153d 0x5143fa41998ede 0xf063b78aa883c7 0x34e00280d30331)))) (q (q (q (w 0xacc0ccc7731461 0x11fc3b78a3a88ff 0x1e1c2688d3688ff 0x105c5a48b590f8e) (w 0x27142ee85e91472 0x11fa283c6db146a 0x21ec002803d01a6 0x164c332403d8012)) (q (w 0x2a0c32d89aa81a7 0x10b421580d308ff 0x1dbc23f454f8c52 0x153c3fa814501a6) (w 0x29c22a7c4890c52 0x1c2a332cadf0cb6 0x202465f8ad50be2 0x16ac0ba897b15f6))) (q (q (w 0x21b41c780f70266 0x194432b877f136e 0x18a406985930cb6 0x229c25c8c08871f) (w 0x5d40af880d0b82 0x22cc07b81350a1e 0x26f4329865910da 0x19941c789eb157a)) (q (w 0x11fc2c980d310aa 0x16ae314842d0856 0x194c60b872710d9 0x2af44de84b90ab2) (w 0x164c1c785c114e2 0x4f40a2876f08fe 0x142a785ab0fea 0x29c432d89a88a9f))))) (q (q (q (q (w 0x2aa432d89b08ccb 0xf02385c42d0856 0x1fd40a289b10cb6 0x16aa2a7c54f0e16) (w 0x1c2c31480d30912 0x34e216842b08fe 0x265223fc86114f1 0x7ac231866f0372)) (q (w 0x208c44188e90266 0x2ab440387c910da 0x1dec0a286db02e6 0x18a43288657071e) (w 0x218455941b98b26 0x1dbc23f80d30372 0x34e002854f053a 0x6663bd86db0331))) (q (q (w 0x6620dcc4b9182d 0x2443d800501a6 0x23c40a840d3807a 0x305c20a88a302a3) (w 0x1f3c44f84c31076 0x1fdc6b587d11ad2 0x66624786d104be 0x66440481510f39)) (q (w 0x54624786d104be 0x142c26185df1815 0x20320ccc48f113e 0x35a43e980a31b82) (w 0x5040a481990fce 0xb8c17684230fea 0x1b4412f8d4102a2 0x196c4da40a3891e)))) (q (q (q (w 0x1dcc05141519576 0x125c2b885670ada 0x199424786af0da2 0x10ac0f140a38c52) (w 0x269a051c0a30333 0x5ca0f1ca5b0cb6 0x366434e425f873a 0x119433782b10bbe)) (q (w 0x1f24478888311d2 0x78c1cd825f1012 0x1b4413a84970ace 0x18a43328151091e) (w 0x362a0a8c29b052e 0xf0c2f485eb10a6 0x19bc1a582b70562 0x23a40f5846508c6))) (q (q (w 0x1f2447888231106 0x5140b98809100e 0x98414b81510856 0x28e31483770146) (w 0x35e41a583c31b59 0x7ac23284630cde 0xa5c411888311d2 0x5cc3fa88070f92)) (q (w 0x196c4d8814503de 0x275c524870b1552 0x1dbc31480a31542 0x28c428387d48147) (w 0x5140b988090ee6 0x1dbc6a08985000e 0xf406980a317b6 0x2643d80050012)))))) (q (q (q (q (q (w 0x5ca01ec80f02d5 0x34e16080a398ba 0x19ba0a8c5e90cdd 0xd6c17e41e38be2) (w 0x98c1c841ef86ca 0x2dec004425f84ce 0x5a45664009800a 0x9d63ac839484c3)) (q (w 0x35c2158c1cf0271 0x2b1c33942b7827a 0x17a450f42ed82ea 0xe6e26a85c0871f) (w 0x721cecbcd09cd 0x281a00ec133026a 0x125e51883c38ee6 0x8ac51d80070566))) (q (q (w 0x8ac503876f0426 0x25ec65189388567 0x141e4db89a1137a 0x97c23d8ae71ac5) (w 0x25fc32d843e8a9f 0x153c204899f1332 0x11ea283ccbd0a0e 0x24e4204854f86da)) (q (w 0xdb44a745ab92f6 0x1a7612f847b19a6 0x1a74204876f1b75 0x87c10385070b56) (w 0xacc1d282290426 0x6f2004c0050012 0x120a0dec4c5099a 0x164c57842b38242)))) (q (q (q (w 0x2d4425b84f68a0f 0x76090801c896f 0x13e22d5c7c9188d 0x1a3203ec07d0b1e) (w 0xc4278468d8dfe 0x1dbc559469d89f2 0x1162385c7730d5f 0x1dcc55944598ede)) (q (w 0x1e7609085b08e4f 0x120a3e3cd350725 0x164c26684eb0f3a 0x13c27947db8a0e) (w 0x1fc6377877a8fcf 0x1212004c0050012 0x1cc45f3483b8b36 0x21ce05681de90a7))) (q (q (w 0x284243dc7330f71 0x185457448998ee6 0x1dec002489d8e26 0x1ccc22887b89143) (w 0x22be3b98a88915b 0x1b6c44cc8991511 0x1600488a1000a 0x2631d84330fc1)) (q (w 0x26b2450c62917c5 0x227c26148d5828a 0xc9e039832691af 0x159c26f85510ce5) (w 0x164c3ed85bc8aa3 0x236e1a4825a8fb7 0x123624687050d2d 0x12ca382c4b90b79))))) (q (q (q (q (w 0x224c48148e38a76 0x2462449c7090936 0xac06d48e595aa 0x1cac3a648fb81ba) (w 0x24261a684669207 0x16f2488c6390ce5 0x2c4c64e49198ca2 0x9e618482789253)) (q (w 0x24ee39586dd0d69 0x65e48a81970ef1 0x23a24a0c8811106 0xe7a0cbc8e7032e) (w 0x1ada474c1450856 0x1e62359c6b50d66 0x156c26b494387d2 0x1882358c6b1129f))) (q (q (w 0x246a310c6270a22 0x15c4339462791d6 0xac05b497f8452 0x317a015c0db01ba) (w 0x15dc34340b7844a 0x26662ac84d8930f 0x268656684071969 0x1e9c18b870d051d)) (q (w 0x26de38687a4934f 0x63409d80130135 0x1f624decce30312 0x1cac1a949c5891e) (w 0x272e24784e2938f 0x26a4e7c05309ad 0x16442c380170022 0x27660288cf093af)))) (q (q (q (w 0x1d4a4f2c70f0d55 0xfcc5f149e98e1e 0x1d045854a238be2 0x245c3998d2108e6) (w 0x28d638a87ac8e83 0x1212523cb131a45 0x1ba43c04a5b8102 0x16fc2ac84d68f03)) (q (w 0x2a362cd85c114d7 0x2a8665e8acd08e9 0x2af60c4804f031d 0x1a92569c0ab01bd) (w 0x1a9256cc7110512 0x332c34d4aed8d16 0x2140c24b019192 0x164c2e04b6d8246))) (q (q (w 0x1d0613087409703 0x16b25d9c48f1a75 0xd6c2394bb58b26 0x2f3625185ac977b) (w 0x1d4a5edc60b0f59 0x4bc6874be78b1a 0x2fbe24785a897d7 0xfb4604cd8908cd)) (q (w 0x30a62c686869817 0x1d8261cc3a11665 0x1dcc5264c3b8d16 0xdfc418885e949b) (w 0x16b401c85ae9063 0x311e12986829887 0x19d2626c2470d05 0x17a46f54c55843e)))))))) (q (q (q (q (q (q (q (w 0xe4c1b9866898b3 0x4140b74c5d8732 0x31ae115816e98bf 0x58264ec7330f79) (w 0x12942da4ca381e2 0x16443424cb58262 0x33c626386b4997f 0x164c5754d0d8e6e)) (q (w 0x323e3228c8e9a2f 0x138a059c0b315c1 0x192c3de4cc5998a 0xdfa68dc7311a33) (w 0x15c46114d358222 0x350618b828c9a77 0x6226a1c4110f59 0x25c0c54d478472))) (q (q (w 0x355620887a89aa7 0x355e14183a10731 0x1ef26adc4a30b61 0x1e9a6afc7310cba) (w 0x358638d8785081e 0x1a1a456c7851159 0x1f7c47c4d638afa 0x16fc2ac85c09acb)) (q (w 0x2e5611b8b949acf 0x20761bf881d037d 0x16c26b4c3b10efd 0x16ba6b5c5af0a72) (w 0x35941be405f80be 0x35be496879a9adb 0x16fa6b8c4d115a1 0x1cc43de4d7b8cae)))) (q (q (q (w 0x362610c866e9b0b 0x1a6a6c5c34f08c9 0x1eea6c6c2730d8a 0x1a126c8c3d507a2) (w 0x1b6c5264d99849a 0x1b8c3bd4a4d8ef6 0x367611f86869b37 0x367e2de805b0b7d)) (q (w 0x11926d5c4d30b85 0x367a6d6c42b0432 0x57c2e24db18b26 0x36d602c85c09b67) (w 0x1a0a6dbc5870d11 0x1cac3594db9846a 0xe361c686a49b77 0x36f638687130965))) (q (q (w 0xb726dfc07302e5 0xd426e0c07f075a 0x164c6d14dc3909a 0x164c0938b4e9b47) (w 0x37362bc84fa9b93 0x2d626e9c2130cdd 0x133c27b4dd787b2 0x376e3ab8d9e9bb3)) (q (w 0x30a26e7c6491b9d 0x8442314ddd8c8e 0x102c61c4de18856 0x4b425185b49873) (w 0xdcc2cd80f49bcb 0x19fa6f4c1550232 0x165c2d74deb8c8e 0x21c638688709bdb))))) (q (q (q (q (w 0x36aa6f9c3310e9d 0x37de3228dab82b6 0x2dca6fcc5971ab5 0x1e2c2ed4b738c7e) (w 0x1d5c3d24dfb8c82 0x37f629885350b5a 0x1dfa6ffc4cb0d75 0x193c6ce43ab8756)) (q (w 0x36762cc8d9e8c9f 0x28240678a4d14a5 0x28261d9877e819f 0x33b2526c59b1641) (w 0x49c5a34b218f0a 0x381e05680de9c0b 0x105c59c4e098b16 0x1e1420b8cec9c1b))) (q (q (w 0x3846378877a9c1f 0x13c270ac5790ea1 0x13142bc86e50946 0x387639a874a9c2f) (w 0x118a70fc2af0de9 0x1cc43a84e21844a 0x38c626b85bc9c57 0x35ac31185170b9e)) (q (w 0x38d60968b469c67 0x16fa71bc4a31769 0x1d6c3514e398b32 0x1a9c6a086a29c77) (w 0x37e271ec75b1a83 0x2040c64df98236 0x39063c289b69c7f 0x16b26b6c2731ad9)))) (q (q (q (w 0x4b41ca4e438c16 0xc401c818a9c8b 0x198628886609c8f 0x118a05cc64b0171) (w 0x15ec4294e4987d2 0x6c46048538a1a 0x230653e80170022 0x309c47ac44f11e9)) (q (w 0xd9c1ae82fd17d2 0x16fc26a883a94fb 0xdc41c8483b8b86 0xd545974e4b8506) (w 0x156c02984d8965f 0x2f72726c4f109f6 0x2f762f58bd7041a 0x1a8c189803b0519))) (q (q (w 0x2ce43d287550d4a 0x86449c43138e1a 0x8ac5d74e4f845a 0x2b9e1208ae6975f) (w 0x394608081130fa5 0x23b2729c5e90fa9 0x25cc00880170036 0x17fc2cc8b729cab)) (q (w 0x395e3ab8cba96e7 0xc6c72cc3c905f9 0x317a72dc7a90f4a 0xb416a4c5f8412) (w 0x166448c4e5d806e 0x2e361f98b8c9233 0x19ca72fc097031d 0x1aa2730c571042e)))))) (q (q (q (q (q (w 0xc243cf471d8e3a 0x2b545aa83f106fa 0x1c96392816e8613 0x3602494c9291011) (w 0xd3c0444d818c76 0x4d4525408980e2 0xfbc4a084629497 0x34224a0c5f5043a)) (q (w 0x1a2c7174e638996 0x399e03881749ccb 0xe52734c7131615 0x164c6ad4e6b8ebe) (w 0x39be39589169cdb 0x12c2738c68b1c59 0x1d5c2e24e738a76 0x3dc5fc4e758f7e))) (q (q (w 0x39de2f485a497f3 0x397a73cc5710ce9 0x29272fc253025a 0x1cac60340a58b2e) (w 0xe841fd8e4a9cf7 0x39f610d81749c97 0x2a8465e8ca71849 0x329e3988e149543)) (q (w 0x16ca65ec6130f51 0x1ccc6904e158eae 0x3a062aa86889cff 0x36ea2fcc5250bf1) (w 0x2e5c3444dbb8db6 0x1dcc4ed4b9797ce 0x276e3bd86db1382 0x270261fc6f1187d)))) (q (q (q (w 0x27064ed89e10ed2 0x276e1d6808b031d 0x12c24f0c1551499 0x161c3a94a4d8076) (w 0x16443434e838e26 0x164c68e4e8584a2 0x3a1e2088b589a3b 0x35ea445c36d1115)) (q (w 0x14cc6fe4d7b8b26 0x241e30189069bfb 0x2924efc78513bd 0x17cc47240a58032) (w 0x2a360098a8c91cb 0x214a46dc21511b5 0x1b446d745198a32 0x1f0611287c090a7))) (q (q (w 0x224ebc57b13ad 0x89c04440098432 0xb9636282e48113 0x2152405c21f1015) (w 0x144c3ff48558b2e 0x1ffe2c689d68a27 0x722189c6e30625 0x1b3c54f41c98be6)) (q (w 0x2544a849d78d92 0x4c158409593ea 0x40c6d442b18016 0x184c7064da99382) (w 0x1bee00d86fa9b5f 0x18640998ae51691 0x32dc5dd896695cb 0x9de13b83809777))))) (q (q (q (q (w 0x77c00682350365 0x32de699828f03ba 0x2d263c386071691 0x2932706c53b0f59) (w 0x359434d4e898a72 0x12ca746c3811d17 0x35ac350c03b0d42 0x1212747c12d19ea)) (q (w 0x1d7c017896500fe 0x1dc4557496584c6 0x2a8c6344e918ece 0x31a63238e849547) (w 0x2362742c6dd09ed 0x4ea749c15b02aa 0xaca74ac0130016 0x3a5e2d782b3826a))) (q (q (w 0x168a74cc5990b89 0x4640c44e9b8bca 0x1dcc54b4e9d82aa 0x3a86129818e9d3f) (w 0xb5461282a51c65 0x8e4237851d1a26 0x63c621818b00be 0x102c045800b001e)) (q (w 0x4b414083990812 0xe8c525875f15e2 0x344e3b78a149497 0x38ce55b87691435) (w 0x16ca751c7271441 0x143c28d84810c46 0x3a9e1b482d49d4b 0x3aa63b187691441)))) (q (q (q (w 0x3a92755cd391439 0x2596131812d12ca 0x1efa756c7670871 0x1dd45474eaf8e72) (w 0x3ab4759ca1d1d63 0x165439d865e9d6b 0x197e3b087b90f76 0x2a1275bc2a305a9)) (q (w 0xe8c3bf4eb98ece 0x62c02c8b7c9d77 0x16c42598481012e 0x97c3af83731ad6) (w 0xe8c0968d570726 0x164c32f8d389aaf 0x1bcc74787570eb6 0x3aec55b8a1d05fa))) (q (q (w 0xb440c7823908d2 0xfec20383a3025a 0x292c6ab838904c6 0xb746e089648cbf) (w 0x10242058a4b0746 0xb340c749658506 0x25c42a4dc188de 0x370414182dd12ca)) (q (w 0x301a4b2c12d0746 0x2adc747c2fd0676 0x197c6e08965160a 0x115c09682630506) (w 0x102c20382af0746 0x197e5258d5707f6 0x1fc5978eb705f9 0xdcc02f8ea50a3a))))))) (q (q (q (q (q (q (w 0xe5455bc2670ebe 0x102c1fd84090cbe 0xe8c0968d57080e 0x102455b465f9496) (w 0xe54203840b07f6 0x292c1d1812d0732 0x2c162428ea4956f 0x165c02f851d1d1d)) (q (w 0x292c20583fb160a 0xb1413e828304c6 0x62c02c8b530596 0xe8c0968ab70592) (w 0x317467f8164858b 0x8e402c82c50726 0x4b4164818f0316 0x2df20b2cab70746))) (q (q (w 0x16c424084b300fe 0xe4c3af83731ad6 0x98c52583a3025a 0xb160b28ab70506) (w 0x197c3bb815b1d69 0xb144b282d10316 0xe8c0968ab702ca 0x2c145be88548597)) (q (w 0x10244b282d10596 0xa0c0b282c50816 0x4b45258ab704c6 0x88c4bd41658746) (w 0x85c49b42c59272 0x1a0a162c2c5041a 0x191c2e242cb9d02 0x161c308868485a3)))) (q (q (q (w 0x197e1f6879a8a3b 0x3962484c2271211 0x7640ed833d0632 0x170a0edc1ff166a) (w 0x32c219ec04f00a6 0x15f400849658996 0x1d6c2d94a4b8b12 0x2c161088172956f)) (q (w 0x149633985250cdd 0x2d2a0cac9c10329 0x27043e24b4b9382 0x1f4e4e087d28f8b) (w 0x1f3a600c9c11801 0x270442347cf9382 0x21264e08848908f 0x1f2a421c9c11085))) (q (q (w 0x270417747cb9382 0x355e4e08d5c85df 0x2012281c9c10a05 0x270420a48059382) (w 0xad64e082b4882b 0x365a173c9c105cd 0x27046a44d5d9382 0x27064e08e509a93)) (q (w 0x29526cbc5671009 0x1f4a6e0c1170246 0x3fc0f581ed0086 0x7b207fc10f036e) (w 0x27040ce81eb0086 0x234c07f85f90202 0x153428588411032 0x1be433786730a4a))))) (q (q (q (q (w 0x221c475887f1046 0x3fe36b8e708087 0x211a087c6e51745 0xd3440241b78f9e) (w 0x382c50841eb9bea 0x221c475866f0bba 0x10cc10c80f708c6 0x2f843b7876d0c76)) (q (w 0x2f820f6c4330432 0xba4281434d821a 0x17a42a6804305c6 0x35e433786730a4a) (w 0x118c5f0888711d6 0x7b406787b10df2 0x10e21982190c76 0x10cc02184ff1265))) (q (q (w 0xc343a640438432 0x160c3a441ed862e 0x1f4c28542e98e26 0x119c2118414861b) (w 0x8940f144ff88c6 0x140e65c8cc283c7 0x245c2e7855f1ca9 0x2c2c584853f087e)) (q (w 0x25cc4ad82610816 0x92423b454d82d2 0x1be629c8e0c8bf3 0xb5a3b6ce7f122d) (w 0x26323d8c2dd005e 0x1a2240cc10d020a 0x99460f482384a6 0x24ce663869691a7)))) (q (q (q (w 0x256e41d84d70b85 0x106e17882f70835 0x18ae318862b1161 0xc32318c3e71a69) (w 0x17a46c4448b8916 0x129409585b492e7 0x330e14a8ce0983f 0xb0a663c6d50d6d)) (q (w 0x17435a4ce184e6 0x34d637f86fd0d6e 0x63a6c4c4d51b65 0x5d26d9c18d01d2) (w 0x5141cf4e0b841e 0x1dcc50d4e0d853a 0x394614e87f49437 0x5c250dca1b1559))) (q (q (w 0x164c7184aad821a 0xb02738cdb11cb3 0x9cc1c24e7f853a 0x397e72f81649d03) (w 0xdf2747c2550d11 0x2e7613982c3173a 0x3322752c26b0d49 0x46c0c54cc980b2)) (q (w 0x15c22a4eb782aa 0x34d45e7405b80b6 0xbe437f86fd0d6e 0xe4075848285f3) (w 0x48c08b848281d7 0x1de222ac243030e 0x1b6c7194d299a52 0x1acc71942f985f2)))))) (q (q (q (q (q (w 0xbe436f86ff0dfa 0x1ace2c98e4285f3 0x1bf630585931885 0x212217cc2f91435) (w 0x38c237fc3db07ca 0x123c5e54a1b9b3e 0x34d611584649797 0x170a719c5e50f2d)) (q (w 0x273c0c34ebb82b2 0x24543bc49cf8b82 0x36d602e8db4922b 0x1f5a75ec37908cd) (w 0x30d426f4ebf821a 0x2e841614c358d2e 0x15c26b4ba188ce 0x3b0e2478d3e9d83))) (q (q (w 0x1a5a762c14102dd 0xc3213cc69b04f2 0x225424e430d81f6 0x19243404ec78fa6) (w 0xc0e18181b69d93 0x3a6a764c60d1d91 0x1f3c20a4e9b891e 0x3b3620a84669d97)) (q (w 0x9be137834b0585 0x15b4273852b0ce9 0x19c3e2884e8a57 0x355a427c35100de) (w 0xa6c6004ecf92fa 0xf843cc4ed19086 0x3b561158e489da7 0x19d2630c5f118c1)))) (q (q (q (w 0x109c4234ed78bce 0x4c463d4ed98862 0x3b6e1f78ac498f7 0x231a505ca0b0ef1) (w 0x3b7647888c7891e 0x389276fc6e70525 0x8b46c54ee18bd2 0x3b965898bd69dc7)) (q (w 0xa82773c1131801 0x3ba615f82c30646 0x3bae30086111a6d 0x28ca0fdc1a303f5) (w 0xe12519c6f71286 0x34b2776c27307ce 0x1c220fec1fd081a 0x1634278465f8cbe))) (q (q (w 0x1b742784d2d8dba 0x1c3437287529ddf 0x9ee13d82bc9de3 0x11ea779c3df0f31) (w 0x15344bc4ef58816 0x265a2a6c95f12ee 0x20b47744ef78dba 0xe8c1298ef4905b)) (q (w 0x1b543958d249dd3 0x260c2088a069df3 0x17cc2f288b09df7 0x1c3437286aa9dfb) (w 0x3c061f0837c9dff 0x3c0e212842f1085 0x1c22782c3a30731 0x331a783c79f0a5a))))) (q (q (q (q (w 0x1a8a663c68b0e56 0x1c6c1464f098daa 0x3c263458f088e37 0xbf2566c2f91599) (w 0xbe422442fd85f2 0x2fc617c8bf08893 0x1062603c2f9180d 0xbe4613441985f2)) (q (w 0x309617c8c24984f 0x334a65cc2f91971 0xbe457a4cd385f2 0x330617c8cc095eb) (w 0x2f02690c2f91a41 0xbe46974bc185f2 0x326617c8c989a5f 0x33ca008c2f90021))) (q (q (w 0xbe46504cf385f2 0xc4617c83109943 0x5a1b1c2f906c5 0xbe400d401785f2) (w 0x21d617c88748037 0x21b21a9c2f906a5 0xbe421f486d85f2 0xf8e17c83e2887f)) (q (w 0x2682459c2f91165 0xbe43ff49a185f2 0x1d0617c87408fff 0x2a820f7c2f903dd) (w 0xbe41304aa185f2 0x271e17c89c684c3 0x396a0dec2f90379 0xbe45974e5b85f2)))) (q (q (q (w 0x29f617c8a7c965f 0x76a525c2f91495 0xbe437d41db85f2 0x39ee17c8e7a8df7) (w 0x234a281c2f90a05 0xbe43b648d385f2 0x1db670c8ab885f3 0x1e7a785c429108d)) (q (w 0x97c6794f0d8bea 0x6c46f4cf38816 0x8fc65f4f0f8022 0x234600d88d0847f) (w 0x4400d801711c1 0x3c4e2038acc9e23 0x11d423d835f1599 0x3c00a88de9e2b))) (q (q (w 0x98459f4f178032 0x11e278cc40b04be 0x103c1ff8acd165e 0x327278dc2531e2a) (w 0x114417e4f1d88a2 0x3c861b88a409e3f 0x1d641b8881f0f7d 0x3c8e0868960903f)) (q (w 0x2342792c3e90f3d 0x211a468c011002e 0x257a793c3db07ca 0x257e4c089570222) (w 0x3aba4c0c10d12dd 0xd8417e4eaf88a2 0x91c4c24f2986ae 0xcd45e04f2b84a6))))))))) (q (q (q (q (q (q (q (q (w 0x160c17487a70ea6 0x326c4b042e98e26 0x76e0d081da9937 0x255c08e812f11d9) (w 0x2d361a18b4c9e5b 0x3cbe2c686f30ea1 0x267a787c0171e1d 0x39347974f318bd6)) (q (w 0xb7a726c3690de6 0xa0c72586ed165e 0x54e0a981da965f 0x76e16a8edf05b9) (w 0x1f4a245c4910915 0x54a725c0fd0216 0x7bc23b41538032 0x17d41f98cce9dbf))) (q (q (w 0x41c4ba4ccf9a46 0x41c4bc4d239336 0x2c40eb4f2f933e 0x313e13f8c4e9e67) (w 0x272279ac72f0d6d 0x2fa447a4f378c02 0x8b473c48f585fa 0x3ce62c886889cf3)) (q (w 0x318a79dc7350e9d 0x318e4cd8d23043a 0x3cf638686e70d49 0x2fd279fc5b71d69) (w 0x1dc450b4f419602 0x49461383989e87 0x18ae600862a9e8b 0x142a58acb1517e9)))) (q (q (q (w 0xe47394f479c96 0x260a739c6a70d4a 0x6a7a4c8df023a 0x5ca7a5c6010c22) (w 0x1fbc0b945ab8b56 0x32fe1258cbe8fdf 0x34ba6dcc6131b71 0x1bac5b44387870e)) (q (w 0x2da639b8bb88dd7 0x1aaa697c6111e6d 0x272279bc70f0942 0x187a7a6c6410c96) (w 0x1cc6574f4f8b9e 0x3d463ba8a1c995f 0x13dc27d855309b1 0x3d562c089c89ea7))) (q (q (w 0x2c6633a8b1908cd 0xab25aecb5d0c61 0x113c6074f57865e 0x3d666008f02981f) (w 0x20227adc5871391 0x83c4a84f5d9d7e 0x3d862c187529ebf 0x285a7b1c77112e1)) (q (w 0x3d9e3b88f658eea 0x3c527b4c1a503b1 0x17d44ab4f159972 0x3c561228f149ed7) (w 0x3c54225835508f1 0x183c4e44f15848a 0x10a40db4f6d8bfe 0x1c5417e4f6f8846))))) (q (q (q (q (w 0x3c2e2118f0a9ee3 0x3c3a5fecbfd0c61 0x3cf27b9c5ff0c1e 0xcc41884f3d84c6) (w 0x9cc2478b5e8623 0x30161398c0496bf 0x2f5e42f88cb17ad 0x342a58acb150cd5)) (q (w 0x1b8c54f4f758ae2 0x1dcc4b04f778db6 0x35866b08acc9ef3 0x104457d4f7b8f76) (w 0x1d163a283529efb 0x1e143dc855f1a89 0x11d465284489eff 0x8a46094ef59dea))) (q (q (w 0x3e061148e669827 0x1dea23ec47d0915 0x1cb435d448b8dd2 0x3e0e3c387a88dd3) (w 0xbf27c2cc3302e1 0x17ac4cd4f87818a 0x1a8c38d86a69f13 0x129c14586a68e37)) (q (w 0x1bec2bc87529f17 0x1a8c3c381ef0942 0x33b443887550d4a 0x2d5448546fb8e1a) (w 0x1bee37286fa9f1b 0x3bc278cc3a11e31 0x112476f4ef18b1a 0x3e3e61983849dbf)))) (q (q (q (w 0x3e463a5872f1a41 0x1ba27c9c87103dd 0x113c17e46e9898e 0x1b6c36e8a6c9f2b) (w 0x32a61ae8ca88db7 0x1a62678c72d19e1 0x1d2234ccccb0d8a 0xd3c5944f978e6a)) (q (w 0x3e6e10e89909f33 0x3c7a7cec5dd15f5 0x12e461a444f889e 0x293261ac5650e06) (w 0x1d5435186a50df2 0x3c7e371870d19da 0x2892576c6d515d9 0x1e92512c071044e))) (q (q (w 0x5ca38cc7190c36 0x91c3444f9f80ca 0xbf438f87ac9f43 0x48c622471f8832) (w 0x175e2eb81b2988b 0x29525c9cb9308c1 0x194474c4fa380f2 0x3cde3728f369d33)) (q (w 0x397a374c6dd0dd1 0x8d47644e5f8746 0x3cf61348f3c9d93 0x21d2678c6dd19e1) (w 0x1b2473f4fa58cb6 0x2cbe1d08b2e9cff 0x3c5247acc2711e9 0x11340fe4f15875a)))))) (q (q (q (q (q (w 0x207e133881e83fb 0x3d9a0a9c11702a5 0x1e247b84fa790c2 0x3dc620c87a90f5a) (w 0x3dce05c8f731c81 0x1cc0ba4fa9942a 0x1a6442e4fab844e 0x3eb67d38f508d33)) (q (w 0x13e23d5c7550f55 0x31443514faf8102 0x3ec610e816e98a3 0x6227d9c1a503fd) (w 0x8ac4ab4fb59b82 0x89c2d54fb7844a 0xa744b845ab80e2 0xcc42e787bc9f73))) (q (q (w 0x1b94174874b0c3e 0x1ccc70789b70e1a 0xba63c28ced1782 0x32da30fc085030d) (w 0x1eb47098789062e 0x184c5bc84171692 0x32de08889829693 0x33ca707c1111329)) (q (w 0x3eb2679c2530746 0x14c42584e138ece 0x1ccc3a444e989d2 0xba4676858d1782) (w 0x176a174c70d0f0a 0x1b044c941ab8356 0x9a419689ea9f77 0x44243432d84ca)))) (q (q (q (w 0x20227dec0170036 0x1dc58f4fbf9f1a 0x3f0e563816e9f83 0x16d27e2c6191a85) (w 0x12bc6368fc7806e 0x3f2e4308a1c9f93 0x1b4c528ca5102e9 0xf6c20a4fcd80ee)) (q (w 0x3f2e3b38fca9f9f 0x3f46053813103bd 0x23027e9c0c30405 0x2e8a7eac5ff0c1e) (w 0x11ea7ebc68b0dae 0xa4a188c4750622 0xa4e16b87b1062e 0x2722177c2ef0885))) (q (q (w 0xbf218bc6030c2a 0x204463944438662 0x3f661ec88308f63 0x211a7edc43317c1) (w 0x12ca1eec3dd07d6 0x1dd47e54fdd8a62 0x3f7e08f8a549f97 0xf941c2830108cd)) (q (w 0x3f861ff81ee8603 0x12027f1c34f0585 0x12a428f80170036 0x12142d94fe5895e) (w 0x5c00888b30036 0x8ac50548b38a3e 0x3fa676c8d349fcf 0x20b2188c24d0621))))) (q (q (q (q (w 0x52c7cf47c58f8a 0xc4620883108297 0x36fa416cebd0585 0x109c20a4ebd844e) (w 0x51a7f5c46708c6 0x20f44164147829a 0x35d4700482d9112 0x25d26bac5250ce6)) (q (w 0x2fc06b4e018ece 0x14c42ab80169fdb 0x3fc62c38f0e9fdf 0x147c24284811c85) (w 0x161c00b80110036 0x2cdc34482cb120e 0x1c5476f4ff38c16 0x3b7e3d487ad0f12))) (q (q (w 0x356a7fac4b31c85 0x1c3425186e51c76 0x180c2ca85ac9c77 0x3fe63b28a309fef) (w 0x2df61d6809716f9 0x3fee03b8b5b02e9 0x3b7e30c82331dbd 0xeb43a5870d0525)) (q (w 0x299a149c6df11a6 0x11ca469c94d0ae2 0x29b27fec3690742 0xbe27ffc95100e6) (w 0x238a17cc40f159a 0xc3c3a75001801a 0xbcc22950038e2a 0x114472d500585e2)))) (q (q (q (w 0x3e3c0ba50078f0a 0x355630c8d549f1f 0x31aa620cc4109c9 0x40261f3810516b6) (w 0x36ee1348dbb13b9 0x3fca805c01b026d 0x44805500d84a6 0xb2c48385871166)) (q (w 0x10442368b370d12 0xe12483d00d0c16 0x157c3a74b379aca 0x34840f78f3a9acb) (w 0x190467d43ff87fe 0x3c7632e8f1c9e77 0xbf2805c44d1abd 0x1e246278f291c3a))) (q (q (w 0x313e373870d0eaa 0x19fa68cc44b1a31 0x310c7fa4e1d8b0e 0x94c1654f298c16) (w 0x1cee39d8d189feb 0x4da2bbc5770cfd 0x16840ee4d1981d2 0x403e14e8a968b43)) (q (w 0x2ce418987550719 0x1b8c38689b7193e 0x1c4c3ab8f288627 0x182c4838bdb0f52) (w 0x1a7c3ab8e42871b 0x1a7e3058bdb0f52 0x1dea483c51f0909 0x192c5b4469f8d3e))))))) (q (q (q (q (q (q (w 0x390e2c388c096d3 0x3e5278dc3ad1e35 0x142a6afcd5f1e3a 0x3b7a78ec56d0ace) (w 0xf7427f4edf8822 0x15b42f7867487bb 0x17be1a2846489ff 0xf761ee8f958852)) (q (w 0x17ba7f1c0751fc5 0xc6401544318862 0xd7417e402b81b6 0x97e12f89be8633) (w 0x353a0c2c0790309 0x1b4639435d80da 0xfac1a584668bdf 0x9945be89cc87d7))) (q (q (w 0x189e3138778939b 0x13d637684a309e9 0x2df629a85310d45 0x353e4b886c712cd) (w 0x395a808c12b1c79 0x16546154e57a00e 0x13ec02984f09857 0x23b609a88eca00f)) (q (w 0x404e2bc85830021 0x61a80ac02709c5 0x8747e6501793b2 0xd443e5884ca033) (w 0x894116893686a3 0x24de48c9012909b 0x349280dc5930b79 0x9343414d258e5a)))) (q (q (q (w 0x407e34e8480a03b 0x7ba810c10d02dd 0x3b42811c47307ae 0x40442d64297852e) (w 0x8b43394ed18b6a 0x1adc5e886b4a023 0x339619b8ce497a3 0x38e2812c5ff1605)) (q (w 0x384c5478b7303e2 0x1dea813c5ff0d06 0x1e1c2ff87a50e8e 0x17fc33f90270e8f) (w 0x1d8c65d8a92a04f 0x1d9c0f881f31c72 0x1e1c2ff8683204e 0x274c72b80ba9977))) (q (q (w 0x1e1c65d8b730bb6 0x2ee2ff90270ece 0x166450d8cfb1d51 0x32ee81287870a2e) (w 0x1d8c5498cfb0375 0x32ee70987871976 0x2dcc71c8d9f1945 0x2a3a05dc0bb0b32)) (q (w 0x17fc33f80bb0e8e 0x226205dccbb1c26 0x3aaa3a3ca8f10c2 0x33ec71c817d0efa) (w 0x40943a385991436 0x145c7098cbb0176 0x2ee2ff86830f0e 0x22a40b982b709c9))))) (q (q (q (q (w 0xade48e891b1022 0x142c09f81430fa5 0x22662078a348efb 0x16f250dcb5b02d5) (w 0xc8c1614a35898a 0x328e139807718ea 0x15da65dc46d0f59 0x23c434b45778c8a)) (q (w 0x395e2ad874e8d2f 0x2d7a51ac6451469 0x1d8c4bc5025821a 0x40a64628834a04f) (w 0x34b24c3c645130d 0x447888481037a 0x63a815c0170036 0x1af2816c13b0136))) (q (q (w 0x16f2817c5bd0eb6 0x9cc17250318eb6 0x40b466c801085cb 0x94c4de815b02aa) (w 0x26f62ff86130c1e 0x40b646f877311c1 0x40ce2a9801709ad 0x3db481ac7691e1d)) (q (w 0x26f41d885ff0c1e 0x208a4dec25319b2 0x1a0c31f82cb1c86 0x1da47ad4e4384a6) (w 0x18fc16588231ad2 0xb2c7f882530d06 0x94c341863f1046 0x16f24dec9bd1eb7)))) (q (q (q (w 0x147c7f8c483090a 0x19dc52580170036 0x19de2ff860f0afa 0x19143238ea91ed9) (w 0x40de6b482530d0e 0x3d6c2cf86771379 0x26f233bcf5b206e 0x182c7ea86451ac6)) (q (w 0x1aca4dec67704a6 0x5c00d851f0902 0x292e2c48a4b1182 0x19dc4de8ff31c85) (w 0x19146b1467784a6 0x102c12f8f92937b 0xddc7748cf30746 0x341400d46778cee))) (q (q (w 0x3a5409d817909ae 0x30e480681db0526 0x2dfc67282f705e2 0xeb41aa8479067e) (w 0x208a09dc2530cee 0xa4e30781db8b0e 0x1dbc46f413b8276 0x2af40aa8e931047)) (q (w 0xbd478d813b0312 0x4ee1298677075a 0x339409d8e5d13b5 0x19dc1d6825306aa) (w 0xbd631f80ba8277 0xa4c28f8d211665 0x94c1d682f50276 0x4ee1298cd90cee)))))) (q (q (q (q (q (w 0x33344c390351391 0x94c6b482f50276 0xa4e32481608277 0x10d233bcea91581) (w 0x2cce33b89db8ec6 0xfd2666c00b02c1 0x942d44ce580ee 0x23bc408810b02ea)) (q (w 0x30aa012c8e71626 0x1bb43554c2b8c0a 0x134435a4cf38946 0xfcc5794d058e6e) (w 0x5cc011816e95e7 0xd2c1f68ba08047 0x38a44214ba18456 0x191c6a24d639816))) (q (q (w 0x103e20784489c87 0x397677c805d198d 0x37d2749c2231445 0x1d7c2de4e958692) (w 0x3c6e3b488de9dd3 0x10a7adce131421 0xfa40214fd587ce 0x1d431e82c29fe7)) (q (w 0x32e423a463d869e 0x89c63f500d849a 0x40de1f4837ea06b 0x1ae2753c3a11d4d) (w 0x274c265826504d2 0x13c46da901e8d73 0x350280fc4cb13c2 0x544114d418dc6)))) (q (q (q (w 0x208e4f58019001e 0x6446f87731b75 0x208e4118015001e 0x278a4f5c77311bd) (w 0x1c3457648239046 0x3c00c8f1a9b77 0x8645055039802a 0x40f63238bb8a077)) (q (w 0x137a35cc6dd0d71 0x10ac5f0503f8976 0x15742b08e74a083 0x40477345618406) (w 0x208e81c88229ceb 0x43a773c1010b49 0x2e32087c26904c6 0x18a4382485b90b6))) (q (q (w 0x2e362a984d68e0b 0x97e4df840b04bd 0x1a1a821c6390cd5 0x1fac76c50458c8e) (w 0x26fc1d1825e9db3 0x26fe3238c8a84bf 0x1a22823c5330d05 0x1a0a37cc6f9039a)) (q (w 0x412e31f90498bfa 0x396628b863f1cb1 0x98c13383a31c89 0x399e1138e669c8b) (w 0x2dba826c60d111d 0x42c3e74b6f82b2 0x1dc556504f81fa 0x41461099020955b))))) (q (q (q (q (w 0x75a829c6470b79 0x19146cf50558156 0x416631f8d9ea0af 0xf24178844b083d) (w 0x3a3e2c88e8ea0b7 0x16c2609c1451825 0x2b543cf505d8256 0x1a842d8505f9102)) (q (w 0x8b463f46a19ad6 0x418605182c298ff 0x418e2b685ed0ce9 0x248a692c4d11a49) (w 0xec7e3506587d2 0x419e2518e3c9f8f 0x41a611583e91f1d 0x5341be8c3302e5))) (q (q (w 0x419e8338d5aa0d7 0x2c6a836c6531c71 0x320c63f506f87d2 0x404c27d4c838ae2) (w 0x173c2ac8fe4a0e3 0x15662c9883b0b82 0x157e2ad855f0b85 0x41ce033804702e5)) (q (w 0x31d283ac077056d 0x42051c0770146 0x2e2283bc6170c0a 0x18246db4b8989a2) (w 0xe0e08283829b6f 0xa5a3cec5970f39 0x36a41ee507987c2 0x19bc2a5857287bb)))) (q (q (q (w 0x8bc0a945738cea 0x7641e581de82a7 0x7be17d81ee8797 0x119a6d4c5230939) (w 0x3a3283dc3ef0442 0x18fc71c4e8d84e6 0x41fe3298fe4a0fb 0x4172840c4cb1a59)) (q (w 0x18142d744a5894a 0xdc0768482a0bb 0x362e10a8d8aa107 0x21ac402841504b5) (w 0x19d46bc856d0ace 0x221c4778e291816 0x2024407881115aa 0x197c3cb425b8bd2))) (q (q (w 0x15b42b388b11d36 0x2b5458989010bd2 0x302c78184648cbf 0x197c33a88ef1112) (w 0x17a456a8e29082a 0x19d46bc8f1c8cbf 0x1f3c3e9865f11ce 0x35f43e88c6f0286)) (q (w 0x17a4115825b056a 0x19d460d8bc684b7 0x3d8232fc5e90392 0x5542e049018e2e) (w 0x143428b8622978f 0x6f426280109837 0x33966728672837b 0x17742f88b2d0b5d)))))))) (q (q (q (q (q (q (q (w 0x18440594b2d8b3e 0x1dcc50040b38a22 0x1574583451190c2 0x1dec37883b4960f) (w 0x14444fd4f1d8efe 0x203445384e08a23 0x15c46248faa89c3 0x57c0ae8ff09893)) (q (w 0x2c09b50859076 0x422668c883ea10f 0x16b462188e31f89 0x153a7e2c5930c32) (w 0x8445d8454f8492 0x422e23586869763 0x42363a4835b0e79 0x1d4a847c65b03f9))) (q (q (w 0x2c4c74d508da11a 0x334c1ad8cb8a123 0x1c02119cbf10466 0xf4e1e987610bb2) (w 0x27a2380c76913f5 0x34847c949fb8b06 0x15ac335435b86b6 0x3d61ba80f48ad7)) (q (w 0x3b42df85d50ec1 0x3cc3b045d581d2 0x16bc2d885d10ab2 0x3ce34585930baa) (w 0x3f942acc70f1e11 0x34867e1867497e3 0x135a079c00d01e5 0x30027c9c9191b3a)))) (q (q (q (w 0x2b427e1c06f00ce 0x155c2a9909395ba 0x42560ac8e388aaf 0xaa6b0cd611efd) (w 0xae1ac823d0182 0x296a5cac1591729 0x14343304a5b811a 0x17e61b685f88cc3)) (q (w 0x3dfe39886571771 0x1d3a692c6d51a49 0x10426150978f6a 0x13d2020c4df09ce) (w 0x349a261c0830992 0x14c2e044f58256 0x18a45db4d278b26 0x42662e085bf0972))) (q (q (w 0x2012380c7011405 0xdb406f509b8c5e 0x3a4241509d849e 0x427e80d8db11916) (w 0x421a6e9c63b1ba5 0x3ac2ed50878026 0x18147b440eb8b5a 0x36fe1148dbe9ed3)) (q (w 0x3fb245fc8bf1ae9 0x12bc6f84d758b16 0x42860068ae09fdb 0x1eec72d833f1771) (w 0x427c5a34e5b8f0a 0x2442851c5931886 0x3b9447349118ace 0x3409180b29dcb))))) (q (q (q (q (w 0xecc4bb40b3848e 0x56457c50a593ee 0xf24187844295f3 0xd8c22281fa861f) (w 0x1b4c3bc41fb8462 0x25ac082898e86c7 0x4fc0a18f588887 0x4fc0a18c00888b)) (q (w 0x10bc21287ca9eb3 0x17ec28085f6a14f 0x17ee2ce8b8e8bef 0x23622cec59d1749) (w 0x33141b14b8f8ec6 0x2f525d2c0770da6 0xa2438e4bd58b32 0x252410a89ae8e3b))) (q (q (w 0x33167f286a29293 0x2afc854cc891335 0x421a501ca7f1406 0x16542d885ad0c0a) (w 0x23b609088ec8b63 0x3a1283dc34f20f5 0x2012742c4830902 0x118c3cf83250a4e)) (q (w 0x149e6058e2908ce 0x3bd24dec2551379 0x39f277ac2410816 0x3a246dd4e7d820a) (w 0x612744c70d1e12 0x40e4566415782ae 0x1c3437286a4830b 0x365a134c26904c6)))) (q (q (q (w 0x149433786730bc2 0x40e63b489a29b2f 0x1702855d0631009 0x184c72d50ad89ae) (w 0x17f430489c8a15f 0x420e1319082a163 0x23b284ac6532129 0x90c62248ed825a)) (q (w 0x42ce3098cbe988b 0x4162822c2532089 0x1b944fd50598b32 0x2f1e2cd8bc693f7) (w 0x1c7a2abc6570aad 0x3cf4627471f8c36 0xc463098310989f 0x15824e5c6cd1395))) (q (q (w 0x15f452545618cba 0x292e32b90928afb 0x40aa174c6e505d1 0x99480f4f3d8a3e) (w 0x407e3628e8c84cb 0x16aa512c34f1449 0xbac74a45ab869e 0x31261148c4885d7)) (q (w 0x320a4e7cd67139d 0xbac0f54c83845a 0xbae70c8d6283d7 0x149a185c10d0615) (w 0xccc06545279c32 0x2ac26b1c0df01ae 0x2a9a70cca6f0d8e 0x365274acab10d82)))))) (q (q (q (q (q (w 0x1b1c50b502b8b1a 0x43450246c7941a 0x12e477c4a0592ee 0x424e25085589df3) (w 0x1d3435b832f17a1 0x3cee3c58f3a97a3 0x3652484c3ed1211 0xcbc35b50b5938e)) (q (w 0x158a197c75517d2 0x128479e50b78af6 0x1ab48408d2512ca 0x17262e4879aa103) (w 0x42e62c3857b1545 0x392a85dce13150d 0x42f60ba81730292 0x3b1276bc56d1dad))) (q (q (w 0x1bc03387d31c96 0x1c5c2a24ec5a17a 0x129c35350bd816a 0x56c47f50bf8dae) (w 0x4a478248ff82aa 0x31363008c4ca183 0x37b2861c6471b3d 0x13a45e84ded823e)) (q (w 0x1a2c35a828b0506 0x13a636a8f0915da 0x2f461d2840908e9 0x335e324904719ad) (w 0x184c3448cdd0af9 0x92c79c457d8496 0x184c79c50478c26 0x3d967b28a88a18b)))) (q (q (q (w 0x19147888dfd0df1 0x277435990a3168e 0x1be67b282f50c26 0x15dc33f90330b79) (w 0x1d5c3898f110c8a 0x7342bbccbd0f5a 0x32f67b282f50c26 0x1a2416585871e21)) (q (w 0x3d9417a8613197a 0x7640788a8c997b 0x37f6324867b15c2 0x1d5c6fe8ddb1c61) (w 0x14d429b85810f4a 0x14de28682f50c26 0x27cc7bb82731f31 0x26cc55984330de2))) (q (q (w 0x81c11a8647021a 0x3e84344867f12e2 0x1dec823894d0c26 0x104451883d91eca) (w 0x1be453c84171402 0x28063228a588df3 0x184c37c85371e22 0x15dc65e8f6505ea)) (q (w 0x14de7b2861305ea 0x376c2de858109ad 0x15de3ab850d0cfe 0x14dc5578769142d) (w 0x13946d484e28a6f 0x19541178fb28b03 0xec43188a388df3 0x36a61d58510997b))))) (q (q (q (q (w 0x23426fec6432091 0x3d9629985fd0af6 0xb2c468863f190d 0x321a7ccca1f0d06) (w 0x3e640be867b1916 0x1dfc50f8f650b0e 0x3c761bb8f1c990f 0x1a1a7b2c45702ce)) (q (w 0x322c3bf817d190e 0xc1414b4c878c8e 0xdec594839f0322 0xefc43187dd037e) (w 0x215c42f890f0416 0x32f41398a3908a6 0x295c55c90a50762 0x267408889bb12ee))) (q (q (w 0x13b4358437b8842 0x2a9c00f837b0f06 0x1eec6cd851b067e 0x1e2c09e81550f6e) (w 0x313471c8cb11b3a 0x14cc2ab88d1212a 0x279c34186870bba 0x25dc6438a810c8e)) (q (w 0xd3c50489f686f7 0x18c45aa888108be 0x26ec4a9890f0856 0x8ec128899d1472) (w 0xdec103824704a6 0x8ee4bb8c871502 0x2a9a01ec03d10bd 0xec6139837b9b36)))) (q (q (q (w 0x30841d88c3f13ed 0x51462f880916aa 0xec64ce8f651472 0x23441dfc5570d0d) (w 0x40743008611049a 0x155c84544ed8c8e 0x6f435888d10f7a 0x1dec3bf86090bfa)) (q (w 0x2a04851901b1b62 0x3d9451c84ed0762 0x107a1d8c64713ce 0x1a1c1cb81f5200a) (w 0x1a842ab87590f1a 0xacc46887b70f7a 0x413430485fd0d62 0x406c6458db10fb6))) (q (q (w 0x191c4f385932146 0x1a863bd851116f6 0x1dc69f8d9b1a61 0x27dc3f887db94de) (w 0x2a04288877f0752 0x81c2ee88578d42 0x1a84540899d020e 0xbf480e900494af)) (q (w 0x3644078833f035a 0x37ec3db87bb03e2 0x234471c85990f16 0x191c33f855713ce) (w 0x6b63238e1c81e3 0x191c33f858701e1 0xea414783970562 0xec400583c90a22))))))) (q (q (q (q (q (q (w 0x287c0b0900508a6 0xcfc0fa846b1376 0x5f43dd8d9b12ee 0x1dfc3ab859b15ba) (w 0x406c2e190531dd2 0x41c4ce41f18c8e 0x27dc2ee86110fb6 0x2a043a186f10cfe)) (q (w 0x1edc3bd86b11b62 0xac60f882070c8e 0x25dc6d4823b143d 0x8ec3f882b08477) (w 0x8ec1d88a568563 0x26ec0b081ad1e96 0x1ac43de8a1f03ea 0x376c3bd8d110fe2))) (q (q (w 0x14340f882b10eae 0x6b611d81670c8e 0xe5c558875f1711 0x41843fa826b053a) (w 0xea44fb8071069e 0x14443bd877f0d7e 0x287c0a28f650856 0x155c34382070476)) (q (w 0x254c4dd864711a2 0x92c11a81cf03a6 0x234451c85570d0e 0x73e323860109da) (w 0xec47b28af70d0d 0x189446886a10aae 0x73c50f823b0cc6 0xec428841f18c8e)))) (q (q (q (w 0x8ec3d78b7b0fda 0x8747b288568563 0x2a0408382b11472 0x287c0f8878b0bfa) (w 0x8ec2ee81cf133a 0x73c0788682839f 0x14cc34340f18c8e 0x3c40d681cf8d06)) (q (w 0x315c55640f18c8e 0x7c63e18ac2835b 0x3382078cc5b01e2 0x4094553423b8da2) (w 0xbec57a83988563 0x176a17dcbd108f6 0x2f3219fc1a50c02 0x1f8a1d8c5950bfa))) (q (q (w 0x19543dd44ed869e 0x150406d45db8f16 0x16542fe8afc8a83 0x1ac680984f28d43) (w 0x2ac43a1c773143d 0x13d40178e6a8f87 0x8dc0ab47db825a 0x1f8e31c886a82af)) (q (w 0x2a823f6c15b1c7d 0x18e445848578746 0x5542cd8d1091a3 0x380c1d58abe9377) (w 0x10241d282fa8757 0x10e454742fb849a 0x1454282fb13cf 0x27fc07b868f055e))))) (q (q (q (q (w 0x28ac083898f021a 0x105414b8c9685f7 0x17942ba839c93ef 0x66c280c5050a02) (w 0x1dc24786d10422 0x204c72588c3020e 0xd3c08580fd1802 0x5142808d4a8337)) (q (w 0x123c1a7819b02e6 0x392c46181071022 0x42c07e8c011026 0xf1c23086d100ee) (w 0x145458f0b13ee 0x2224347902513fe 0x1b4403b883d04de 0x290c827810b01fa))) (q (q (w 0x27dc508419b9422 0x290c827819b07be 0x1dc41e826f1516 0x66e08580fd0da2) (w 0xa6c1cf845b192d 0x66c50881490fee 0x20f440888690da2 0x1a1c326843c8337)) (q (w 0x164479c86110c02 0x8444a3898f135a 0x5d47338207043a 0x1454280770336) (w 0x2044347902513fe 0x251c862898e8337 0x5d47338207043a 0x27fc0028a8500ee)))) (q (q (q (w 0x2a44408868f204a 0x2d244c7426f8336 0x2a4413780f7020e 0x1454282af0336) (w 0x66e347902513fe 0x263c0028b491509 0x3dc086810713fe 0x3ad2137c68f055e)) (q (w 0xf1e81289ff16f6 0x28ac0cd88cd1965 0x2a4413783c7878e 0x300477e8bf484df) (w 0x214c60b85490092 0xbec0cd88ab119a 0x2a2c52180fd0216 0x3d1a024c26f091e))) (q (q (w 0x235a07ec4bf091a 0xd3c069410b9c96 0x211445d8575044e 0x3f4085804b091a) (w 0x214c60b8e9b0a92 0x1445588cd11f2 0xf1c17d80490336 0x1dc81289ff04de)) (q (w 0x1b443478a8b1486 0x1dc5644049891e 0x1c1c82f846681fb 0x2dda085c34b07da) (w 0x150c390419b8b1a 0x2454493426f863a 0x8ac6e842fb8f36 0xf1e25585b4863b)))))) (q (q (q (q (q (w 0x336a18cc3670631 0x24c22a445b846a 0x187222ac5c3099a 0x2e8a246c50d0a2e) (w 0x14063ad8e3d005e 0x8941f785f11631 0x150e2168e208a0b 0x15d647288e71dad)) (q (w 0x241428587091c65 0x13f636984fc8c9b 0x3152383c0ab18f1 0x50c72548138be2) (w 0x22c47e1817502e6 0x3b5c4888d7d0a16 0x48c30f48459af2 0x22ee29386748c3f))) (q (q (w 0x1c02422c2131089 0x40c471645118a22 0xab602882ac8e03 0x3b02461c06f09cd) (w 0x147c0de455d8aba 0x102c1ad81ee91af 0x192c66a41ef86d2 0xffe1ff87a6922b)) (q (w 0x1aa23d3c8570a21 0x309428848578e1e 0x27fe7378a8893ef 0x42d252bc11117dd) (w 0x3932556c58d0dba 0x2c741bf4ac98b1a 0x144257ac11107ce 0x192c21e4af78816)))) (q (q (q (w 0x1245394b198c82 0x416482b80168093 0x1a2c36a8ad8963b 0x2d262f58a809653) (w 0xbf2380c4cb0e01 0x195c6c14b77879a 0x305e30483c697a3 0x1442610c15b0735)) (q (w 0x1dcc50749df93be 0x2c3e32d8b0e984b 0x17a408682131b0d 0x2bcc6198e7c98ab) (w 0x317e43c8a0c98af 0x1dcc4b84c798fe2 0x325e4b08861190f 0x41457981450079))) (q (q (w 0x32ce0868c64807b 0x1a6638186990705 0xcfa42dc85b0705 0x6a45a0433f8c86) (w 0x1a0a0d4c78b0ca2 0x224a321c24d0c1a 0x194471c452d8a5a 0x4b43048b309127)) (q (w 0x132626484f09663 0xf5a65ecc5d1921 0xf5e17e818517d2 0x335608c81551aa5) (w 0x244c589810d1ced 0x33865898e7699b7 0x2652688c53f0e41 0x1d944b84d318eca))))) (q (q (q (q (w 0x6ee3b381ba9a97 0x34b26a9c76712d5 0x173c3444d2d898e 0x1d9c4c74d7d8d0e) (w 0x23863b288e09b07 0x2a226c3c63f1605 0x40042d04d9d8ece 0x1d5c2ec83d50b66)) (q (w 0x18bc28543d583ba 0x16ce1d589768b43 0x26322ecc2872181 0x25826d8c5e90be2) (w 0x4241864e1d97fe 0x38b61ed8ace861b 0x38e62188f271fd5 0x422cec59d0035))) (q (q (w 0x3c454d44ad895a 0x140e28189829c7f 0x292a726c27313a1 0x1a2239bc73709a2) (w 0x20b445545898b12 0x22ae03a822d1eea 0x2e4a733c3ed1091 0x19246dc4b938866)) (q (w 0x39de709898e9b73 0x28bc5149025144d 0x41c10e8d3e9cfb 0x12642d94d3f8bea) (w 0x2fd2205c3d90816 0x126642f88cb0bd2 0x171274dc3e91311 0x264a760c4d10cb2)))) (q (q (q (w 0x310279cc98b204a 0x426409e8ce50e0a 0x14288470580ee 0x4345939034800b) (w 0x310673e8962964f 0x31e273ec4330c79 0x3d1e2888961204a 0x3d2e538902512f1)) (q (w 0x27ba4fcc9f91552 0x3d1e1d783a51e8e 0x250c2ee8703172d 0x1f7c440892d0f36) (w 0x2e5e1f4858d16aa 0x3f27b2c2111fb5 0x17745fa4f758c76 0x3e6683b8c4297eb))) (q (q (w 0x3ece39684d10d75 0x12127edcbff0009 0x3fae0c3861f00f2 0x20fa800c4151a69) (w 0x41dc1e350139f32 0x7cc0ee43c78022 0x2d630b80b503be 0x203c56a88871811)) (q (w 0x13e20f9c3ed1012 0x302627b86bb1fde 0x34da7f7c65b2109 0x3bac341501d8b0e) (w 0x1442775c9851e56 0xfc483c4cbd997a 0x38944515035819e 0x377e0ac8ddea08f)))))))))) (q (q (q (q (q (q (w 0x32666508f131931 0x328608081132069 0x41ba789c59520b9 0x8945b0504984e6) (w 0x304228820096c3 0x23d461390548403 0x114608e81a10402 0x8040eb80ab11e9)) (q (w 0x23560a688d483af 0x3022483c011120d 0x39aa604c04f00b2 0x36966d281351f8e) (w 0x3f1e51583ef131d 0x1622024c049150d 0x51458245898496 0x241e00b8906960b))) (q (q (w 0x30cc13b504d8b3a 0x414e084806f18e6 0x5260a4829b0145 0x167214dcf851215) (w 0x1b414d437586ea 0x2e847b7459d8212 0x9cc824814901f6 0x33c03b86d11f82)) (q (w 0x3f0a0a4c22b20a6 0xa6a7b7c17301f6 0x3ec81a429b80ee 0x514109829b0146) (w 0x2022051c8091312 0x28c637429b99c2 0x28e0a282130b3a 0x167608688091f55)))) (q (q (q (w 0x1f3483787031d49 0x2e0c3cc4ea587d2 0x2e0e7e181728f33 0x1e6608283f30f31) (w 0x25c27c2cf671421 0xea42884f799ef2 0x26c43248a868753 0x299c3b58a70a06b)) (q (w 0x1a1c1238624a0ab 0x189628b850d0cfe 0x16fa393c8610e4d 0x2bca82bc59b02ba) (w 0x2f82579c3f31716 0x57c467505d885a 0x1dac518415d82ba 0x16263088588919f))) (q (q (w 0x1e1c30180eb0b5d 0x27cc3b989ee81d7 0x194c0d549f390c2 0x102428841ab8b32) (w 0x194e1d285108813 0xe32111c2231785 0x31e426d860b0626 0x3f942d64313874a)) (q (w 0x417e2c98a34874b 0x41863ab878b00bd 0x1d3a6a3c1591a8d 0x49c5c85079981a) (w 0x9241b68e06a117 0x27cc3b489f49c0f 0x1f1e3e3851093e7 0x27ba4fac65d1fa5))))) (q (q (q (q (w 0x13146ef49ef93e6 0x377e36e8dfe93e7 0x11d623c8fe108e9 0x31dc06a80531719) (w 0x22ca63bc55d0156 0x37c47f684ab1ed2 0x22ce1189077014e 0x3512293c5c90a4d)) (q (w 0x128c7684dff8842 0x3da636e902a9da3 0x2dd2099c1330a21 0x37cc3dc4fd38b0e) (w 0x196c1c34df38e66 0x31ce7e18c72870f 0x41925adc3e916b5 0x4942884fe18bd2))) (q (q (w 0x8140e28202824b 0x145c3288f92838b 0xdce1b985109f27 0x305a7f6c5e117c5) (w 0x1b543a94c178256 0xe8e1d18510a057 0x419610e81050601 0x70a84ac5572089)) (q (w 0x20862fa8d6f1042 0x1442209c4130a21 0x9f42884287850e 0xe461c8851084fb) (w 0x14421cac3950a21 0xe4c2884acb9596 0xfee1fd85108727 0x1442203c4070a21)))) (q (q (q (w 0xe5c288412d825a 0xe661cc8510872f 0x144209bc377026d 0x474288412f825e) (w 0x46608c8510823b 0x1442090c1210a21 0x4d428841298252 0xe861d08510826b)) (q (w 0x14421d3c3a70a21 0xe2428842818502 0xe2e1c585108713 0x14421b8c3710a21) (w 0x100c28844018802 0xa0e14185108807 0x1442144c2890a21 0xddc1dd428b8516))) (q (q (w 0xed61bb83b48777 0xeda1dcc3770771 0xddc14643b786ee 0xa461bb8290851b) (w 0x144220bc4170a21 0x2d4c2884afd95fa 0x309e613851096a7 0x1442674cce90a21)) (q (w 0x33fc2884cf599ea 0x3296652851099ff 0x144261ecc3d0a21 0x33bc2884bc19782) (w 0x343e687851099df 0x144267cccf90a21 0x35642884cfd99fa 0x214642885109ab3)))))) (q (q (q (q (q (w 0x14420b4c1690a21 0x2d942884d6f9f4a 0x215642a851096cb 0x1442052c0a50a21) (w 0x2c242884af195e2 0xf8e1f185109613 0x144270dce1b0a21 0x2684288401d803a)) (q (w 0x2de65bc85109343 0x14423a0c7410a21 0x9842884aa19542 0x223e447851084c3) (w 0x14426f2cde50a21 0x2d0c2884c5d98ba 0x37a66f485109687 0x38f25f5cbeb0a21))) (q (q (w 0x141c2884e3d86ee 0x38d671a85108a0f 0x144253eca7d0a21 0x36bc2884e979d2e) (w 0x5960b285109b5f 0x144274ece9d0a21 0xacc2884ae595ca 0x397e72f85108567)) (q (w 0x144220dc3770835 0x207c2884f219e42 0x21d643a8510903f 0x257a597cb2f0a21) (w 0x3cb4288495f86ee 0x23d647a85109e5b 0x144261ccc390a21 0x3d142884f199e32)))) (q (q (q (w 0x3d267a485109e8b 0x144259dcb3b0a21 0xddc38d46eb8dd6 0x3e2e7c585108e37) (w 0x1442174c2e90a21 0xddc1c64fa59ffa 0x3a9e7538510871b 0x14426a0c3771a81)) (q (w 0xddc68c4e459c8a 0x3c1678285109a33 0x14421e5c3770795 0x1e742884b7b96f6) (w 0x2cf659e85108f3b 0x280a7fec3772111 0x3bd42884a0386ee 0x28161bb8a049deb))) (q (q (w 0x144238ec71d0a21 0xddc2d84ad995b2 0x23b647685108b63 0x1442843c377210d) (w 0x13a428846a18d42 0xeae1d5851089d3 0x140213ac2750a21 0x39ac288450186ee)) (q (w 0x422686085109cd7 0x14423edc7db0a21 0x176428845b38b66 0x7be0f785108bb3) (w 0x1442833c37720cd 0x2cc42884cd599aa 0x102e20585109663 0x1442594cb290a21))))) (q (q (q (w 0x11442884c999932 0x75e0eb851088a3 0x3b42288cda50a21 0x11fc53f437786ee) (w 0x369634590be88ff 0xb061608cc309c9 0x2a4a661c26d0709 0x14c43554ed19642)) (q (w 0x22ba298c70f0ea6 0x384c4d648af90c2 0x1e341b88760935b 0x42961358398a133) (w 0x32b66138cad11e9 0xe5a85ac42b08c9 0x266a200c3710802 0x174c0d850bf849a))) (q (w 0x33747aa86888ba7 0xe927aac9871a5e 0xac4fb43a58b26 0x416c23783408057) (w 0x17bc2f7083e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,8412152194057900466201),(3,8228216236355917185054),(4,4685968444011913281567),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,959348643239198748),(17,1261025489527685125),(18,13023815693936053395461),(20,128450877253388956818538501),(21,4219246335433220278669468278857780),(30,309501634506863773921598185480),(32,6653437518339196800118881595760708),(33,4685909879624235917343),(36,68916667879307815548166169),(45,628940642682630719701058314375),(47,76170591758968490734878868),(62,1044945627757289607),(68,2398355975300804935697),(74,9150490359409638965264),(80,24483625863555102978187268),(81,20771337619650504671431755893536186393),(82,7859218300091715706932),(89,8301958157964865118341),(90,527424421231330254857652379796),(91,12986944728738130567197),(92,140204712927439),(93,139103322226907),(94,7637744768021773295756),(103,67),(105,257506036793998641153001570312),(117,626464763342024317485643481222),(120,138555177050236),(121,69823915677937124003561619),(122,7748474768760792842387),(126,240188780772654411993527296020),(127,1071983720276877513),(133,37782658519626953905217568),(135,125908377215139),(140,84122639949876),(142,86321663205428),(144,117107988783156),(146,86321931657268),(148,84122639835188),(150,117108257234996),(151,86321663090740),(153,117108525670452),(154,117107988668468),(155,5756068780064155664437),(157,1139534415212847257),(163,86867257270295),(164,20771337619650504671476792990126907417),(165,10330568516987066195975),(168,12987070831177568526368),(169,8191345248066774179987),(171,6789117975588439728263),(174,7932964730244871258176),(178,8265100717856723771444),(180,140204712501300),(182,227806659411078104409348145160),(194,1148524020670759033),(202,2150128559605231334346751075393563),(203,13023964332519596982357),(204,19647073881740212246355976),(205,1148541613527785625),(212,5172559208745083154613084496306308),(213,9224362949183750496415),(214,103064062397431580375326742),(219,262463237744553761983627837444),(220,99139259467444627830022169),(221,15436791929),(222,8043748802220925706402),(224,1148548762098712766),(226,67102393467518591308046478),(228,1711436583582441549),(231,123709957972128),(235,347124904149734410570257239487897364734004),(237,1013430876196315289),(241,12987070831177568362525),(243,86440004095051986280595478),(245,17614096561584327188257083269163991089),(246,1071984268623061157),(247,9334921797192064974900),(248,17047715964),(249,10367633169960086642720),(253,477898356109135971996419629198),(254,9408839382822892593309),(256,77077212143019243320066193),(273,37782510945682611572547601),(281,869295894025199773),(285,89464237222577361335427080),(287,1013431976714297489),(301,20771337609743357579739415999789916185),(303,1139516819536814132),(304,9408978994413287260212),(306,574474001627545014367587459225),(308,139103590490275),(311,138554371768461),(314,1130504672546816052),(315,1387164214124249093),(316,881501563393400291938766487556),(317,49187358565167906820731697376048496644),(318,95119098552372),(320,92919806599220),(321,125905424130100),(323,95118829854772),(324,125905692565556),(325,125905155432500),(326,774711505958502453),(327,1026915284316102788),(328,1026913085091250229),(329,68010305569537258440245382),(331,2150098843603716459575852614696964),(333,1265580221278101524),(335,154487558414404),(336,10847144912193109417990),(340,9408879931166014644392),(341,126455112851590),(342,126455515504777),(344,623990693146725068796143673369),(345,7859209280796557885492),(346,983009019136208714960300400665),(347,62644372528673860516952405679890702344),(348,269902968788186869195566759980),(349,10921215611965601529864),(352,446499651663900788226638423720145010892808),(354,711654512695975969),(357,123709823770784),(360,9408852905719624155286),(368,21542936680),(370,31133566403654605366173704),(371,207993875794555023565875363844),(372,77078356084374783311233076),(373,980563370873363775201135149088),(374,29319919473846178935898120),(375,311992928758686608703401328670),(378,139103322202327),(379,42374254122180900571708623038769758350),(380,1148557006153949346),(381,563016480854868028),(382,102266259734690),(384,96725429056282854917668884),(385,517249969057446105599272303691146228449284),(388,1878069770264682541),(389,1878047778421514265),(390,2150158270771006118239077379776518),(391,105016045478050),(392,9335065917328412917917),(393,76473745582601029757116584),(395,9335169515514951745656),(396,102266460979345),(398,106390084249001693230407705),(403,99135754568056224505602065),(404,12885893184),(406,127558852305022),(407,631425288912419899384035377314),(414,122060220211335),(415,9224385467181551575197),(422,25692072022796618007052313),(424,32038674262801896899411984),(425,1148548759816642722),(429,1139536612759576738),(430,10330361346456203501573),(433,206716306792489),(440,12550823988),(441,12013690932),(442,1017926779175133331),(443,574473397349116154738472329269),(445,138555176222820),(449,11363757328497979400217),(451,1148536114023514271),(452,103915862663220),(453,98417364869172),(454,626466576952114662815959556149),(455,1134960438653132854),(456,846777896962129972),(457,846777896961998900),(458,828760198978109492),(459,846774597487591476),(460,846777896022474804),(461,1040449725516660871),(462,31435465893739874790965256),(464,106115288604724),(465,106115288473652),(466,8449599697538193727694),(467,101716168220724),(468,136901614182452),(469,138548733771828),(472,1031448024424554697),(474,864792844556238901),(475,1116998273120665653),(476,1116998273120534581),(477,1116994423688986677),(479,9408852909568250470560),(480,139653278367799),(481,12885745728),(483,8043739796118229385349),(485,5111711971772292256281481385705525),(489,9372081020809457844379),(490,2799066147986894791331911815439690567355891852),(491,5172492350612421461391375986802809),(494,435579043268545366038795617218795504050182),(497,77077212206070737614905396),(501,11806208965891655467037),(506,1589788262325731336),(507,1878054376631935001),(509,106115557187636),(511,76473782525626025237815458),(512,842263300809064500),(513,139100906020916),(515,106115557072948),(516,106115556941876),(517,3914973033226596121040262485237784),(519,9334921801041160978591),(521,103915459944500),(522,14905446628855839596585),(523,139100905775156),(524,1139514621251829917),(525,864795044049289269),(526,1148548761762881695),(536,11806488200064071442464),(538,16644038776),(540,14362288214),(542,981902380337037398),(543,1148539963723579554),(544,869299739899117598),(545,7895909108658213396501),(546,2150098845719631791801134525636612),(548,869299742987010207),(551,1148522919883980959),(552,5172564143276018035603335202086964),(554,549710364621833915466157047953),(556,1144034165945630775),(557,1013424279126270109),(570,9334921800491069620384),(574,262470492295739760873408970758),(575,116556286443604),(576,887298196832829572),(577,896305396087570564),(578,950348591616016516),(579,124804368744580),(581,16711983305),(582,1135030266232471759),(586,77078171553884201188122744),(587,15436611648),(588,11400650843037771669577),(589,11953940561512800755716),(590,11953940565911115702276),(594,959382182840967301),(598,1031444175261311109),(600,954875284611965060),(601,1026932878649892996),(602,1026937276696404100),(603,70126110207819738898301060),(608,16711147574),(609,69218862422775455957721223),(612,8560226112736668975239),(619,1035941177416278150),(620,1035945575865442438),(624,10367430497531830239240),(628,8781713155606768681012),(630,257511175503508768520681955336),(634,959382179619610757),(638,99136381680793537099407385),(639,12986944719391476154397),(640,4706086068968265568331063597539381),(641,557131355138412077890201370652),(642,4612122911576070422557),(643,968391031362986036),(644,5030552625516973389041000359534712),(645,15053020595190753755202),(647,923326993851793540),(648,990909028358987828),(649,9408879921819226218658),(650,932334193106534532),(652,9408974512256620175567),(653,986377388634980484),(654,1013431975707672733),(655,119860593524899),(658,1585320401457225760),(659,517282369375194297971451155817807286337568),(661,871608923411475771952847912968),(662,4021840607618468773892),(664,1044961021390094500),(667,1139537164662710374),(672,66800826302577616448790670),(673,96718751479049958212427805),(678,7121127828872801714200),(679,869298094524833937),(680,871608923411475773052359835680),(683,140202162659535),(684,127008962617540),(686,126457260597391),(687,131406069620886),(688,77076954032733892203765910),(693,12986944728738600443921),(697,871611341004838065631303827472),(698,37782658542155949306093600),(699,75868581696523863821312205),(702,9335065929421228744788),(704,6653432566578965862610439078215684),(708,123708816728209),(718,125731421515212475276140561),(720,1010191112170186327141122588703),(725,2398355975300804952081),(728,8080633278767754698805),(729,138546787024920),(739,999917329072046230),(740,1711436584253612092),(742,257520848017045989606123896840),(745,995397782834741403),(746,8338914727846705537171),(747,1004404982089474194),(748,7121289984299857125428),(749,140202430939295),(753,136354877923448),(759,10330415394599735599109),(763,12839492374438441811996),(764,869299194304897169),(765,1017935026518900883),(783,5903665252851260727429),(784,1135030266232471708),(786,76170628670470486773850265),(787,23690420328),(789,2150175607069896720337864199553028),(792,1387155418836803613),(798,2109551357672841624852033526038545),(801,1013431976244813981),(806,67798335410197147198151780023988142124),(807,1148541613997547665),(809,136902151184436),(815,14020088499304699371552),(816,1144037465621373086),(818,8228216240753963761694),(820,108312969494662),(827,17047683198),(838,15436906723),(840,1040453574143418569),(843,1878060425221546052),(844,4807240592208833571637136569114649),(846,1044949476249747589),(847,9335174023513430991036),(848,1013430326977044532),(855,139653412601911),(856,8043685748527271575685),(857,1139534415213011140),(860,127007083225174),(867,1035937873579024438),(877,128108607766600),(884,127007486189734),(885,136904566972468),(892,77077101530108245583274134),(893,9335083936125573103778),(894,1139534415213011077),(895,15089914069593136472110),(896,8781695141207789461705),(898,4361238031037259339522879969820697),(899,7674624745370176069774),(900,1639370194458083372),(901,17047535671),(908,1139548160047816861),(909,626467786025566774629265080373),(910,8449626711987856973876),(911,9334975841486903722141),(912,1135037413527748780),(914,19647332235236435579551764),(915,139654687866935),(916,9408879931166014644374),(923,140203236450511),(925,1148541613930717359),(926,1144045712428351662),(928,9408978994412817498164),(929,16912449639),(930,1148546011037573282),(931,14362280022),(950,208924121587804),(958,2150158270771006118226982751887364),(960,136904567234744),(968,126456656355462),(972,563009330606219289),(974,117111142899764),(979,9408708761391134351412),(981,1139540463332327612),(984,15975119076206586167301),(992,563003284097843229),(993,16913318012),(994,402911604467305548626650698080924291088388),(995,846777896961876020),(996,3449113),(997,1751958533056086060),(998,4612172442925433061408),(999,1823994134176776196),(1000,10330559509787811454981),(1001,1842008532686258180),(1002,229254349103172),(1003,229252201357332),(1004,563000536661000252),(1005,7859141721853539688500),(1006,3514653),(1007,3547445),(1008,38387453479834795660148768),(1009,1002763471934474052088797610015),(1010,9335169515514481582200),(1011,7674750867053080666247),(1012,74961333834901890245099640),(1013,122408425186410819356295234),(1014,7933005276386017091719),(1015,257515709381282286892631638024),(1016,2040009),(1017,4464580475937112850464),(1018,18740379517029239962648584),(1019,10330424401798990340103),(1020,136354877866039),(1021,3350805),(1022,869299194304913553),(1023,1013429776952918153),(1024,3252503),(1025,927837191354343567),(1026,262470492037476332793191841836),(1029,436900846605934617),(1031,3514649),(1032,3547417),(1033,12987070831176628543513),(1035,3318043),(1036,954848886466486293),(1037,3416349),(1038,27807507699133690547486740),(1039,9408839381174766108724),(1040,37782068079683264107937804),(1041,163),(1042,3514655),(1043,3547423),(1045,3350821),(1046,8782540869556344792471200375939080),(1047,3252519),(1048,2213847997219260776468),(1049,1040449725382860936),(1051,1117012568382709880),(1052,3481897),(1053,8523395679379461947524),(1054,3547433),(1055,8412674679794329354372),(1056,14352044320389790793794),(1057,1783483730447679532),(1058,7140101458947501073167453675315225),(1059,1819512527466643500),(1060,1842030525603495980),(1061,14794766178158820032578),(1062,702640713217089569),(1063,12130544221903226470881691335905116169),(1064,7932667473422172209204),(1065,99135643833552435346219033),(1066,1026937826451808308),(1067,1031448573240705188),(1068,17047404670),(1069,4612122896730717134873),(1072,2040039),(1073,3383607),(1076,3547447),(1077,14942340130748496445506),(1078,68916815457832183499653268),(1080,139103590383803),(1081,66498484090639526938181777),(1082,9408979010354259681332),(1083,4464580457792821968916),(1084,136902620020791),(1085,140204511314095),(1086,176477790969924),(1092,3547457),(1093,1148524020469325969),(1094,1040449725718405270),(1095,990910129816969268),(1096,3252549),(1097,140202431144086),(1099,139653278392420),(1100,139102986444973),(1101,8191322758106250936466),(1102,140204712829133),(1104,8227810860160369786912),(1106,3449161),(1107,3481929),(1108,3514697),(1109,17281931519695260432695030251784413201),(1110,140204712517791),(1111,136903559659575),(1112,14610298737421724516418),(1113,4361245489508903837087314719416453),(1114,3318097),(1115,3318109),(1116,17047691318),(1117,4237620758465098451033610514185888561751359520),(1118,1265545583842869270),(1119,65803925514002631188444720421774032925),(1120,981901280825409620),(1121,99135754491495030840303621),(1122,229254349103124),(1123,13134536690777708732457),(1125,3514709),(1127,126456723136576),(1128,980480551227337207140613373983),(1129,8486403073003550941265),(1130,963857185367072791),(1131,8043748803320638677191),(1132,1143994578694602878),(1133,1441187618040832017),(1134,2555846082063747991168796903096350),(1135,80273342496822),(1136,1035908187637710969),(1137,1067478469435760772),(1138,1878069770868924493),(1140,11437274089914821238809),(1141,3514721),(1142,959348643239198744),(1144,3416421),(1145,37782658488106155097006109),(1146,77075441242078467832651828),(1149,7674638256168252850309),(1151,8265109703064537825376),(1152,1044947826982125741),(1153,9408902454662783434928),(1155,981900731069595794),(1156,11806479192864682352657),(1157,1387164214124421140),(1158,9408979012006949699732),(1159,1134992872366907445),(1160,12986944720490987782175),(1162,140202833731744),(1163,140204713033918),(1164,140202431144134),(1167,1387164214594281513),(1168,1026930674324283433),(1169,229256563753020),(1170,1031441426616492168),(1172,1265580220472336404),(1173,562996686692261908),(1175,2398346974700163596320),(1176,1031448024021803144),(1177,32644834507266018540814344),(1179,9408807866424211587205),(1181,1148544913740734662),(1184,309521583554013555853260726297),(1185,1711436585125814325),(1188,8264852992934283845665),(1191,1076486768202145926),(1197,549710364806472495737670254724),(1198,833231906056503320),(1199,702645110458195989),(1202,1040455223679312073),(1209,106390084249006641368277023),(1214,1531274456545304595),(1215,12986944728737324933137),(1216,8412399899736201928725),(1219,1013428127551529120),(1220,1878056573977665577),(1227,1148545463832068262),(1228,1035950524204638342),(1232,631407757753825333615898296372),(1235,9335178504569244393604),(1238,14362591262),(1243,139105000005852),(1245,1148541614467260563),(1246,1013428127551463569),(1247,1148541614467752086),(1248,15089819494550180372486),(1250,4612140932572992053308),(1251,1148544911525945506),(1252,1117012568181407864),(1253,99136381775375726545518600),(1254,869287647755051080),(1255,569517405582612531626422485140),(1256,1878060425221546020),(1258,1071984270032773325),(1259,1035953266741813289),(1260,1044962122310688903),(1261,2031743),(1263,77078282130749906077515828),(1264,1040449724912705683),(1266,1044961021390258340),(1267,16644751446),(1268,1044961021591658672),(1269,80273342496871),(1270,833250051756556328),(1271,1376296),(1272,3449173),(1273,968387732828315801),(1274,77076658808251026444042385),(1275,869298643609600052),(1276,628942456108145531304272371765),(1277,125907840344240),(1278,9187433413538822389784),(1279,9408979005958091751510),(1280,123709823836367),(1281,9298276022415904407605),(1282,9297843628468399939605),(1284,16711491737),(1285,4464580475937247166496),(1293,18135842793220184280825864),(1297,4612122919271846379549),(1298,31434469571377318393446417),(1305,1711473419906539573),(1306,1013428127752904905),(1312,9408979010356273168542),(1314,1004420922859765790),(1315,1878069769794920477),(1317,1148548761293283526),(1318,954875284611965093),(1319,1026930674324283446),(1320,4464580457792821952520),(1322,1116972980930379896),(1323,102762421323924269041098781),(1324,123709958095055),(1325,7785431311701242953865),(1326,140202833838287),(1333,69521167673658758919274630),(1342,77075551877505264414498868),(1350,1035946125218201747),(1360,9408708773485896532020),(1361,1026940575633997924),(1366,9408879932814342496418),(1371,1022438075987951764),(1374,828750302635262087),(1378,11806208974138932191261),(1379,2892057),(1380,69521536626555181174628521),(1381,828757449729155124),(1382,1148524020670759074),(1383,1387155418501259289),(1384,1148536116574019782),(1385,62870636653085369849487496),(1386,3416445),(1387,194072191664188),(1388,1044961022799355956),(1389,702614874425565238),(1390,140203706269907),(1391,900806791725064255),(1392,544759509646406076895413289100),(1393,74959046136860937992806449),(1394,139102516387892),(1395,77077323003645814291841183),(1396,140204713017564),(1397,1148536116573626521),(1398,129757876101284),(1399,1013428127551529110),(1400,959382182840803380),(1401,563000534513197081),(1402,25692072022792769380810781),(1403,139101174472756),(1404,7932969247588931018888),(1405,140204712886460),(1406,990909030103982132),(1407,9150310206077084893214),(1408,1535784654316535844),(1409,123709958095049),(1410,10330469445491778330632),(1411,62871780468309880617443461),(1412,1148557007965921332),(1413,140204713017532),(1414,1148536116573626518),(1415,1148555358362935455),(1416,140204511649982),(1417,3416405),(1418,30528956037008634526957641),(1419,8707894651363880632489),(1420,9408852910117939150934),(1421,2398355985748044578848),(1422,1013428127752880263),(1423,30527332484806378459922440),(1424,140204712960188),(1425,990909030104408265),(1426,999917328266346631),(1427,210469453936931386624741416977),(1428,127008962355252),(1429,16711753912),(1430,64383048216109430539526196),(1431,69218419633342799179481140),(1432,8301994212603360124980),(1433,2081016),(1434,67101249760377172994998414),(1435,1607818055877165076),(1436,139103590645948),(1437,846777895552704564),(1438,959370087072161844),(1439,869299194305118377),(1440,7933005284632488460420),(1441,1139548159443738676),(1442,9408708773486836048025),(1443,120960709206164),(1444,9298113844446847803421),(1445,2150190453584585897409895756611588),(1446,1441256895997812768),(1447,1139527817807241364),(1448,1044947826982305928),(1449,869281050014056500),(1450,3416373),(1451,139102986543292),(1452,139101979771037),(1453,1265580219130355732),(1454,1535774206540029981),(1455,3726625148993387438100),(1456,29319587432472646057697300),(1457,959379434061930643),(1458,8117535783463230349364),(1459,9297843613625530097688),(1460,1148557008704381135),(1461,8560158546095726952584),(1462,55616491367525793297211525),(1463,1013428126947205273),(1464,1139541563179573456),(1465,1139534415481462938),(1466,1139534415682732237),(1467,1130507421997170850),(1468,1139548159778988084),(1469,16711688244),(1470,1044961022799651021),(1471,9334921797191997825177),(1472,118211795796118),(1473,983009018693486852242999001106),(1474,563000534983155732),(1475,563003283292266521),(1476,1040455223410835663),(1477,169882935853116),(1478,1035942826683719814),(1479,1143994578694602873),(1480,959379434061930644),(1481,38385793119739176460476436),(1482,7933005262641651941521),(1483,93398079867900730444095541),(1484,1121498015665127448),(1485,4612100385331395133472),(1486,31435797822528365793714184),(1487,6789122481387425824901),(1488,2535558721303479567159450793091080),(1489,8560320698775009566884),(1490,4464440867097980248089),(1491,1044952225297277064),(1492,563003283292323869),(1493,14362542104),(1494,66498779337604652276875317),(1495,711652310518341665),(1496,11806488200064138469401),(1497,102762421323924269040902169),(1498,120960709206212),(1499,257520848090832965900962103304),(1500,140204713033950),(1501,900803498021822473),(1502,869299194305118383),(1503,12885942336),(1504,1139514621251829812),(1505,4612122918174146920480),(1506,227806659853984634505198206984),(1507,118210788794515),(1508,1139531116677685405),(1509,107598235323379624643567657),(1510,1031445275242807497),(1511,95668787273862),(1512,9408956492909435781240),(1513,89464348029142593159110694),(1514,1139534965237276850),(1515,1391665616876118045),(1516,29319919527907518889558048),(1517,1139540463198052540),(1518,3579091735397427044381),(1519,869299193499615293),(1520,2398355985748044546068),(1521,4612122919274463854624),(1522,130857454665901),(1523,1062977070509400240),(1524,1148555905367113890),(1525,8449437545957482864692),(1526,4612172442924828983328),(1527,12544240884268099248148),(1528,8523427206229543993549),(1529,1261090910939324424),(1530,1531345376119529545),(1531,563009333223923780),(1532,574473397570256378651057291349),(1533,4612100396326712680473),(1534,3394583751268568899604),(1535,4612122914324849532953),(1536,1787965337157812228),(1537,563000535318700052),(1538,3726656680787848798228),(1539,9298230997419579277484),(1540,70126220915305778919956615),(1541,114859759342597481028755488),(1542,208923115102300),(1543,77077212197062438848536726),(1544,208919893876828),(1545,84628386289094863456772113),(1546,1017933926738911410),(1547,1013427027905290373),(1548,1026930671908069430),(1549,1135030266232430748),(1550,1531305793096949828),(1551,990909029500002437),(1552,1040449725516685447),(1553,257520848017045989605989679112),(1554,14227923028),(1555,851275997957562420),(1556,123709957939360),(1557,1148538315798208669),(1558,1261083214357930004),(1559,1139538264443338916),(1560,67102393472023290916814995),(1561,2531609),(1562,71636566447463096423882820),(1563,1071986469257322701),(1564,1139516819939524660),(1565,1126026915805282482),(1566,828760199582089268),(1567,16711688361),(1568,564564738362135384879714967593),(1569,120960574963845),(1570,8117414155484079988869),(1571,1013431976714576025),(1572,29319845655362828647956497),(1573,29319845686869884097691656),(1574,1013431976647172249),(1575,1139548709803647145),(1576,102767402575407293557022740),(1577,864776896871931929),(1578,37782510914143669815861273),(1579,4611924725152235003912),(1580,1531292599292960835),(1581,16913186940),(1582,7268863942936511954996),(1583,16711745608),(1584,12987070831177568067609),(1585,5030423864941480082096185101459478),(1586,154487558414356),(1587,176480005619772),(1588,1148541614467260561),(1589,10330613566177009647636),(1590,8560320698775009263749),(1591,10330505466592283009046),(1592,38388006873149807557795872),(1593,8052809881137044388154088483864581),(1594,89464237222577360865640456),(1595,569512871704852527901645709457),(1596,2039880),(1597,1031445275242373253),(1598,89464237222577360865640473),(1599,11806353092076122742801),(1600,235299515310100),(1601,29319845655362830996938769),(1602,123159664394295),(1603,126454038192152),(1604,68725181423645),(1605,122060220833942),(1606,15033172055),(1607,8302025743298712887456),(1608,118211795779732),(1609,11806479192864883712025),(1610,130857454641328),(1611,16711352344),(1612,77076142272396464391069748),(1613,702645110458204181),(1614,140202632265903),(1615,16711983288),(1616,2535563669436711720926666868187157),(1617,732891939054826197901163962393),(1618,1139511872674177076),(1619,1148545462221480112),(1620,7674633752569565028488),(1621,1013420430366113928),(1622,42373604926609097886983108837594243124),(1623,210471872083619435272833515537),(1624,123709756727494),(1625,1265562078530674713),(1626,990909029500035205),(1627,702608274738290709),(1628,869298643609600157),(1629,9335115471768325136545),(1630,64987621964039613358063668),(1631,1013431976714281105),(1632,7121289990347775271057),(1633,11363464594522804396052),(1634,71335183677961896652873934),(1635,140203236565158),(1636,828754151395762311),(1637,3481957),(1638,711652314142883973),(1639,563009332753899549),(1640,136904834842678),(1641,7121289990347775279263),(1642,64987179224159199817785396),(1643,1013428127416975519),(1644,123709488226464),(1645,13909408034862441865241),(1646,1013430327111319709),(1647,7416419867934143488133),(1648,1878069770600488980),(1649,828750302635278469),(1650,240188780329932554224498057238),(1651,10330505466592283009044),(1652,846777894210412596),(1653,1035937873579024425),(1654,139105000005820),(1655,841874185760249485567367749684),(1656,127008761307337),(1657,8707894644217054830756),(1658,959382182505422900),(1659,9408911461310067622054),(1660,1022420481855488052),(1661,140204511650014),(1662,1022418281489924148),(1663,968391031027605556),(1664,1148555356685082799),(1665,1071982620496699568),(1666,9408884439714182652111),(1667,8707800057628622971040),(1668,127008962560166),(1669,99135754491495030840434705),(1670,9408884439714182586569),(1671,8449437545956878884916),(1672,1135037413527888044),(1673,15301861476),(1674,8301827554674377588872),(1675,1148536116774953113),(1676,5756068781163868618805),(1677,140202833731774),(1678,1139534415213011092),(1679,7047444454062500708488),(1680,29319845686869884097708052),(1681,9150287705672744869909),(1682,127008962699471),(1683,968391027940466823),(1684,4464580475937247068192),(1685,1134992872366907446),(1686,1040455222873891012),(1687,9150598491985956544632),(1688,126454307168284),(1689,125355601207437),(1690,11806353092076257017881),(1691,981897982156210240),(1692,139654620708919),(1693,257520848017014461657402974216),(1694,1265562078530797588),(1695,37782068115730203068801032),(1696,75264081897717704300724277),(1697,1139540462862344349),(1698,140204712902846),(1699,7932969247588931018900),(1700,14647012062339038109700),(1701,126454038732824),(1702,138003139313814),(1703,8486403077402872586264),(1704,12986944727639021322271),(1705,117657945710616),(1706,1139548158973976733),(1707,212945636025492529259076435972),(1708,968361341596360756),(1709,1031441426750709908),(1710,207993875794555024665588318212),(1711,1148531715977003167),(1712,9408979014205570556066),(1713,515045321926098099812703469702),(1714,1062972121566273712),(1715,118211594543254),(1716,16711688345),(1717,117112082899092),(1718,1607840596335435817),(1719,9408979006505968984116),(1720,1148544913002610895),(1721,1531277205727518788),(1722,61963351929505397001486471),(1723,12987079838376621940768),(1724,12986944727088862855199),(1725,1148536116775346326),(1726,123709756670112),(1727,194069977014292),(1728,38386973855492673059938324),(1729,117658214146076),(1730,140202632405182),(1731,1013430877136019657),(1732,8523395679382683246727),(1733,11806208975237504294929),(1734,13134545706772720951337),(1735,1148557007630377119),(1736,140202632241307),(1737,1148555359436914878),(1738,1148545463832150192),(1739,479138343962291102634094280808997119688736),(1740,8302034753246813757597),(1741,2040037),(1742,126458199482470),(1743,122060220809351),(1744,1148536116574019785),(1745,1139528917520589001),(1746,1040457421494190213),(1747,9150589481488032718968),(1748,16711360564),(1749,999917328669024391),(1750,11806353092075787255839),(1751,1139536614906896436),(1752,954848891298914397),(1753,828750302635253896),(1754,118211594215559),(1755,123709353992352),(1756,1139534415212568733),(1757,139103724937380),(1758,1139541011276013700),(1759,10330613570575056158737),(1760,9150292209824074612856),(1761,14314894102872073764880),(1762,14228070484),(1763,1396146124343336982),(1764,1139528917520195737),(1765,7932996253789706584092),(1766,1044948926493917320),(1767,1013428127148531847),(1768,12987070831176964505632),(1769,12987079838376688607257),(1770,138553901154425),(1771,139101979516989),(1772,8560329692229227577479),(1773,138003609215111),(1774,1148541614467653792),(1775,1071983719337238694),(1776,11806208974138932191257),(1777,74961555258889419034435704),(1778,8449599694788474642484),(1779,9150553421901131186296),(1780,968358592548855860),(1781,1148541614803312848),(1782,120960574529683),(1783,13422764104),(1784,990910129817288852),(1785,1148555359772344495),(1786,262470492148165809933201719312),(1787,1013428127551135879),(1788,1031441426146336915),(1789,9408852908469007302810),(1790,1013430326977101983),(1791,140204712902719),(1792,136349643104280),(1793,16912449657),(1794,990910129816969369),(1795,7674768878700193783944),(1796,7563957791726800871560),(1797,10330316306611035054088),(1798,93695551328666361425813529),(1799,8486204891529061244949),(1800,2039977),(1801,87),(1802,1130524467044843668),(1803,1031442526463713481),(1804,9298194951023394496617),(1805,1139542110049198132),(1806,45943793268270233488375861),(1807,9150634525732254580777),(1808,11806353092076257116189),(1809,11806479192865621934111),(1810,1878056576125411401),(1811,140203236507838),(1812,1711436584052072507),(1813,1148545462288638128),(1814,11363577191111498047513),(1815,1148544913740849353),(1816,69521425950599287018160262),(1817,1711436585126027349),(1818,990910129816936500),(1819,1031445275377049801),(1820,1000352270494106844472881258528),(1821,1139536614101950612),(1822,70126147096801535897665589),(1823,138555176222816),(1824,140204712960220),(1825,1148557008301646014),(1826,959372834441994292),(1827,887310291930628229),(1828,11806479192865823432736),(1829,15089819494548301324294),(1830,15385071003414905135145),(1831,711647912471830561),(1832,255034388472318876668064350216),(1833,1878069770600489028),(1834,981897982155882520),(1835,1062963875161890992),(1836,69521536649080877033783430),(1837,1148557008100360354),(1838,140203236565127),(1839,7859218305039585189940),(1840,12986944728737324982289),(1841,1040457422434017446),(1842,1148544913942175945),(1843,123617277219031559224901678),(1844,140204712763580),(1845,950360687451996212),(1846,1031442526463664276),(1847,140204712976574),(1848,8486502191235465855176),(1849,70126147164364328548991125),(1850,14647097636781151133702),(1851,14362574876),(1852,12986944727637813633041),(1853,77078319204407881946759340),(1854,21103603984443212250100241678670749713),(1855,89464975227449398050234376),(1856,11363649245956354154516),(1857,1139538264174731440),(1858,69822882403525879189782660),(1859,139101979811997),(1860,9335092958719869878472),(1861,1391669466240679972),(1862,3837377668280903606292),(1863,123709823656081),(1864,16644882519),(1865,4612122919271846354961),(1866,9298194966416557285481),(1867,66498779337645338905329716),(1868,1148538315932745878),(1869,15385147562956887072809),(1870,7932928701997742448692),(1871,126458870366263),(1872,8301904129062719357064),(1873,17047535742),(1874,574473397570080692081873297440),(1875,7121204412059384610868),(1876,2080889),(1877,17047683192),(1878,1753209),(1879,9408965504507206557855),(1880,136353804124215),(1881,16644751480),(1882,2031830),(1883,7933059319581075726472),(1884,123159664599136),(1885,999917328065093785),(1886,10330505479785952755729),(1887,1878047777884643353),(1888,8523364151436311257238),(1889,250091696365773224897927086088),(1890,1012719580079089380500709834777),(1891,247613398103503846055725809668),(1892,8302003224201131188381),(1893,2150098845719447346883892655210500),(1894,1000352269719158943043914375200),(1895,462799306878925532512718438117670727499780),(1896,9335083943272062632022),(1897,1711436585125765173),(1898,96718677692073663508422681),(1899,12986944723789791436832),(1900,2576128492272046993798201755557932),(1901,11806479192865353490461),(1902,15385039467770274029609),(1903,9335011874131408052381),(1904,15385147562959034818633),(1905,11806353092076256960529),(1906,1589824000480419869),(1907,1531274456545533971),(1908,122060220711091),(1909,68010268635538704740909084),(1910,93091014645392451370721300),(1911,1040445876622377156),(1912,1139536614907257008),(1913,1711436585125814331),(1914,76472859994754358623592500),(1915,1148544912062988454),(1916,140203236565063),(1917,1139514613868970012),(1918,119688268305299409180672066),(1919,1139536613296603300),(1920,1387177408666705956),(1921,14610298723676822274079),(1922,7121289979352054923316),(1923,940944446718610369150523506732),(1924,129757876101316),(1925,14905446628856175190060),(1926,14020088505352013185053),(1927,119860593524790),(1928,1035947774888738918),(1929,120410818715796),(1930,9408708765239559299225),(1931,1335350),(1932,1148557006153785396),(1933,80273342496889),(1934,136902083805237),(1935,9335174023512558469308),(1936,77078356052838589326934068),(1937,684593876228808725),(1938,14020088505352482988085),(1939,14905446628856040955950),(1940,76472970819349935096955080),(1941,1013398437112578076),(1942,5608481308422950846488),(1943,9371648634557662142485),(1944,9371648620262064889941),(1945,56825896815999337094086789),(1946,1044962122311000230),(1947,125907840344228),(1948,564561109960881122918252380185),(1949,140203236532443),(1950,68010121102126211715899494),(1951,2031703),(1952,31435797966661147733557284),(1953,15435751478),(1954,55617007907890002828402740),(1955,75262753547472618738327606),(1956,5497733288886905765916),(1957,628933991856331618599284678697),(1958,9408956494009484279928),(1959,8265145769249046364316),(1960,16643981399),(1961,70126184003803232857030790),(1962,74961702819324609671962744),(1963,126455716831366),(1964,14647012049144898576388),(1965,1753142),(1966,1265558228562255897),(1967,9150233644879191466009),(1968,1062977069167222960),(1969,126454038454296),(1970,38385793119739175319576596),(1971,1884247),(1972,1148544913673625776),(1973,5756068766866458976280),(1974,9335169517714511872120),(1975,8052809881137044388154088483897365),(1976,1139531663682060445),(1977,1148557008570163254),(1978,2576106207839370768051042945015828),(1979,136904834859108),(1980,15436283928),(1981,77078356178959722744389794),(1982,1148557007965921437),(1983,140204712845519),(1984,10330613552982870097937),(1985,139102986657980),(1986,15436791862),(1987,6862963503626974257287),(1988,9150287688079015387221),(1989,8560320698774203703348),(1990,1878056573507805204),(1991,18135842811238431282331656),(1992,626468995062089370050976153762),(1993,1148544363515273416),(1994,11806208971389616332832),(1995,1062977069368598703),(1996,959382183176544389),(1997,8264843959344669401113),(1998,140204712624221),(1999,10330361346455935041543),(2000,1013430876397346969),(2001,74959046177398833338679416),(2002,869299194304995380),(2003,2039895),(2004,1148557008300703798),(2005,10330505479785952739345),(2006,983127),(2007,8560226109437932413063),(2008,10330469431197724491796),(2009,1044962121573064870),(2010,614073875976916142143262736504),(2011,702645111263600673),(2012,8486186851289075605528),(2013,8412417925680926089244),(2014,124809201172684),(2015,1265567024185417748),(2016,30528070408617470642561044),(2017,14647043593583743614985),(2018,76472970774313938152071325),(2019,7896071240446439505981),(2020,8560320698775479427205),(2021,1892439),(2022,4464440851152645595156),(2023,122105418783588687511167017),(2024,66498779238544706290983045),(2025,139103322226893),(2026,4685909879623765975069),(2027,1040457422299799716),(2028,6973107968236325093396),(2029,564538440425052069116923682841),(2030,1026935627428962436),(2031,74961259836229473207877752),(2032,15385147560759206092853),(2033,89464347903048400192700433),(2034,1031444175731146949),(2035,36573843402994766265679897),(2036,8194885799887723414043628885344281),(2037,4279989567306056674019465418129553),(2038,4612122919274396745760),(2039,9408879927314166833284),(2040,8191322731717166416004),(2041,4686035998006323879967),(2042,1013430876330533017),(2043,139102919499972),(2044,126456723087424),(2045,22065110055969149971275796),(2046,4624916815565301358699710700879925),(2047,9150485859658302169097),(2048,8194885793540530675556662273974297),(2049,1139541561568633005),(2050,105565935476894),(2051,1044949476249731207),(2052,3578961113414436593686),(2053,140201625657503),(2054,68009198652320438912565405),(2055,8486511133003174191143),(2056,12986944728737795022865),(2057,68916630976878448095764628),(2058,99135754459968181027012613),(2059,574474002033148173767836598407),(2060,36572699560733811843211284),(2061,122060220833990),(2062,8302016732800856096832),(2063,3800484180133484503060),(2064,10330559516384881221654),(2065,619028357324096069213833412762),(2066,3726625148993387438105),(2067,139648178266136),(2068,163283651436564),(2069,1062976521022079152),(2070,126453636186244),(2071,8781690632659889864870),(2072,124809469681862),(2073,8486484173537817460935),(2074,8412728730129971986462),(2075,1387177409069359124),(2076,10604191774),(2077,36573843402994766265679903),(2078,1148557009174143191),(2079,99135754595081671299113028),(2080,19647258425753687946420244),(2081,12986944727638283509791),(2082,9408852905719489896601),(2083,1481739808916807753),(2084,37782658398028115235643424),(2085,1013430327111753888),(2086,68312352539015470499979442),(2087,14942245541958624911366),(2088,84628386424209449347653654),(2089,3726571094801333297157),(2090,139653413404744),(2091,122060220391571),(2092,123709756727431),(2093,9408974489714014150812),(2094,38385793119740276307656724),(2095,1013428127954231497),(2096,77078319289972425569304724),(2097,12987070831176427577376),(2098,96725429056282854917644313),(2099,574473397090807676367725953077),(2100,309514328670786163637647212552),(2101,215419702752330945951726510088),(2102,120410952949910),(2103,4611978786491584512032),(2104,8560271145434071761029),(2105,10330505465492771381255),(2106,62644372528673860516952405680494739481),(2107,995412629462950021),(2108,14020597467091594879068),(2109,11806479192864413949969),(2110,123709756727446),(2111,69219231389185426411004063),(2112,1040457423105220809),(2113,896314743211597958),(2114,8523395679379462021252),(2115,702645114753835061),(2116,7121289979352054800436),(2117,959379434061930649),(2118,76775497453693314849685697),(2119,9408807857625500999837),(2120,15385147562958632165449),(2121,127008962617545),(2122,9408852905719422787737),(2123,9408902449713437466800),(2124,1148542163887808564),(2125,17614238573113873849913672600012554271),(2126,7674714813513627435144),(2127,8191322759755786788996),(2128,544759509646406076895413239941),(2129,999920077985456290),(2130,846777894947946533),(2131,14352044306644888551455),(2132,9150287690829337894965),(2133,3925101313739088702876491449669232917922283552),(2134,69521167673662057521266822),(2135,9408979012007553679517),(2136,9150598491986426708088),(2137,1139534415682314385),(2138,11806208971389683367967),(2139,8781663611061588770958),(2140,1026944424730042468),(2141,15302574180),(2142,8117504253867792375965),(2143,9150598476589773553692),(2145,1148541614467727495)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755941 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x399a1a0cce714d9 0x20dc278441f87be 0x3aea237ca6d0db6 0x80461346db8cb6) (w 0x32d47ef41d783ae 0x19043008cbe8403 0x3db47bf8eb299cf 0x3aee2c98da09ccf)) (q (w 0x3f7e65a811f0a1d 0x428a860c769155d 0x3cf44b2863f13ba 0x25962c98b2320be) (w 0x120a3f3c7e71701 0x277660f811b1046 0x3462591c49f1769 0x164c64590c59886))) (q (q (w 0x41f446b85c0a18f 0x235e51a8b1d02c2 0x6a51acb230b26 0x2c8c0748aef20fa) (w 0x259428389ea95df 0x28d432490c71b9e 0x5e4655496595de 0x2c744ee84811702)) (q (w 0x46c60f8b230b26 0x163476441799046 0x5e44b2811f11ae 0x164c2d78b230b26) (w 0x42c43b28f3c82f3 0x17f430487f120be 0x8d428e417982f2 0x259612787a691af)))) (q (q (q (w 0x27763c586510f6d 0x2f6c37e8dbd0d65 0x191c1df46b382f2 0x28d66c1899a877f) (w 0x1f12577c7631441 0x18ec4054b23907a 0x41142998c468c77 0x3db4344480b8c8e)) (q (w 0x1b943514c1f99b2 0x143a623c4a10e1e 0x1c22655c123022e 0x1b94838452f8a5e) (w 0x11d42078cd28e13 0x11d62cb883e881f 0x15c424790471a15 0x245c187874a99a7))) (q (q (w 0x342e7568746922f 0x14ba6c1c3730725 0xb8c7808ed304e6 0x244c56a891d0fbe) (w 0x14be0938d5a85c7 0x37e40878a5b1249 0x36f62998622924b 0x241a1bbc6e506ed)) (q (w 0x24946e7c5330af2 0x1f5a764cdf90b2a 0x3b241bb4ed387e6 0x14d42a9890686ef) (w 0x128c3768b1709ee 0x43c52d85950eb6 0xdde1bb89251bf2 0x24941bb8dcf1bc9))))) (q (q (q (q (w 0x37621bbcdf90b2a 0x20424146d78dae 0x3502376c4fb09e2 0x295424384f7012e) (w 0x33d46fc810f0906 0x1b941bb84a50946 0x122c7488746924b 0x20436b84f7099a)) (q (w 0x122e25186e5124a 0x1b5c27b84cd0375 0x128c24586e50102 0x188c04b871a8917) (w 0x120c28d848709ee 0x1bb4299858d0916 0x14bc5e684a50dca 0x43c6fc837719ea))) (q (q (w 0x1c3466243778946 0x25aa245c6231f7a 0x12964c78a91170e 0x266c4a886331d25) (w 0x1edc3f88ac1157e 0x41aa297c58f0e7e 0x266c50e821f07e6 0xb3c3c08975157e)) (q (w 0xddc2978cf304d6 0x1fc4547452f80c2 0x1b5e3f88a988c67 0x6ec2c686330a5e) (w 0x3b42e187610d16 0xb409b80991a32 0x173c30185d11ab6 0x163c2bc848b0b2a)))) (q (q (q (w 0x13dc27885330b1a 0x3b637283770946 0x17446ad90831875 0x424c311852f8b2a) (w 0x174660d84d91fae 0xddc319cb871a95 0x368c7fb848a8ddb 0x1c6e70b86e50946)) (q (w 0x132c69886ed1baa 0x3c240dd46ed8cc6 0x1d9c37684a50e1a 0x129607683770946) (w 0x3b2376c60b1d71 0x174625286ed0ba2 0x128c21e8d2d0375 0xb404c43b18762))) (q (q (w 0x1a1c28082551ab6 0xddc25189991592 0x10f6498858d0dca 0x174430487670761) (w 0xb42808d5a8763 0xa32280c4a3011e 0x1d9454b45d1859a 0xec40bc84cb0ddb)) (q (w 0x266a1d8c0ed094a 0x1dec4ba8abf0f32 0x128c01b86ab0e06 0x427c73686e506ee) (w 0x216a252ce6d021e 0x173c3118f3704d6 0x266c54c81790e36 0x12943f88975157e)))))) (q (q (q (q (q (w 0xec41bb81790e36 0x143484984d8894b 0x24b43818f248e37 0xe0c16687df0e9a) (w 0x10f40f68a37051a 0x13bc2808c1b0ab6 0x1b942518f5309b2 0x25d425280ed0bba)) (q (w 0x2afc135899b06ee 0x14bc24542cd8762 0x1b9416684c72162 0x12941d880ed0e36) (w 0x7b42e8874c859b 0x20dc01b855b1ea6 0x38ec38683171f96 0x1b9425182cd1fee))) (q (q (w 0x12941d88a8f01da 0x1c0c1a18bec806f 0x10f451b821d0ea2 0x2afc2778c1b0ab6) (w 0x3bfc3558f5309b2 0x25d44cd80371fae 0x3b437283770946 0xde3f884a50762)) (q (w 0x20c62389310c45 0x356c71d90670eb6 0xdc00590870b62 0xde37283770946) (w 0x1d6c2cb8fc9026d 0x128c01b85ad0b6a 0x5a01bc6e506ee 0x121462380831b9a)))) (q (q (q (w 0x37b43ad85951c7a 0x128c08785ad18f6 0x130a076c0370dca 0x241c71e84850af2) (w 0x1b94251810f0b2e 0x5c2bc84c8859b 0x1aec4708a548763 0x26416782c91656)) (q (w 0x2e8c351858f0e7e 0x120c24384f709e2 0x43c1668d5b023e 0x185c30283b106ee) (w 0x128c372803701da 0x26428087088133 0x128c01b80ed0c0a 0x3e2c28a40378dca))) (q (q (w 0x3c4c3ad89070762 0x43c0998b911ab6 0x128c01b879d0dca 0x16b42c6848a8133) (w 0x143c28a848509e2 0x1e74372810f0906 0x26604c84a3006e 0x3b61d88583200d)) (q (w 0x47e7c5875b15e1 0x47c25180ed0131 0x3ad204cc6e5006e 0x1b9408f851b1b3e) (w 0x16b42e7879d021e 0x2642ca84a3006e 0x2663b28a16806f 0x3b60a388d51421))))) (q (q (q (q (w 0xde372877b006d 0x2842087c185167d 0x331c557411f8ece 0x2f020a3c295053a) (w 0x1dcc50e42c99f2e 0x2a3a167caaf059b 0x3042a043778ee2 0x8f44fb802b06b2)) (q (w 0x104c14383968057 0xd662b89010850f 0xec653e80a70179 0xfa423383071285) (w 0x10f60868faa860f 0x3142242c70309d1 0x416426b448b821a 0x15dc81944a39962))) (q (q (w 0x12963ab85bd0cfe 0x128a22ac15908a9 0x149a251c8610a2e 0xe5a261c54b07d2) (w 0x160c13244c9983a 0x38bc32b875b1f7a 0x132c15489191dee 0x37cc20c42a98dba)) (q (w 0x160c3898b5909df 0x6f43988a4a8a03 0x9de08982768a2f 0x139e27385491395) (w 0x426460a860f2099 0x1cac5208e5b0d1a 0x2e481e8d6f1e42 0x183c5ab45278c8e)))) (q (q (q (w 0x15063f886768a5f 0x147c00b80111fe1 0x191c7bf8b750036 0x152617a858d0a82) (w 0x3aca2bbc7271581 0x15262a487690fe2 0x342a2cbcc9712e9 0x3466645b19c26)) (q (w 0x15263b785488ba3 0x90407682071fb1 0xb2c3228b390c47 0x34642e146778c16) (w 0x182c33b8a588e13 0x188c3d4467781ee 0x19dc79487570b26 0xb2c286854901ee))) (q (q (w 0x81c41846238c16 0x110c3b3899a8cef 0x11b43bf8677020a 0x164c3d480ed07b2) (w 0x90431185af0eae 0x182c7fa82cb049a 0xb2c236869e8887 0xb2e305877f071a)) (q (w 0x19fc2d785530e11 0x191437e85930c86 0xb2c4ba876712d6 0x15243058ff50886) (w 0xe361d689ee8597 0x366c4b7848f05c9 0x25c44de895d1776 0x25a44ba88610efe))))))) (q (q (q (q (q (q (w 0x152422b89671756 0x16c2172c7690596 0xb9617284438276 0xffa0d6c1ad0b49) (w 0xeec2bd870d189e 0xb940b38d9b13c6 0x278c6b08d3887ff 0x27e21ffc3ff0efe)) (q (w 0x1dfc1d78f7f0ede 0xffc85d8a77154a 0xb940b382cb0a92 0x2b045b487f8875f) (w 0x30fc4f743ff8ede 0x11fa2d2d02508db 0x21e42d286238ee6 0xb2c2a483af07fe))) (q (q (w 0x3c42165c76905ca 0x342a172c9c910c2 0x18fc4e443af8eea 0x191c5668d4487ff) (w 0xb2c7b688991a72 0x3952321c3af13c6 0x161c85c88c1204a 0x39542d28aa28cef)) (q (w 0x1a222d2c2cb1182 0x169430787131976 0x366c18989ef0cee 0x31e43bf8e1105ea) (w 0xb2c1d7813b0c86 0x1da453f42cb8ed2 0x3ca2189c2cb16f6 0x2f6c2a487131672)))) (q (q (q (w 0x182c5a1875715ee 0x1292189c3130596 0x12963ab86451712 0x120c7f882931a99) (w 0x2c74008801b0a3e 0x1eb43ab84a50e26 0x110c57b85491686 0x3db2149c2f50596)) (q (w 0xb2c5bd86450ed2 0x5844ad44a58526 0x5c008801b0a3e 0x99c131839682c3) (w 0x16f2133c5150272 0x11c44d387a11cae 0x2bdc1c983970742 0x16fa28fc3730b36))) (q (q (w 0xb2c2cd851f01d2 0x12940b08cd90af6 0x110c17a82930c1e 0xe844d340e98a92) (w 0x134c7748393072e 0x3a409c82671bb6 0xc4c2cf82cb15ee 0x183c25281610c26)) (q (w 0x152422182f50526 0x4e623881ee81d3 0x7be1d082810731 0xa0467487911d4d) (w 0x1c3437a83a11f4a 0x134409c87510e9e 0x2c2e885c30abe 0x15ec66c80e9001e))))) (q (q (q (q (w 0x2bdc2a484a502c2 0xbd41658b7b0886 0x1162074c2930c1e 0x3a41208d8f19b2) (w 0x3a6149860f05ea 0x27bc21d80771ca1 0x298457b86eb1da2 0x3b44308a890a92)) (q (w 0x2eac1888e770412 0x194c77a89ad0886 0x274c1658ead1d66 0x251a09cc0e91c26) (w 0x27bc61c8255195e 0x4e485d8049091e 0xc444d680ed1cee 0x274c75986531dea))) (q (q (w 0x3a45d58ead14c2 0x110c189859f1c26 0x3ac2024c5490596 0xf3c5ea40e99efe) (w 0xe1c67d8a410d1a 0x27247598f4f1a8a 0x399c07487e5062e 0x1c3429f87a113c6)) (q (w 0x2c02074c4570e2a 0x4e65f7848f0d86 0x5860ad8b2514d9 0x99e2f787cf1c71) (w 0x27bc043807b14a9 0xb2e09888b28527 0x1c02188c5551ac9 0x1b344b343138dba)))) (q (q (q (w 0x244484d43cf92de 0x1d4276443b9b2e 0x11662f589568887 0x2daa1c7c38f141d) (w 0x17a423f43ad875a 0x11c63568861157e 0x12966d88b491339 0x2792276cadb141d)) (q (w 0x22fa256c011095a 0x5bc27f806f1a92 0x147e40788eb02ea 0x138a2a4c8c51101) (w 0x222445d404b8096 0x23ac4898ad5123a 0x18dc2b544e39236 0x23fc2668b808aab))) (q (q (w 0x29457881790902 0x33fc72283a31cbe 0x1da454c40a58b26 0x3a843bf8a130abf) (w 0x4b41d1883f09ea 0x29668580a50b26 0x10241fd85d31bd1 0x38d47228c5d0902)) (q (w 0x4b41d18d4719fe 0x56c693818a8903 0x2922b5c12d0746 0x33fc2b58481095e) (w 0x1dbc50940a59a16 0x284c6d4855e8b4b 0xb7e16f89ee8abf 0x1eea2e9c7691425)))))) (q (q (q (q (q (w 0x260a321c6471342 0x2dec59946538ed2 0x3c01782750c86 0x4a42af8253031e) (w 0x1e9a321cd0b0746 0x29545c782531046 0xe8c5bd82531d3a 0x1a7e20483988cef)) (q (w 0x190c68586770ba5 0x1bac6d48a988dd7 0x190e68586430cee 0x14d629d853509e5) (w 0xe4a33bc2750f71 0x9ac1c846eb8eba 0x27bc1cd82c30ebe 0x1bd60ad806100fe))) (q (q (w 0x27ba37ec36913dd 0x14fc68342838506 0x1c064fb87ff0d12 0xcf43238b7b1d55) (w 0xe8c129815b031a 0x39fc37a8ab28e13 0x3dc3b18a832052 0x1bd603f89ef00c2)) (q (w 0x1c6e4908d0919d5 0x1c6c3b186f51441 0x11ec34483430bba 0x27bc0298cc90ffe) (w 0x191c32280170e02 0x63403f833d0c7e 0x94c3f68abd02b6 0x157c38483a3002a)))) (q (q (q (w 0x29668580a50c86 0x1e9a2afc75f0725 0x3c12321c823048a 0xe5237ac1250812) (w 0x2832380c11906e6 0x259475447098da6 0x88a38dc9c30136 0x24f46d889830ae2)) (q (w 0x21437a83d919fe 0xe8c0178ce90062 0xe72018ca0d0e36 0x262111ca0d1832) (w 0x24f42b882231a12 0x14c506838f141e 0xc42b5807900a2 0x1843c989ef0e12))) (q (q (w 0x237c4f080988063 0x1da40188081011a 0x1762018c0a51a16 0xaa404c439d880e) (w 0x342c3b487631442 0x176635c8e848553 0x371235cc7690131 0x4a446f46f5825a)) (q (w 0x834522471b8232 0x19bc3b487631306 0x342c31486f51afe 0x4940968db101ee) (w 0x20ec35c46f5814a 0x4a4685801502b6 0x5637a87690e36 0x288237ac56b141d))))) (q (q (q (q (w 0x9d44d187bb0816 0x32f4240803b08d2 0x33fc1d181670dea 0x17c59685cf040e) (w 0x164c5a98af9031e 0x198c1d18a0f1c6a 0x1732205c7690f26 0x15c403a82231df2)) (q (w 0x1e9c4b28207127a 0x3c5c3b28a0d142e 0x1da4384840b0bd2 0x543b48aef13de) (w 0x29468580310552 0xc61459088802b 0xe8c096856b1979 0x97c3a08ea88447))) (q (q (w 0x561d180150756 0x18a432d82c517c5 0xa045a084b684bf 0x1bcc4e683ad165e) (w 0xe8c26d8cd5012e 0x36c41ec825e8553 0x3c54087825f887e 0xe8c131827d12ca)) (q (w 0x198c0b28f190756 0xeb436f86b8821f 0x29400a8d0b021e 0x111c3c68b10821f) (w 0x224c6b381b109ae 0x166c6f48f15178e 0x1fc78d801902aa 0xe8c1b48b45021e)))) (q (q (q (w 0x29433181650552 0x97a087cd0b002a 0xe740f789651e2a 0xeac087800f0252) (w 0x540b28d0b1e32 0x5675480a50cc6 0x3aaa087c1191b05 0x2d042e04165802a)) (q (w 0x29540ad89e314da 0x5540ad8a5484bf 0xaa63688cd284c7 0x10fa0b2cda902c9) (w 0xda66d489e3080e 0x157402982f70319 0x1d5c6a68db51682 0x98c28787330f72))) (q (q (w 0x2b3457b89f70746 0x36a45e889e3080e 0x102432d81b11bd2 0xeb61b4865107f6) (w 0xbc0468e6b2159 0x236094800b0316 0x21ea0bdc17b0f4d 0x1ecc17b440b84ea)) (q (w 0xe24155868d0ec2 0x32420582810516 0x16e40bd818f049e 0xeb40058129011a) (w 0xe8c1b4865b0cae 0x2b342048af713ee 0x2366d489e3080e 0x27bc55282a908dd)))))))) (q (q (q (q (q (q (q (w 0xa946878a7f0076 0x33dc3ac906104ea 0x63c12789510f72 0x101c56686630746) (w 0xeac204899b0be2 0x27dc046873915ee 0x4a46d4865113c6 0x36a44f185bb02f6)) (q (w 0x62c01786768193 0x2b341d181290192 0x27dc0468739080e 0x1ee2017cda913c6) (w 0x98c287839b0eae 0x2f440d88de9005e 0xfec204865b0ca2 0x23439c8407159a))) (q (q (w 0x10fc6d489e313ee 0xbe6d489e3080e 0x23655282a913dd 0x342c0b2802f0149) (w 0x7bc046402f802a 0xe8c08740318062 0x17a458483aa811b 0x1d041d540c98bba)) (q (w 0x43e6d489e30746 0x5ee4738b1319dd 0x2366d4808d14a9 0x29b432885bb0d61) (w 0xec018843f0316 0x3c14046839d19d2 0x88c53f80c90746 0x36a44f1896512a2)))) (q (q (q (w 0x4a408c8a548063 0x425a018cda90062 0x13e481185350e8a 0x2d0441b875717a2) (w 0x278c536825f02c2 0x56c449800b0026 0x18a40bd866c811b 0x2fa481141618b86)) (q (w 0x2a941448acd177a 0x58426a8aaf0272 0x9ac1c5808d0ae2 0x2544103810f0746) (w 0x56c44981af12ca 0x32401880130c86 0x294017822314fe 0x1e9c0bf80f70472))) (q (q (w 0x342c0b28da913c6 0x215c5524139802a 0x1d45e28489091e 0x1744e48ea713de) (w 0x15c40b084b909a6 0x2320b0c0f702b6 0x33e40b0825f0ebe 0x43c1d1817f0272)) (q (w 0x2c4b28951040e 0x190c0ad8893035e 0x29fc06480310026 0x8e4052802f0446) (w 0x5946d489e30f4e 0x1702046c0151a16 0x3260c580530abe 0xbc018815b011a))))) (q (q (q (q (w 0x342c052801502ca 0x56c06440158746 0x23bc4448dac805f 0x26e4018c5710cda) (w 0x1b6c3148a6d045a 0xcf40408ae312a2 0x14e50e807900a6 0x27b451b834f0061)) (q (w 0xc64dc8207143a 0x266a040c3ef17b1 0xc404089510486 0x28dc4dc842b040e) (w 0x3b6c4cd4031943a 0x6cc47c81dd1112 0x122429c82f30d36 0x2a94699828f0d7e))) (q (q (w 0x20dc6238b5109e6 0x2f444dc803114da 0x4c2e186db0c52 0x28741d388930016) (w 0x56c0298187005e 0x1fe2009ca3704d6 0x269c1d5801309aa 0x2c3ab875b072e)) (q (w 0x4e0178a1d074e 0x22241218ee312a1 0x25cc04088ef1336 0x3a45854031840e) (w 0xc2040c3ab15f6 0x1d7c00940318856 0x18a401889b88027 0x20400985bf15d6)))) (q (q (q (w 0x5451b8053030e 0xbc50e89ed02b6 0x2f442df40138e8e 0x1fe2017c5931ad6) (w 0x2c41186471076 0x202018ca1d02b6 0xc454c80130bd2 0x28dc50e802f14fe)) (q (w 0x4e3a3815b002a 0x32a453e8ad311e9 0xc65e88bb8805f 0x11ca029c7590725) (w 0x20656682fd1a02 0x284a046cf3f0029 0x3e9c04640a59d3e 0x1fc4f74015802a))) (q (q (w 0x2363578a1680ff 0x27ba064c6f113dd 0x18440ed40e99412 0x21840aa8a8c821f) (w 0x586612847e8273 0x28720b2c89d143d 0x1d3a0bdcd690132 0x3aa450e417f8e22)) (q (w 0x237c610817a8317 0x1da43fc417b9d6e 0x30840bd8d69035f 0x6c616d89ee82f7) (w 0x6ce2db89e10bb1 0x195c682875519f5 0x38bc265903083b7 0x1ee45a68c9483bb)))))) (q (q (q (q (q (w 0x88e3978dde83df 0x8e63c2865b0f6d 0x164c6d180eb0379 0xd2c42440eb899a) (w 0x1bfc2318467084e 0xd9418f424f8862 0x9d6566847684bf 0x25b2155cd5312e9)) (q (w 0xb6e5d789af0422 0xbde112821912f5 0xcf67db8f9b12d9 0xda64a3876712a1) (w 0x25d21c4ce4f1291 0x25d21c5c9b90422 0x2dc210ec99b043a 0x28721cdc58d0dca))) (q (q (w 0x2ac224439d823e 0x2fc0fd820301aa 0x104462288df00f2 0x3560a982431386) (w 0x2cd410181c71a3d 0x16c02b8feb00f2 0x170c2df861f0906 0x54c0ac82431cb6)) (q (w 0x15e0ac89c301aa 0x1e405682431ae9 0x16e5e486591e1e 0x56406ac2430c3d) (w 0x54c0d088de82a7 0x270c02d8cab03b2 0x196478780ad0486 0x15e7ad80571792)))) (q (q (q (w 0x16e30d86071e1d 0x40b20a9c5c91fd9 0x4147e041fb90c2 0xeae7df8f808747) (w 0xc2a1d6c6f313dd 0x27ac172430b891e 0x1454287851b1e36 0x6c48343fb9046)) (q (w 0x109e00a854c8817 0x6aa223c6471631 0x218473841ab8f1e 0x9a613486fa8893) (w 0xf1a234c24316d9 0x14345f843c78262 0x12062c58e0688df 0x21ea25bc44b1779))) (q (q (w 0x544b044d38896 0xba601b82e88a1f 0x328a28ac1791cb1 0x1e147bd451b8da2) (w 0x153610890b48a6b 0xae2077c0ef0ba9 0x6422842b98dee 0xae204802a8033)) (q (w 0x75a228c2431fd5 0x3c1d841d78462 0xec61188cac801f 0x139a164c7a30591) (w 0xf540ef44e78d9a 0xf561a788aa83bf 0x1d6461e8b7700a5 0xece1d989ee80a7))))) (q (q (q (q (w 0x27ba1afc35f13dd 0x9f44f7436186c2 0xd561aa89ee84fb 0x27ba2afc6e713dd) (w 0x1b7c4f7456b8db2 0x173637089ee8b73 0x27ba1d0c3a113dd 0xd5c4f7436b86d6)) (q (w 0x24604889ee86af 0x27ba04bc09713dd 0x21c4f7408b8116 0x1ee03d89ee810f) (w 0x27ba041c08313dd 0xb4c4f742818502 0xa8e15189ee85a7 0x27ba152c2a513dd))) (q (q (w 0x9fc4f742a7854e 0xa1614289ee84ff 0x27ba047c08f13dd 0xe9c4f742c7858e) (w 0xea61d489ee874f 0x27ba16bc2d713dd 0xb744f742d585aa 0xb6616c89ee85bb)) (q (w 0xa3a2e7c2af179d 0xabc146428f855e 0xa461578290851b 0xef21b7c2af06dd) (w 0xabc04d43bd855e 0x276157809c8137 0xed21ddc2af0775 0xabc1db43b5855e)))) (q (q (q (w 0xede2f08d50855f 0x13da2eac2830d4d 0xcdc2e745d9812e 0x187e0348eca866f) (w 0x190e24786cd1e81 0x1ad22eac55f0ba9 0x121c395832d0906 0x7ec52a432d91b2)) (q (w 0x120e1f48c7083f7 0x8ec78080470605 0x1dc1398c7d0a36 0xc0e2dc832c8477) (w 0x244c56a85c909c5 0x246c47586750a96 0x121e1258d14865b 0x121a271c22b0fe5))) (q (q (w 0x19b605385c986d6 0x1ad435e85cf0b71 0x19de67d872b0eaa 0xa1e3ac812f050d) (w 0x113c0fb84131e65 0x16fa0fbc12f03ea 0x379c35584a11b4e 0x1d32250c6ab094e)) (q (w 0xfdc440469b8abe 0x67c1e2846307ef 0x152c294884b102a 0x17ac33786750b96) (w 0xc1401f81b6833f 0x119c0ba83c5064a 0x94444881108c6 0x17ac083819f11de))))))) (q (q (q (q (q (q (w 0x294c55a8a3701ce 0x67e5eb8ace820f 0x28c20dbc3a108e5 0xf1643089711ad2) (w 0xbf2294c36105bd 0x2f4a1b0c36106ae 0x172e3688c750c3e 0x20d42e582971439)) (q (w 0x2ad408083db07ca 0xafa089cb5f0226 0x228c41a80690096 0x217466588c68097) (w 0x33c089827306fa 0xeb427c41139dba 0x19141ff42bf812e 0x13e60b38c6287ff))) (q (q (w 0x6c00b801103f5 0x73c66c8c290946 0x19244d545cb8eee 0x13406d461f94e6) (w 0xcc14640df81be 0xce3548545062a 0x27218ac1330d3d 0x1fc1fd402d805a)) (q (w 0x5ee03f817a8d3f 0x32d2357c11b07f5 0x18140d446b1a0ee 0x6a675d86b11232) (w 0x2a5207ac1a701e9 0x218405241a79b36 0x16d236cca990d6b 0x1aea254c6170952)))) (q (q (q (w 0xb7a267c4cf054e 0x29ac5c046db86d6 0x1a2c1428c6c8dbf 0x12bc64842858ad6) (w 0x164c1c6817a8ad7 0xdac1c4417b8016 0x1b9e0888eec8dc3 0x1bc609482810731)) (q (w 0x349a36fc5930dbd 0xa0c1ca46f3809e 0x1bd61d3885506e6 0x6c237bc08b031d) (w 0x7ea37dc2df1eae 0x80c0d081a31f0e 0x1dac54e41a383fe 0x1bfe3678bd283ff))) (q (q (w 0x1272384c3e106fd 0x21c36d449d9122 0xdfe07d837e8db7 0x2dfa2a9c5531cad) (w 0x37ca38dc6fd071a 0x39a43d28bc10a66 0x396a393c7850e26 0x3fe2303c6510c0e)) (q (w 0x1ce63c2865119f6 0x3fe239fcb2105f2 0x1cfc69b85391e12 0xbe47bf8e410e1a) (w 0x1c4c61b45399642 0x1cac2dc89dd1a6e 0x1cfe7bf87651462 0x34dc38989170f59))))) (q (q (q (q (w 0x3dfc39585b913ba 0x1cfe411873f1ff2 0x1d0608885eb1809 0x26145ac87691df5) (w 0x22743938a290e82 0x28bc39f87391a6e 0x1ce641185391efe 0x16ca39fc765153d)) (q (w 0x1cac267474d800a 0x9f416f44cf875a 0xa8e151805105fa 0x37c22fcc4210bf1) (w 0x1d423b0cfe50c2e 0xe422abc7310aae 0x10fc3ac840704fa 0xe8439886570f6e))) (q (q (w 0x3a5401b8e188f03 0x2ce41348e888f1f 0xd6c36a870d1f22 0x77e01a81de8f33) (w 0x1e862dc82a51e69 0xfea3d1c3ad1ec1 0x4600880170036 0x293200bc60f0bfe)) (q (w 0xd843518c2f1d06 0x2ce44db83cd0eaa 0x6e2af870d1046 0x1aec3a58c350ea1) (w 0x16e4152872f06ae 0x400c1b7874e879b 0x12450745ff8e7a 0x387c1b0460f9452)))) (q (q (q (w 0xa3235dc7490e9e 0x297480e47498076 0x18923d3cf931bd6 0xa0c35546258af6) (w 0x430c71847a98abe 0x34442a947b38c8e 0x114c6488331095e 0x26ec0bb83fb200a)) (q (w 0x7d452e85932186 0x1e341df89bf1a36 0x191c80d855b0f6e 0x3f9438787a882ef) (w 0xcce199836e8663 0xcba1b7c6d513a9 0xcbe3958d9517ca 0xac654082b112ed))) (q (q (w 0x1eda12ac2551931 0x156c159873b00a6 0x164c80d87b32186 0x156c3d940538c8e) (w 0x191c2c9901b0f7a 0xe34129847a877f 0x42547c98010871b 0x1eec3c58010895f)) (q (w 0x5fc70f455b9a36 0x5fe2bd87310ea2 0x1a12151c2a305ad 0x42320c5fd0c82) (w 0x365464a873b8af6 0x1cac79d85b90dfa 0x1af402c82d08fff 0x1d543958add0cee)))))) (q (q (q (q (q (w 0x1d3a168c64719f6 0x1af62c386778e2e 0x205616884d10022 0x4241dcdb70021) (w 0x335c6fe884b99b2 0x412c41d42418482 0x43c008483b99b2 0x43e1298cd919ba)) (q (w 0x9fe13f871115d9 0x35f4344853f0021 0x22c1fd453f930e 0x113a42dc07f10af) (w 0x253c2de487998ee 0x1eec3de87571bb6 0x268c02d80568f77 0x8b47bf8983127a))) (q (q (w 0x21ee08f8219044a 0x2ae2455c5e91245 0x8ac4b048b39466 0xa8c42b82de9177) (w 0x4947a2840106ae 0xa0c1d387010abe 0x22fe2b3904290af 0x1e148578719088d)) (q (w 0x1c667e98010888f 0x42460c0b9002d 0x236630388d58e26 0x3dfc38a80170f59) (w 0xbf41e88b72802f 0x14bc00b87330022 0x5e721903d1efe 0x189412381cf0021)))) (q (q (q (w 0x149a0e7c6471f26 0x149e4118a1f1ee6 0x24aa46fc5db0021 0x42470c9831a56) (w 0x364422940c38186 0x18044ee8dfb0e66 0x38aa229c6470b32 0xa0c29880110af6)) (q (w 0x1cc483c48f98abe 0x1e2c2cc833e91ff 0x24744088844867f 0x1eea2ccc91b11d6) (w 0x2b9a483c44d0cb6 0xbe400b49259046 0x9145cf492b9046 0x181c28080109263))) (q (q (w 0x28e2280c7851efe 0x27d400847398e72 0x2f5211bc2370df2 0x1a3400886511e42) (w 0x35bc7bf82e90e4e 0x14a613e85288df3 0x1a94244875d0991 0x326c47044c98d56)) (q (w 0x180428b80108d57 0x191c58188230c22 0x281c35585268a2f 0x28d47e38f0c8c03) (w 0x1e145bc46ab8eee 0xba43608a8691c3 0x1b064118e131b3a 0x250e0d8805d0df5))))) (q (q (q (q (w 0x40324a3c6510021 0xd56126847906aa 0x4223cc14520a1 0x11341c385db1202) (w 0x195412c45db994e 0x1d4468180110b1e 0x1ccc64e8c07192a 0x329c55089f720b6)) (q (w 0x101c2048af7002a 0x176425381b29203 0xa9c26585cd012e 0x3a2472044a79cc6) (w 0x9ac24486a68b9b 0x1f7c4f8837d0b46 0xe3c3cd892d124e 0x380c3b483e91426))) (q (q (w 0x1ae42e6868b0b72 0x17663b489608b47 0x277444481ef0021 0x21ec3c28f7f123a) (w 0x293c5098a1f0ef2 0x21ee35c85b90e56 0x4464a86e103dd 0x1e147bf89dd0472)) (q (w 0x8e63b4887a83df 0x25dc36682e103dd 0x1cac11c896712de 0x1f6211cc6b90b72) (w 0x1e4c5098c19071e 0x1b861f487690d9b 0x174a11cc5a30472 0x1ae42e68e0317fe)))) (q (q (q (w 0x1de42cc8a448b47 0x293c5068a131772 0x28643d780cf143e 0x168c37087690e56) (w 0x8e619486b90472 0x7bc65b84ed0a91 0x208c50f8a130a02 0x1cac11c85b90ed2)) (q (w 0x24dc0d941ef8d72 0x133c2dc809704ca 0x1d6c265872b1bbe 0x387450941b39c5e) (w 0x8e40d981ef0ed2 0x7be75683290d72 0x341411cc5870021 0x191c67d8755065e))) (q (q (w 0x7bc75684ed9e76 0x7be41186b90b72 0x1cac4ee81db0021 0x1cac64a8ead03b7) (w 0x7bc35c86fd0b72 0x1c0c2448bf683df 0x1a2c14186a50d4e 0x1c9c4ee80108a93)) (q (w 0xdc41ca45999efe 0xa0c3d08e7305fa 0x16e4411868b1652 0x190c09290a48b47) (w 0x1b3450a83d91a56 0x284c506838f0b46 0x287c1d381b3140e 0x7bc411872b0b32))))))))) (q (q (q (q (q (q (q (q (w 0x394c48946438d72 0x15245278c190ef2 0x3d222a4ca13071e 0x3d22352c3930f8e) (w 0x1a941638397025e 0x10844a08983184e 0x65c0a886291b26 0xa943aa875d142a)) (q (w 0x133c6ef8e2f1cca 0x25842a4822b071e 0x287c3218a071426 0x208c39585b90b32) (w 0x3aba0cbc1ef0d72 0xb720f7c7a10eaa 0x15262dc8357054a 0x65e7568769032d))) (q (q (w 0x343417e83750605 0xa0c8498da50f42 0x16e43d7868b1652 0x32540ed4303899e) (w 0x1bf439585b906eb 0x16c435c81970c87 0x16e42768eb4832f 0x65c35c88230eee)) (q (w 0x3f3c50541979b8a 0x336c4b045b19a52 0x90c43946a5943e 0xc0478185b08d4f) (w 0x22243ef8c010f9e 0x247409f814300da 0x84c3bc887714a2 0x16c684c82fc80db)))) (q (q (q (w 0x1b36003821312c5 0x358a370c2191489 0x2e2400847c7813a 0x30523ecc7570f16) (w 0x194600487386e2 0x1b478180fb105a 0x8ac2f788891a6a 0xf943bc891d1022)) (q (w 0x418c21d482d89c6 0x249e32a801090f7 0x69632a81a503ad 0x35e476b891110d5) (w 0x169c485849a8cab 0x14940a78e750006 0x200406781e5008e 0x2c4c48e87df1122))) (q (q (w 0x11e48d88eb1226 0x169c48585e70935 0x1f7c00181011dce 0xe4898b13123a) (w 0x4066a281dd1561 0x2d2c02281e90c52 0x209c21080470f9e 0x246c4758655123a)) (q (w 0x1167098a19019e 0x211c02280010541 0x2a5a022c82f1432 0x169a023ca9b1cde) (w 0x9c41bc85250936 0x40437f82bd0c52 0x7842108adf008a 0x244c589891d107a))))) (q (q (q (q (w 0x33c32a8003033a 0x23ac6bc8f031122 0x1fcc1f387791236 0x211c40b81970432) (w 0xe50c8425085e 0x29ba022c9ff18b5 0x65c3698ceb1cde 0x275c7378aa68203)) (q (w 0x1ae20a7c1970d9e 0xc080814f1cca 0x10843b28047008a 0x2dc1fc40039c26) (w 0x246c10c88eb0fe6 0x1b0205bc7790ba6 0x2dc0cec1010df2 0x16cc7378d450c52))) (q (q (w 0x21bc00184571046 0x109450c8421214e 0x174c10c87f28007 0x11c10c892e816f) (w 0xf9413680b70d92 0xf647ce4047832e 0x86447587f30cde 0x6743bc85d31236)) (q (w 0x16cc7378d450c52 0x10844118003008e 0x33c416400388ae 0x262023c1970ba6) (w 0x4040a780451cca 0x384c50c80470d92 0x2c8450f4047832e 0x2dc0028a12816f)))) (q (q (q (w 0x2474444846707b2 0x8440cb8e130ef2 0x399455840b7808e 0x4040a7804505d2) (w 0xc02380b70d92 0x384c21081971046 0x1ebc5228d448007 0x11e5088045943e)) (q (w 0xe0018e130842 0x2de70987391a15 0x4405b8e871305 0x3dfc314865117ba) (w 0x287c7098d0b1a8a 0x108400181018ba6 0x384c4288d0a829f 0x53c022419d8f5e))) (q (q (w 0x384c0018d0b033a 0x17a417d40038842 0x399450a404587d2 0x1b3c04c814f941a) (w 0x65c02281e98da6 0x1165098ead0006 0x197c4b983b70fc5 0x2b54475884718b2)) (q (w 0x244c48d83ed1626 0x7a410c87790fe6 0x28640cb8425085e 0x1e5c2428a148423) (w 0x1cac3948a0d1dc2 0x2b544b081590d72 0x268c2f487791226 0x9ea138c7af148a)))))) (q (q (q (q (q (w 0xbbc326832b1056 0x1a3c1f6865f0a96 0x8ac3e88dd102a2 0x204450c8fdb09c6) (w 0x246c475891d107a 0x2b547148b1318b2 0x9c42f487791226 0x8442db81970f5e)) (q (w 0x65c0f48003008a 0x11da022ca13023e 0x1ae4108c9c71822 0x244c3528ad5048a) (w 0x1e4c21088230ef2 0x281c64489830bd2 0x244a138c19703d2 0xedc468427b9156))) (q (q (w 0x84c15a81510cbe 0x143c503415198b2 0x2b5447581510543 0x244c48d88111626) (w 0x28640cb8779123a 0x65c13881e9056b 0x29140fe898284e3 0xaf63d78a071346)) (q (w 0x2914174ce270131 0x108413882ef8f5e 0x174c7568003008a 0x3dfc39389468007) (w 0x3c1c72940459a8a 0x1152138c5e915aa 0x299c4a689950cb6 0x14b217dc9b312e2)))) (q (q (q (w 0x3384729879f004e 0xa013c5e915aa 0x191c17440038ed2 0x284421080030657) (w 0xf2a001c7690ece 0x864023437981ee 0xfea023c5d308ca 0x8dc70480bf010a)) (q (w 0x56453e80190406 0x1b8445d893d1346 0x260c5098ee30432 0x81c02383e907de) (w 0x2474444846508c2 0x65c41187af0ef2 0x2912023c7670006 0x35140ce87af0202))) (q (q (w 0xad417740bf943e 0x8de0238a068203 0x19bc10382110131 0x244c48d8ad511d6) (w 0x17a431488230ef2 0x2fc17482370ba6 0x268a023c769008e 0x9dc5a54211889e)) (q (w 0x28545e58bd305f6 0x33ec3d685dd1dce 0x208c3c28b210e2a 0x2c4c3ef883d1432) (w 0x33c1ec891311e2 0x2474444846107b6 0x5a400181970ef2 0x89410c8211143e))))) (q (q (q (q (w 0x11944118d351dc6 0x65c3bc891d1112 0x174c10c8a450006 0x1de448e888908ca) (w 0x5a602380030f5e 0x10fc4c1805b1131 0x33ec39f80b70e82 0x208c3c28f7f0a72)) (q (w 0x260a02dc19d032e 0x2dc2208e8717ba 0x16c31486510022 0x287c7bf819d0f5e) (w 0x5a405bc5d300b7 0x14cc3834169808e 0xbc41d8861d03f2 0x268c09281a503ae))) (q (q (w 0x22ec370893d0422 0x260c5098ee30432 0x118410383e907de 0x1de448e888908ca) (w 0x1e4c0cb88230f5e 0x1c44055825e833b 0xb04034847c8423 0x283431c862f09be)) (q (w 0x16f4717866b0972 0x41e456e87550aca 0xd9435c872b19f6 0x3b9c503843f0882) (w 0x2c4c56a88a911d6 0x2474489891b107a 0x65c41187af0ef2 0x143a034c5e91432)))) (q (q (q (w 0x23ac503844102a2 0x246c4088b1315aa 0x1a43bc891d1226 0x1a650c81970f5e) (w 0x281c0c283530ced 0x18a4411866b0aca 0x194432b80110f6a 0x174c2f480690c4e)) (q (w 0x11c0018169033a 0x331c72e8336808f 0x5462cc874c80d3 0x1d9c6858769008d) (w 0x208c1c39038808f 0x11942e98d0b0432 0xc3bc891d1112 0x5a602382ff0ece))) (q (q (w 0x1d9c685805b017d 0x16c2f4830880b7 0x16c08087791226 0x5a43b38d0b0ba6) (w 0x614503405b808e 0x5a402382ff00b6 0x5c50f40478ed2 0x1c6200bc46107b2)) (q (w 0x16e32380b90176 0xc41182e1002d 0x156a00bc11f008e 0xcfc22940b98c8e) (w 0x34ac28e80b91096 0x22242328461040e 0x191c3c98457123a 0xc02380170ef2))))))) (q (q (q (q (q (q (w 0x1e9a001c769023e 0x24ac4608cfb1606 0x287c00bc6470f0a 0x191c4058eea8177) (w 0x1d9c1958d0a8203 0x37742574169808e 0x18940808f2b1dd6 0xeec281419d8c8e)) (q (w 0x6142258365046f 0x208c3bb819d1ff2 0x1f620cec197002e 0x191c67d86250202) (w 0x271c22582368203 0xc4c36a81011882 0x291c0ce872b09da 0x5c32388230eee))) (q (q (w 0x285200bc0bb032e 0xb445068c190372 0x1b54503850f0896 0x1ae439584ed0626) (w 0x244c48d88a9002e 0x191c0cb88230ef2 0x11c3b380031a16 0x65c0f4876902d2)) (q (w 0x7a40cb4003823e 0x11e0348a14802f 0x76a080c1251729 0x1da400141698e1e) (w 0x15cc2b3864c8007 0x9c422e865f0cea 0x1f2c42488b511fa 0x31642f48e29108e)))) (q (q (q (w 0x2fa0cecad51626 0x9145ef40b7816e 0x260c50386a504f6 0x2fe3c980030686) (w 0x28320dcc3e10f35 0x287c4c188c70a02 0x208c31881e9942a 0x244c478891d0fbe)) (q (w 0x268a11bc1970ef2 0x260c49e8a0d0202 0x15cc11282191176 0x23947708415116a) (w 0x17a40ce8e291fc2 0xd2c1a2834f1432 0x246c475891315aa 0x1415041018ef2))) (q (q (w 0x16643998bc0833b 0x50463542779642 0x9ee06787cf209e 0x1ae473285cd143d) (w 0x54411b82b5823e 0x1ae439581971046 0x54608f82b50ece 0x2de3b380b71a15)) (q (w 0x1da405b81510ba5 0x406080811e816f 0x5463c585590021 0x32243bc8069017d) (w 0x65c00180b70202 0x5a427440bf8d72 0x1ae439586d5017e 0x283205fc7671a16))))) (q (q (q (q (w 0x2744381874b0dba 0x244c50a8ee104e6 0x1ae439583430ef2 0x2fc0cb8003016e) (w 0x65c08080bf033a 0x1da405b87670006 0x1e2c3288d92816f 0x1a4274870f0022)) (q (w 0x174a05fc72b1a4a 0x1b4c0a740b7816e 0x40650881970d9e 0x1da408f8017016d) (w 0x5c7d48a1e802f 0x149c37381e8816f 0x24743ef868f08ae 0x65c411891311e2))) (q (q (w 0x47c3bc8017016e 0x1d9c05d8d0a816f 0x230472040bb802e 0x1b3c0808ab1153e) (w 0x65c05d80b70d92 0x2de3b480170ece 0xbc43958f3b1029 0x177447f80108177)) (q (w 0x180465f8ce70c22 0x1e4c49e8c690b22 0x1ef2080ce9b0c8e 0x404323872b008e) (w 0x2dc3bc891315aa 0xd0c0cb834f08ae 0x11e35c80170006 0x1afc36484ed142d)))) (q (q (q (w 0x5c0cb8823008e 0x4060dd80478ed2 0x123c402806109cd 0x38cc779848711ca) (w 0x1c0c1378a870d56 0x36543a78a610daa 0x22a4080872b1ed2 0x1de4489891b15aa)) (q (w 0x115c05b87930686 0x290c545834b068a 0x11c1b485910ece 0xc0cb834f0eee) (w 0x36546ce40b7802e 0x164405b86bf0d92 0x1ddc1a7804706d2 0x5c0018343032e))) (q (q (w 0x191c05d843e808f 0xd0c4118329016f 0x1d9c0238d0b0006 0x10ea001c6b9002e) (w 0xc5074017884a 0x5fc00840038ed2 0x145c1258ce70a3a 0xdbc008404786ce)) (q (w 0x1df205dc72b1e76 0x2044637891120c6 0x23ac10983b7123a 0x247403b87b11236) (w 0x2fcc2e341018426 0x213a08fc4b909ba 0x180c008407380e6 0x22747bf8e5b029f)))))) (q (q (q (q (q (w 0x7640d083fa82d3 0x185c056807b010e 0xcb20bfc36b1c12 0x23ac1f781e30be2) (w 0xdfc03941979236 0x159c48e87df056e 0x357408f9014833b 0x167c0b98a51056e)) (q (w 0x247440880030b26 0x14a0d0c91b1152 0x8940cb40539046 0x6ee2558e14832f) (w 0x420f4c30710f5 0x2d8c0de42378a8e 0x3aec35881a91682 0x23ac0f441bd9046))) (q (q (w 0x1094217888915aa 0x40ec48e89131236 0x268c1f482190ef2 0x33c50c8a0d140e) (w 0x380c137c76903d3 0xc348864302d2 0xad635c85d31046 0x208c00181691c05)) (q (w 0x21041ac8dc2856f 0x418c192819d11ba 0x8ac76a84e302a6 0x2834503896107d2) (w 0x33c2c987af0b6e 0x246c475891d1112 0x1de44898ad51166 0x1da4411800302d2)))) (q (q (q (w 0x7843488643056e 0xbf417f80031a2e 0xad40f7872b083a 0x6762e988230d72) (w 0x3a5c1b985fb00bd 0x1a345a082b3037a 0xdc2838d9f0b7a 0x208c0b48593056b)) (q (w 0x1b6c12e818e8583 0xfec3348f130116 0x35c46b586f50022 0x308467f812d074e) (w 0xb4632185b90b26 0x364c0e087a117d1 0x20fa0e0c8230e56 0xdc42008c3b0502))) (q (q (w 0x107c1908be905fa 0x164c0e0842108c6 0xb8641181330d22 0x104c1cb87591b25) (w 0x142c170827d200a 0x24441db90630266 0x65c44488eb1306 0x22ec3bc891d1236)) (q (w 0x28645068a071346 0x5a43218e03019e 0x1ae4348819d05a2 0x174c3b488230006) (w 0x341405a801085a3 0xe5c143875d1b26 0x35646158c2707f6 0x1de40cb8983003a))))) (q (q (q (q (w 0x164c6c480cf140e 0x380c3b488230006 0x1cac20e82fd04fa 0x16e432182d103de) (w 0xc0b4819d0d72 0x265200ec5d31046 0x2d60de8b871f76 0xa140cec769149d)) (q (w 0x30842df815507f6 0xa1600186910b26 0x364c3c58fe502a1 0x1a2c6928ea50842) (w 0x1a4400e86bf149e 0xb6c3b480030d72 0x7435c82b7050a 0x54635c86430652))) (q (q (w 0x107417e827f0339 0x740a881ef0e56 0x208c00186b90d22 0x2ca415285b082a3) (w 0x6744118cc70d16 0x7435c869102a2 0x3ff200ec0030b26 0x40141c681518ba2)) (q (w 0x154c2af8d110636 0x18343c683610aae 0x1cc452e81f50f6e 0x5a42c987b3077e) (w 0x20ec80d89bf02f2 0x16e427642859046 0xa1614282d19046 0xb4c259803501b1)))) (q (q (q (w 0x324412b88f90aae 0xacc0bb836113be 0xa143c081f50f1a 0x1cc452e87b70c1a) (w 0xefc2ae8b8d0a1a 0x20ec16887b30a2a 0x5e44df90c32036 0xc2c98169003a)) (q (w 0x9bc15b401d9046 0xc68b801d0da6 0x135c70f855682ef 0x35c44ee886c84af) (w 0x10fc1b282570e56 0xfec095856b02ee 0x406c2df8d9f02aa 0x7400185930eee))) (q (q (w 0x5de6f785d91046 0x2e94458823b0939 0x418c0a980fb0ace 0x3f342f79075023e) (w 0x167c1f4822b18de 0x204436980030b26 0x2b5448e87df107a 0xd8c48d88eb1226)) (q (w 0x2b545198329003a 0x33c00e83631226 0x1da415e42579bde 0xd8c5c380cf0202) (w 0x1da450c426f9046 0x37bc22b801d04de 0x5de15b817704ae 0xc0bb86910d71)))))))) (q (q (q (q (q (q (w 0x3d647cf8c0082ef 0x3c0c08480fb1022 0x3f9c036891d0696 0x1b6115877909c6) (w 0x95e31987651b95 0x6820bbc1770ba5 0x8ac7e687f707ba 0x247440888890da6)) (q (w 0x287c00e807706c6 0x5a42d98ab91472 0x208c06781770006 0x9bc0b48a6e84df) (w 0x380a137c8230006 0x109c2db80050a6a 0x5dc137801d0f5e 0x1a44160426f9046))) (q (q (w 0x9be0bb800304de 0x6845d2835d1d8d 0x14ac3fb811f0282 0x164c2cf907518de) (w 0x1434780770006 0x22a448e88110b6e 0x743bc891b11d6 0x1a2c38e85b08567)) (q (w 0x15740608fe50022 0x164c2e282030ac2 0x159458340c19046 0xfec26f893d1f32) (w 0x122473c898302aa 0x65c2df8d9f0972 0xa8480d8cff165a 0x22a4067859312c2)))) (q (q (q (w 0xb2a101c91b11d6 0x80a007c231001e 0x5dc00187790ed2 0x80e00e86d304de) (w 0x160408a87fb1129 0x684071811f0002 0x65c7e6907518de 0x164c2cf8a071176)) (q (w 0x1dc0b380cf0006 0x20442db80050d1e 0x1de448d88a9123a 0x21e2000c01d0da6) (w 0xfec06085c51b12 0x3c6ac8c2b02ba 0x84c49f89a514fa 0x81c115822918a6))) (q (q (w 0xc2c980010566 0x16dc00286d3019e 0x1ae2000c823003a 0x16dc002843f1652) (w 0x80c0008823003a 0x66f7826f02ee 0x208c2c986910569 0x1194217841e801f)) (q (w 0x142c43584150fe6 0x1b4c1db8e231222 0x23ac831891d1112 0x2060c3631236) (w 0xc1378793001e 0x42000c5d302ee 0x305c35c8b891e76 0x430c4b089bb07f6))))) (q (q (q (q (w 0x1da400180010b26 0x81c2b28686801f 0x2044454817309fa 0x1dc1b1891d1236) (w 0x26fc09e801d001e 0xc000901b0972 0xc00081791bde 0x440b280028003)) (q (w 0x3e00086570ca2 0x3a00ec1270d4d 0x3f946f8400f8ed2 0x47e44e8010822b) (w 0x7a4527846f0d8d 0xc0aec7691426 0x1944008865b0c8e 0x3c26d80010cae))) (q (q (w 0x5de32186b882cb 0xc1c21d416582ca 0x10944448ad511d6 0x2474489891b085e) (w 0x6861f487792076 0x7a66a7846f079d 0x6860d08a231309 0x80e2c9812d1ad5)) (q (w 0x352c137c5b91205 0x15946f8836b0a76 0x19cc0998617126a 0x65c47589571cc2) (w 0x7a410c87791236 0x18a4067896312b2 0x80c00784db0cb6 0x195c328801102ca)))) (q (q (q (w 0x2620cbc0030002 0xdac5b2853b04de 0x443b4893d1306 0x318400186570ca2) (w 0x19bc2ee86730aca 0x84c3bc891b11d6 0x23ac4bf80010c52 0x3c31487791236)) (q (w 0x2660cb800102ca 0x194400883310339 0x65e00180010cae 0x2640cec7691489) (w 0x59426d87af032e 0x432385d30002 0x8ac366409982ee 0xf644c48a2e82cb))) (q (q (w 0x24fc093801d022a 0x15c429080c10342 0x23ac33785dd0ce6 0x2b5445986291236) (w 0x26436987791226 0x195c3288011113a 0x1fca00ec0030002 0x258a060c3e9082a)) (q (w 0xb8c06089a5003a 0x22cc420886b11fa 0x4444e85210cb6 0x33c00186570ca2) (w 0x19cc2b3891315aa 0x246c475866f0bc2 0x18a404c86d30ef2 0x35aa00ec00f0002)))))) (q (q (q (q (w 0x164c32980c1824e 0x195c32880110006 0x65e00086291446 0x27401681bb09a5) (w 0x68606d80df0196 0xdb42408249015a 0x740cb8957126a 0x288c2b285710bba)) (q (w 0x18a400186730cde 0x195c32880110cb6 0x246c47584db0002 0x3c04c86d30ef2) (w 0xbc44018706803b 0x185c09383cb15c2 0x24fc4c2858b015a 0x44730820d0432))) (q (q (w 0x4544d84197840e 0xbdc4c48617024e 0x18a40cb800707d2 0xb6c4b141978022) (w 0x1c0c7264197832e 0x1cac237874f1326 0x8344c18773132a 0x1b4c3bc89130006)) (q (w 0xb142c5836d033a 0xc2c987af0182 0x195c32880110cb6 0x6820cec0990002) (w 0xdb424080ad0c2e 0x83449a89570b16 0x65c0ce89591cc2 0x23ac007801d040e)))) (q (q (q (w 0x1ebc3bc89131236 0x136c32d86470c52 0x4444e80990da6 0xc00086570ca2) (w 0x7410185d8803b 0x432b86510022 0x8ec4d8401d8006 0x4040a28a18832f)) (q (w 0x4044da81968203 0x3ec2ee8115001e 0x31bc2f7866f01ee 0x195c31480031f9a) (w 0x33c000865b0ca2 0x24743ef883d1022 0x246c475891315aa 0x264369801d0ef2))) (q (q (w 0x1f1c01690a08203 0x1204056861701be 0x24e44bd858b06da 0x81c10f821302ca) (w 0x120cbc1670022 0x40407b85dd022a 0x25fc0cb8fcd0cde 0x743bc891b11d6)) (q (w 0x18a400187af0b6e 0x432d86510cae 0x7604c86d309b6 0xf9c54d8dc91321) (w 0x9987d2 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,140202632470649),(1,17114497145),(2,8412152194057900466201),(3,8228216236355917185054),(4,4685968444011913281567),(7,140202161963129),(8,14631420108),(9,5172628524015820398903995317010484),(10,12953264180),(11,32154429962150614369998101988517061029858499624991),(12,631416521322206814367086944308),(13,76473007712841930940940328),(14,1148536110600429641),(17,1261025489527685125),(18,13023815693936053395461),(19,1032479775385655817067420942380),(20,128450877253388956818538501),(21,547232368628052524075070922804),(22,7379382258549992243241),(23,5172529480954918044955637892317236),(24,77078356169957470822301816),(25,4787215711312213236697871264686121),(27,15369674953),(30,309501634506863773921598185480),(32,6653437518339196800118881595760708),(33,4685909879624235917343),(34,9408979006507848056884),(35,42374172972746327403024976074647937065),(36,139103321989175),(37,125732122491488924701327367),(41,5172583969359257645684273605705780),(43,76472675374176390186410038),(45,140204712927447),(47,76170591758968490734878868),(52,1148544913941979177),(54,164714279970289145548658743920450169200665),(57,1480779323962796200058800211902473),(61,79723788034088),(62,1044945627757289607),(63,84121834545192),(64,631424985020559845970735890594),(65,110510113611816),(67,79723788017704),(68,2398355975300804935697),(69,84121834528808),(70,17047535718),(71,110510113595432),(72,84122371432488),(74,9150490359409638965264),(75,110511187370024),(76,554662125221656728397125492789),(77,7379346223155702169641),(78,7379382251952721133609),(80,24483625863555102978187268),(81,20771337619650504671431755893536186393),(82,15436873824),(89,8301958157964865118341),(90,23295247241032342235466059543969326990645839437849),(91,77077544409622790312165538),(92,1148541614467678398),(93,1148544913942257870),(94,7637744768021773295756),(95,77077544427637190095700009),(96,959382183109435545),(97,981896879624298639),(100,16712015912),(103,67),(105,257506036793998641153001570312),(106,707149264204210309),(111,7674638256168252833927),(116,16711360552),(117,76472749413385053704609954),(118,117658347577367),(119,1017933926738600083),(120,138555177050236),(121,69823915677937124003561619),(122,7748474770410060284051),(126,240188780772654411993527296020),(127,1071983720276877513),(131,22655416413519708907631435691055055124420672806925),(133,37782658519626953905217568),(135,1013428126611644569),(137,614054530986762204219399643177),(138,69219120722232883017269396),(140,84122639949876),(142,86321663205428),(143,1148557007831867598),(144,117107988783156),(146,86321931657268),(148,84122639835188),(150,117108257234996),(151,86321663090740),(153,117108525670452),(154,117107988668468),(155,5756068780064155664437),(156,1121514518138265747),(157,1139534415212847257),(163,77078171616883458881953831),(164,20771337619650504671476792990126907417),(165,10330568516987066195975),(167,1139532216055480524),(168,4624916815565301367709109046140981),(169,14020088499305101885472),(171,6789117975588439728263),(174,37222805974695662068848672522944585781),(176,14228062292),(178,552186244368318229646720376857),(180,9408979010357816893602),(182,227806659411078104409348145160),(187,1148536115432464424),(188,123709488275657),(189,7933059324528877953064),(191,527424420087501509101635117096),(194,1148524020670759033),(197,17047683126),(202,2150128559605231334346751075393563),(204,19647073881740212246355976),(205,1148541613527785625),(207,3579051189256885346329),(209,36889930966756450204000665196936855672),(210,631415614701629079690111230004),(211,136904230862944),(212,77077101642727926034350237),(213,990912328974688415),(214,227806659595640129534912806932),(215,16644882487),(216,8560118003803140194344),(217,9408879927316784029736),(219,7121298999746991915048),(220,1711436584052023349),(222,9408807868623234850973),(224,9408879931164336685096),(226,67102393467518591308046478),(228,1711436583582441549),(231,5172638440232512420829926620635289),(235,5172564143275981133106339327909940),(237,1148545463832207564),(238,1148544913472413897),(239,2799066147986894791331911963036175998576132229),(241,12987070831177568362525),(243,86440004095051986280595478),(245,17614096561584327188257083269163991089),(246,1071984268623061157),(247,9408879931163329945640),(248,17047715964),(249,10367633169960086642720),(251,631407152220891777286089515060),(253,80273342496888),(254,9408839382822892593309),(255,139653009956960),(256,614084758264845706201608011896),(257,968391031631585332),(264,69218124462921820847448209),(270,9150287705672744706081),(273,1040449724912885926),(281,869295894025199773),(283,14631403599),(284,123709689569486),(287,1013431976714297489),(288,1013428127954116767),(295,1012731670886960647221872500768),(298,77077322904561673210830900),(299,38219666089628405806045136477840015413),(301,20771337609743357579739415999789916185),(303,8707732500884695056524),(304,9408978994413287260212),(305,9150553418602596302968),(306,574474001627545014367587459225),(307,3568500369119495685656052648375407914512433158),(308,1139536613296578748),(312,1032552009625728512242911510572),(314,77076142290418560287391904),(315,9408979014206107172916),(316,881501563393400291938766487556),(317,8215069165220513699564082417418244),(318,95118829191208),(319,127008962355240),(320,90718635196456),(321,125905154768936),(322,77077323035183108256604200),(323,1130498624762978356),(324,125905692565556),(325,125905155432500),(326,774709854475821097),(327,1026915284114505769),(328,1026911433608568873),(329,9150242665829321605160),(331,2150098843603716459575852614696964),(333,1265580221278101524),(335,154487558414404),(337,4705979597358883394684320961953832),(338,127005338427432),(339,127004801294376),(340,30528956027997586175893521),(341,136353804386328),(342,126455515504777),(343,1116998273119723561),(344,623990696393653794982947364905),(348,32946918338680239438708780),(349,10921215611965601529864),(351,936859236700463144),(354,711654512695975969),(355,101716034101288),(356,626467785730337810705343070260),(358,16643981415),(359,16644882552),(360,1148544913673740328),(362,6789194543930004275240),(363,8560118009300832780328),(364,8560081975006121230376),(365,1008893188150665249),(366,8560118009300832550952),(367,8560118009300698333224),(370,981897982155620454),(371,207993875794555023565875363844),(373,980563370873363775201135149088),(374,29319919473846178935898120),(378,139103322202327),(380,1148557006153949346),(382,102266259734690),(384,96725429056282854917668884),(385,77077544427629490158862376),(388,1878069770264682541),(389,15385039467770274029593),(390,2150158270771006118239077379776518),(391,105016045478050),(392,129757339050160),(394,7859182271294428389428),(395,9335169515514951745656),(396,102266460979345),(398,106390084249001693230407705),(403,99135754568056224505602065),(407,9408970008657193992354),(409,7084346956006177234985),(414,1008892088639037473),(415,9408852907918982635677),(416,693321382779867144933582512148),(422,25692072022796618007052313),(424,32038674262801896899411984),(426,68009198652320438107217960),(427,11879702568),(429,1139536612759576738),(431,106114751766568),(432,102266460979240),(433,206716306792489),(437,11879456808),(440,12550823988),(441,12013690932),(442,9408911461862038233264),(443,136353804124263),(444,5111711971772292256281480848121877),(445,138555176222820),(449,11363757328497979400217),(451,1148536114023514271),(452,1008893187613794337),(453,9150296712871999447073),(455,1135023660840230966),(456,846777896962129972),(457,846777896961998900),(458,828760198978109492),(459,846774597487591476),(460,846777896022474804),(461,1139541562978214089),(462,16644751414),(464,106115287646248),(465,30528070408617470642593817),(466,8449599697538193727694),(467,101715093651496),(468,136901613223976),(469,30528955852333008231235601),(470,15638011944),(471,1753143),(473,136901614051368),(474,864792843481686057),(475,12987070831177366765599),(476,1116998273120534581),(477,1116994422614433833),(478,1116998273120534569),(480,139653278367799),(481,12885745728),(482,136896043286552),(483,981901830580838533),(485,5111711971772292256281481385705525),(486,69821922911600524665585704),(489,9372081020809457844379),(490,2109610781212800345787967090106385),(491,5172492350612421461391375986802809),(497,77077212206070737614905396),(501,11806208965891655467037),(506,1589788262325731336),(507,1445708812404367385),(509,9798992004),(511,9150598493086072537208),(513,139100906020916),(515,106115557072948),(516,106115556941876),(517,119860929085644),(519,9334921797191058325663),(523,139100905775156),(524,1139514621251829917),(525,864795044049289269),(526,1148548761762881695),(536,11806488200064071442464),(538,16644038776),(540,14362288214),(542,84627943648315083336130577),(543,1148539963723579554),(545,257513593465923039463133675537),(546,2150098845719631791801134525636612),(547,77078356084381927519526998),(548,9187478466036428816584),(551,1148522919883980959),(552,522459663867091640850098307217),(556,5756068751473296187416),(557,1013424279126270109),(564,6789108968389319204997),(566,16711688232),(567,1040457422635442381),(568,9298199461219823001693),(570,8412674674293281546372),(572,84628386424210550335725593),(575,116556286443604),(576,923344037020311688),(577,38388006873149807222235168),(581,841870561897736548819130556441),(582,1135030266232471759),(586,77078171553884201188122744),(587,15436611648),(588,11400650843037771669577),(592,41210855092472251018873273622220497016),(593,1121520016971981000),(594,1135023664799686749),(595,8523427204579470811176),(596,1031441426414805140),(598,8560320694376492990597),(600,954875284611965060),(601,1026932878649892996),(602,1026937276696404100),(603,1148524020469530799),(608,16711147574),(609,63144820480370397701593152072028954656),(612,6896603643066257636832965005320244),(615,1148544912062472232),(617,140204511338671),(619,1035941177416278150),(620,1035945575865442438),(624,10367430497531830239240),(628,8781713155606768681012),(630,9408884439714115543202),(631,631425893818069566222582956189),(634,959382179619610757),(636,614065412020146542477396090902),(639,12986944719391476154397),(640,9408979006508586254493),(642,4612122911576070422557),(643,968391031362986036),(644,5030552625516973389041000359534712),(645,15053020595190753755202),(648,990909028358987828),(649,9408879921819226218658),(651,1148541614467653789),(652,9408974512256620175567),(653,89464237222577361268318233),(655,583945645280939089262663028902021004730388),(660,8560118007649551155240),(661,871608923411475771952847912968),(663,139103322087612),(664,1044961021390094500),(667,1139537164662710374),(671,8744770119065946103968),(672,17047298174),(673,96718751479049958212427805),(676,1040432680737505320),(678,11806208971389683359769),(679,869298094524833937),(680,871608923411475773052359835680),(681,129756265242800),(682,12987079838376689000465),(686,126457260597391),(687,15638241320),(693,1031442526463230085),(698,37782658542155949306093600),(699,139646433427511),(702,9335065929421228744788),(708,123708816728209),(715,10201530392),(716,9408979019153909497908),(718,125731421515212475276140561),(720,1010191112170186327141122588703),(721,69823915646403678327701544),(722,15033426016),(725,2398355975300804952081),(729,138546787024920),(732,15638257704),(739,999917329072046230),(740,8301741978034784763944),(741,1121520017173307552),(742,9408979015306558734536),(743,95668719894569),(744,86871620378757),(745,15033376864),(746,1031448572635545640),(747,1004404982089474194),(748,10201538584),(749,631419545666086870025579544735),(753,136354877923448),(759,10330415394599735599109),(763,12839492374438441811996),(764,869298092712796223),(765,1017935026518900883),(767,345768926414258358594878222341092171448361),(771,9408979008708549034141),(775,1139534415010627648),(783,8302039252440206442526),(784,1135030266232471708),(785,116556286296119),(789,2150175607069896720337864199553028),(792,1387155418836803613),(797,4685909890617405841433),(798,2109551357672841624852033526038545),(800,9408852907918848819360),(801,1148544913002471464),(807,1148541613997547665),(810,8215247431306696700396243467370527),(816,1144037465621373086),(818,8228216240753963761694),(820,108312969494662),(822,8301741978034516303912),(838,15436906723),(840,1040453574143418569),(843,1878060425221546052),(844,4807240592208833571637136569114649),(845,8781713154505847472168),(846,1044949476249747589),(847,689131016531509288),(848,1013430326977044532),(851,66498484090637877402304657),(855,959350843269759108),(857,1139534415213011132),(858,16711942240),(860,1884281),(861,5030626912499423992621875676528802),(862,1071980420131061933),(875,123158792175712),(876,15033368672),(877,8560118002702353473576),(879,8486470664937689759878),(884,127007486189734),(885,1022420481855356980),(886,126458870571104),(888,6936804518167793008680),(889,118211795296391),(890,64382679281240604087320616),(891,6789122479188067000360),(893,70126183868674899044253736),(894,12953460776),(896,828752501658509364),(898,4361238031037259339522879969820697),(900,1387177408666705940),(901,17047535671),(909,1139516819134160936),(911,9334975841486903722141),(912,1135037413527748780),(914,19647332235236435579551764),(915,1148557006959034420),(923,140203236450511),(925,123709689569484),(926,1144045712428351662),(929,16912449639),(930,1148546011037573282),(931,14362280022),(932,887303695665373225),(944,567042432382932494873013756052),(950,208924121587804),(967,9298194958170220077161),(968,126456656355462),(972,9335092958719265743010),(974,117111142899764),(976,127008761045032),(977,1062962225491607592),(980,1062975419294580776),(981,1139540463332327612),(989,9408875427566387265726),(992,563003284097843229),(993,16913318012),(994,402911604467305548626650698080924291088388),(996,3449113),(998,4612172442925433061408),(999,1823994134176776196),(1000,10330559509787811454981),(1001,1842008532686258180),(1002,229254349103172),(1003,229252201357332),(1005,7859141721853539688500),(1006,3514653),(1007,3547445),(1008,38387453479834795660148768),(1010,9335169515514481582200),(1011,64987622054120955110260871),(1012,74961333834901890245099640),(1013,122408425186410819356295234),(1014,7933005276386017091719),(1015,257515709381282286892631638024),(1016,2040009),(1018,18740379517029239962648584),(1019,10330424401798990340103),(1020,136354877866039),(1022,869299194304913553),(1023,1148544913673560104),(1026,262470492037476332793191841836),(1031,3514649),(1032,3547417),(1033,12987070831176628543513),(1036,954848886466486293),(1037,3416349),(1038,27807507699133690547486740),(1039,9408839381174766108724),(1040,37782068079683264107937804),(1041,163),(1042,3514655),(1048,2213847997219260776468),(1049,1040449725382860936),(1051,1117012568382709880),(1052,3481897),(1053,123709488275616),(1055,8412674679794329354372),(1057,1783483730447679532),(1058,7140101458947501073167453675315225),(1062,702640713217089569),(1065,99135643833552435346219033),(1066,1026937826451808308),(1067,8449338455220539523112),(1068,17047404670),(1069,84122438541352),(1072,2040039),(1073,3383607),(1076,3547447),(1078,68916815457832183499653268),(1080,139103590383803),(1081,1017933926738911284),(1082,9408979010354259681332),(1083,4464580457792821968916),(1085,479138343962291096286975437379767795712031),(1086,176477790969924),(1092,3547457),(1093,1148524020469325969),(1094,1040449725718405270),(1095,990910129816969268),(1097,140202431144086),(1099,139653278392420),(1100,139102986444973),(1101,8191322758106250936466),(1102,140204712829133),(1104,8227810860160369786912),(1106,3449161),(1107,3481929),(1108,3514697),(1110,140204712517791),(1111,136903559659575),(1112,14610298737421724516418),(1115,3318109),(1116,17047691318),(1118,1265545583842869270),(1119,12986944727638216351775),(1121,99135754491495030840303621),(1122,229254349103124),(1123,13134536690777708732457),(1125,3514709),(1127,126456723136576),(1129,8486403073003550941265),(1130,139104127500494),(1131,1013431975707664541),(1132,77078356120405229933183133),(1133,1441187618040832017),(1134,2555846082063747991168796903096350),(1135,1148531168368902303),(1136,1148557008301170740),(1137,1067478469435760772),(1140,11437274089914821238809),(1141,3514721),(1142,959348643239198744),(1145,37782658488106155097006109),(1146,77075441242078467832651828),(1149,7674638256168252850309),(1152,5172588913865048104683166642749492),(1155,9408875423717089878175),(1156,11806479192864682352657),(1158,9408979012006949699732),(1159,1134992872366907445),(1160,12986944720490987782175),(1162,140202833731744),(1163,77078356124920376177696930),(1164,140202431144134),(1167,1387164214594281513),(1168,1026930674324283433),(1169,229256563753020),(1170,9408852905718483189919),(1171,1148540514352070815),(1172,1265580220472336404),(1175,2398346974700163596320),(1176,7121271961105254645893),(1177,32644834507266018540814344),(1181,1148544913740734662),(1185,70126183936239890450153512),(1197,549710364806472495737670254724),(1198,833231906056503320),(1199,702645110458195989),(1214,1531274456545304595),(1215,12986944728737324933137),(1216,8412399899736201928725),(1220,1878056573977665577),(1227,1148545463832068262),(1243,139105000005852),(1247,1148541614467752086),(1248,15089819494550180372486),(1250,4612140932572992053308),(1251,1148544911525945506),(1252,1117012568181407864),(1255,569517405582612531626422485140),(1259,1035953266741813289),(1260,1044962122310688903),(1261,2031743),(1262,140203706245335),(1267,16644751446),(1268,1044961021591658672),(1273,968387732828315801),(1275,869298643609600052),(1277,125907840344240),(1278,9187433413538822389784),(1280,123709823836367),(1281,9298276022415904407605),(1282,9297843628468399939605),(1293,18135842793220184280825864),(1297,4612122919271846379549),(1298,31434469571377318393446417),(1320,4464580457792821952520),(1322,1116972980930379896),(1323,102762421323924269041098781),(1324,123709958095055),(1326,140202833838287),(1342,77075551877505264414498868),(1360,9408708773485896532020),(1366,9408879932814342496418),(1371,1022438075987951764),(1378,11806208974138932191261),(1379,2892057),(1381,828757449729155124),(1382,1148524020670759074),(1384,1148536116574019782),(1386,3416445),(1387,194072191664188),(1388,1044961022799355956),(1390,140203706269907),(1392,544759509646406076895413289100),(1394,139102516387892),(1396,140204713017564),(1398,129757876101284),(1401,563000534513197081),(1402,25692072022792769380810781),(1403,139101174472756),(1406,990909030103982132),(1407,9150310206077084893214),(1409,123709958095049),(1410,10330469445491778330632),(1414,1148536116573626518),(1415,1148555358362935455),(1417,3416405),(1418,30528956037008634526957641),(1421,2398355985748044578848),(1423,30527332484806378459922440),(1424,140204712960188),(1425,589386341539979826604579982953533270966276),(1427,210469453936931386624741416977),(1428,127008962355252),(1429,16711753912),(1430,64383048216109430539526196),(1432,8301994212603360124980),(1433,2081016),(1435,1607818055877165076),(1436,139103590645948),(1437,846777895552704564),(1438,959370087072161844),(1440,7933005284632488460420),(1443,120960709206164),(1447,1139527817807241364),(1450,3416373),(1452,139101979771037),(1453,1265580219130355732),(1454,1535774206540029981),(1455,3726625148993387438100),(1456,29319587432472646057697300),(1457,959379434061930643),(1459,9297843613625530097688),(1463,1013428126947205273),(1469,16711688244),(1470,1044961022799651021),(1472,118211795796118),(1473,983009018693486852242999001106),(1474,563000534983155732),(1475,563003283292266521),(1477,169882935853116),(1478,1035942826683719814),(1480,959379434061930644),(1481,38385793119739176460476436),(1483,93398079867900730444095541),(1484,1121498015665127448),(1485,4612100385331395133472),(1486,31435797822528365793714184),(1488,2535558721303479567159450793091080),(1491,1044952225297277064),(1492,563003283292323869),(1494,66498779337604652276875317),(1496,11806488200064138469401),(1497,102762421323924269040902169),(1498,120960709206212),(1499,257520848090832965900962103304),(1501,900803498021822473),(1503,12885942336),(1504,1139514621251829812),(1505,4612122918174146920480),(1508,1139531116677685405),(1512,9408956492909435781240),(1514,1139534965237276850),(1520,2398355985748044546068),(1521,4612122919274463854624),(1523,1062977070509400240),(1525,8449437545957482864692),(1527,12544240884268099248148),(1530,1531345376119529545),(1532,574473397570256378651057291349),(1533,4612100396326712680473),(1534,3394583751268568899604),(1535,4612122914324849532953),(1537,563000535318700052),(1540,70126220915305778919956615),(1541,114859759342597481028755488),(1542,208923115102300),(1543,77077212197062438848536726),(1545,84628386289094863456772113),(1548,1026930671908069430),(1549,1135030266232430748),(1551,76473708689113982856069240),(1552,1040449725516685447),(1553,257520848017045989605989679112),(1554,14227923028),(1555,851275997957562420),(1557,1148538315798208669),(1558,1261083214357930004),(1559,1139538264443338916),(1560,67102393472023290916814995),(1561,2531609),(1566,828760199582089268),(1568,564564738362135384879714967593),(1569,120960574963845),(1571,125909249663177),(1572,29319845655362828647956497),(1573,29319845686869884097691656),(1574,1013431976647172249),(1578,37782510914143669815861273),(1579,4611924725152235003912),(1583,16711745608),(1586,154487558414356),(1587,176480005619772),(1588,1148541614467260561),(1589,10330613566177009647636),(1591,10330505466592283009046),(1592,38388006873149807557795872),(1593,8052809881137044388154088483864581),(1594,89464237222577360865640456),(1596,2039880),(1599,11806353092076122742801),(1600,235299515310100),(1601,29319845655362830996938769),(1602,123159664394295),(1603,126454038192152),(1604,68725181423645),(1605,122060220833942),(1606,15033172055),(1607,8302025743298712887456),(1609,11806479192864883712025),(1610,130857454641328),(1614,140202632265903),(1615,16711983288),(1616,2535563669436711720926666868187157),(1618,1139511872674177076),(1625,1265562078530674713),(1626,990909029500035205),(1627,702608274738290709),(1628,869298643609600157),(1631,1013431976714281105),(1632,7121289990347775271057),(1633,11363464594522804396052),(1636,828754151395762311),(1637,3481957),(1639,563009332753899549),(1640,136904834842678),(1646,1013430327111319709),(1647,7416419867934143488133),(1648,1878069770600488980),(1649,828750302635278469),(1650,240188780329932554224498057238),(1652,846777894210412596),(1653,1035937873579024425),(1654,139105000005820),(1656,127008761307337),(1658,959382182505422900),(1660,1022420481855488052),(1661,140204511650014),(1662,1022418281489924148),(1663,968391031027605556),(1666,9408884439714182652111),(1669,1753174),(1672,1135037413527888044),(1673,15301861476),(1675,1148536116774953113),(1676,5756068781163868618805),(1677,140202833731774),(1678,1139534415213011092),(1680,29319845686869884097708052),(1681,9150287705672744869909),(1682,127008962699471),(1687,9150598491985956544632),(1692,139654620708919),(1693,257520848017014461657402974216),(1694,1265562078530797588),(1695,37782068115730203068801032),(1697,1139540462862344349),(1700,14647012062339038109700),(1701,126454038732824),(1702,138003139313814),(1706,1139548158973976733),(1707,212945636025492529259076435972),(1708,968361341596360756),(1711,1148531715977003167),(1713,515045321926098099812703469702),(1715,118211594543254),(1716,16711688345),(1717,117112082899092),(1718,1607840596335435817),(1719,9408979006505968984116),(1720,1148544913002610895),(1721,1531277205727518788),(1723,12987079838376621940768),(1724,12986944727088862855199),(1725,1148536116775346326),(1728,38386973855492673059938324),(1730,140202632405182),(1731,1013430877136019657),(1732,8523395679382683246727),(1733,11806208975237504294929),(1734,13134545706772720951337),(1737,1148555359436914878),(1740,8302034753246813757597),(1741,2040037),(1744,1148536116574019785),(1745,1139528917520589001),(1747,9150589481488032718968),(1748,16711360564),(1749,999917328669024391),(1751,1139536614906896436),(1752,954848891298914397),(1753,828750302635253896),(1755,123709353992352),(1756,1139534415212568733),(1757,139103724937380),(1758,9298167940976811319452),(1759,10330613570575056158737),(1760,9150292209824074612856),(1762,14228070484),(1763,1396146124343336982),(1764,1139528917520195737),(1768,12987070831176964505632),(1769,12987079838376688607257),(1771,139101979516989),(1775,1071983719337238694),(1776,11806208974138932191257),(1777,74961555258889419034435704),(1779,9150553421901131186296),(1780,968358592548855860),(1781,1148541614803312848),(1782,120960574529683),(1783,13422764104),(1784,990910129817288852),(1786,262470492148165809933201719312),(1787,1013428127551135879),(1791,140204712902719),(1792,136349643104280),(1793,16912449657),(1794,990910129816969369),(1796,7563957791726800871560),(1797,10330316306611035054088),(1798,93695551328666361425813529),(1799,8486204891529061244949),(1801,87),(1802,1130524467044843668),(1805,1139542110049198132),(1807,9150634525732254580777),(1808,11806353092076257116189),(1809,11806479192865621934111),(1810,1878056576125411401),(1812,1711436584052072507),(1814,11363577191111498047513),(1815,1148544913740849353),(1818,990910129816936500),(1819,1031445275377049801),(1823,138555176222816),(1824,140204712960220),(1827,887310291930628229),(1828,11806479192865823432736),(1829,15089819494548301324294),(1837,1148557008100360354),(1842,1148544913942175945),(1847,140204712976574),(1849,70126147164364328548991125),(1852,12986944727637813633041),(1853,77078319204407881946759340),(1854,21103603984443212250100241678670749713),(1856,11363649245956354154516),(1859,139101979811997),(1861,1391669466240679972),(1862,3837377668280903606292),(1863,123709823656081),(1864,16644882519),(1868,1148538315932745878),(1870,7932928701997742448692),(1873,17047535742),(1876,2080889),(1877,17047683192),(1878,1753209),(1881,16644751480),(1882,2031830),(1885,1148536116775346377),(1886,10330505479785952755729),(1887,1878047777884643353),(1888,8523364151436311257238),(1889,250091696365773224897927086088),(1890,1012719580079089380500709834777),(1893,2150098845719447346883892655210500),(1894,1000352269719158943043914375200),(1895,462799306878925532512718438117670727499780),(1897,1878069767647240212),(1898,96718677692073663508422681),(1900,2576128492272046993798201755557932),(1903,9335011874131408052381),(1906,1589824000480419869),(1911,1040445876622377156),(1912,1139536614907257008),(1915,1148544912062988454),(1918,119688268305299409180672066),(1924,129757876101316),(1925,14905446628856175190060),(1929,120410818715796),(1934,136902083805237),(1935,9335174023512558469308),(1936,77078356052838589326934068),(1937,684593876228808725),(1939,14905446628856040955950),(1942,5608481308422950846488),(1943,9371648634557662142485),(1944,9371648620262064889941),(1947,125907840344228),(1948,564561109960881122918252380185),(1949,140203236532443),(1951,2031703),(1953,15435751478),(1955,75262753547472618738327606),(1957,628933991856331618599284678697),(1958,9408956494009484279928),(1960,16643981399),(1962,74961702819324609671962744),(1964,14647012049144898576388),(1966,1265558228562255897),(1967,9150233644879191466009),(1969,126454038454296),(1970,38385793119739175319576596),(1971,1884247),(1973,5756068766866458976280),(1974,9335169517714511872120),(1975,8052809881137044388154088483897365),(1976,1139531663682060445),(1978,2576106207839370768051042945015828),(1979,136904834859108),(1980,15436283928),(1982,1148557007965921437),(1983,140204712845519),(1985,139102986657980),(1986,15436791862),(1988,9150287688079015387221),(1990,1878056573507805204),(1991,18135842811238431282331656),(1993,1148544363515273416),(1994,11806208971389616332832),(2000,1013430876397346969),(2001,74959046177398833338679416),(2003,2039895),(2005,10330505479785952739345),(2006,983127),(2007,8560226109437932413063),(2008,10330469431197724491796),(2009,1044962121573064870),(2010,614073875976916142143262736504),(2012,8486186851289075605528),(2015,1265567024185417748),(2016,30528070408617470642561044),(2017,14647043593583743614985),(2018,76472970774313938152071325),(2024,66498779238544706290983045),(2025,139103322226893),(2026,4685909879623765975069),(2030,1026935627428962436),(2031,544758000149532182776164556934),(2032,15385147560759206092853),(2033,89464347903048400192700433),(2034,1031444175731146949),(2036,8194885799887723414043628885344281),(2039,9408879927314166833284),(2041,4686035998006323879967),(2045,22065110055969149971275796),(2047,9150485859658302169097),(2048,8194885793540530675556662273974297),(2050,105565935476894),(2051,1044949476249731207),(2052,3578961113414436593686),(2053,140201625657503),(2055,8486511133003174191143),(2057,68916630976878448095764628),(2059,574474002033148173767836598407),(2060,36572699560733811843211284),(2063,3800484180133484503060),(2064,10330559516384881221654),(2066,3726625148993387438105),(2067,139648178266136),(2069,1062976521022079152),(2071,8781690632659889864870),(2074,8412728730129971986462),(2075,1387177409069359124),(2079,99135754595081671299113028),(2080,19647258425753687946420244),(2084,37782658398028115235643424),(2089,3726571094801333297157),(2090,139653413404744),(2091,122060220391571),(2094,38385793119740276307656724),(2097,12987070831176427577376),(2098,96725429056282854917644313),(2100,309514328670786163637647212552),(2102,120410952949910),(2103,4611978786491584512032),(2105,10330505465492771381255),(2109,11806479192864413949969),(2110,123709756727446),(2111,69219231389185426411004063),(2112,1040457423105220809),(2114,8523395679379462021252),(2115,702645114753835061),(2117,959379434061930649),(2118,76775497453693314849685697),(2119,9408807857625500999837),(2120,15385147562958632165449),(2124,1148542163887808564),(2126,7674714813513627435144),(2129,999920077985456290),(2132,9150287690829337894965),(2133,3925101313739088702876491449669232917922283552),(2137,1139534415682314385),(2139,8781663611061588770958),(2142,8117504253867792375965),(2143,9150598476589773553692),(2144,136354877718583),(2145,1148541614467727495),(2146,544758000333796956032067608629)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755941 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4323801d0ba5 0x25dc6d18966803b 0xeb404b8ba68203 0x4060808a6f032f) (w 0x65c32d864702b9 0x432b86510022 0x132c6a5415d8006 0xeb424f858309e2)) (q (w 0x2274080815d12ce 0x195c32880110006 0x4060bb801d0002 0x247a0aec89d14dd) (w 0x299424482731d16 0x185c09384a90b6a 0x9cc5d4417787d2 0x676511898a832f))) (q (q (w 0x1944008862902ee 0xc00e80010cae 0x33ac237892082ef 0xc51381770343) (w 0x432b86510022 0x3bba0bbc00f003a 0x160c35c81bb8996 0x19440088177093e)) (q (w 0x5de00180010cae 0x127c2c181bb1a95 0x1944008801d12ce 0x5dc00180010cae) (w 0x144c3e141018202 0x40444e801d14de 0x432b86510022 0x6720bbc8230006)))) (q (q (q (w 0x4431485930182 0x7400086570ca2 0x144c35c419d8006 0x440808177033a) (w 0x208c00086570ca2 0x4042898d4a82ef 0x4400e817712ce 0x208c00086570ca2)) (q (w 0x834060898a8203 0x742c987af0cca 0x432b86510022 0x2a435741778006) (w 0x13342dd8d63030e 0xb14049858509e6 0xc0bb849f2116 0x195c32880110cb6))) (q (q (w 0xfea049c2070002 0x2a65c084f3009e 0x16140de8b63078e 0x83424f893512ae) (w 0x24c4ac8967042e 0x4432d80030202 0x7400086570ca2 0x2d046de87e68127)) (q (w 0x1e742d6813311da 0x141c6d1849f1ad6 0x164c049820312ce 0x194400886470006) (w 0x208c00e80010cae 0x40600e8dee8127 0x294403083ad09f5 0x17742b285b501ee))))) (q (q (q (q (w 0x246c475866f0ce6 0x127c04986290ef2 0x432b86510022 0x3f7c68c41778006) (w 0x302404785330b5e 0x132c44684f709e2 0x23e411849f0b26 0xdc3c780b509e1)) (q (w 0x5dc35f808f0b06 0xc0808da3093e 0x432b86510022 0x572047c09302ce) (w 0x28f4001806d07d2 0x199451381a114d2 0x195c32880110f5e 0xc0008093003a))) (q (q (w 0x6f412b8e0280db 0x21dc09e888d0b82 0x19bc2ee85b501ee 0x164c3bc891b11d6) (w 0x24c0b3801d0c52 0x1b405ac49f1b46 0x195c3288011011e 0x275a0aec0030002)) (q (w 0x5742c180370376 0xc047806d093e 0x432b86510022 0x5762af89e880db) (w 0x7540e384d307ad 0xcc2a287550eba 0x3f943878115217a 0x195c32880110006)))) (q (q (q (w 0x1ee2019c8230002 0x14ec38b8e15030a 0x299c39589c70e9e 0x9cc1c0876501ee) (w 0x2e1c4c5803314ca 0x19cc2ee8565001e 0x246c3ef88eb0cde 0x443148779123a)) (q (w 0x400e86570ca2 0x23c03680930006 0x4400181a11046 0x23c00086570ca2) (w 0x194400880b5001f 0xce00180010cae 0xcc289803713ad 0xc036808f001e))) (q (q (w 0x432b86510022 0x16143f3400f9046 0x185c0de8b911fbe 0x19944bd8939093e) (w 0x1ebc10f82290426 0x195c32880110cb6 0x2d0405440339046 0x16b43ce81331b7a)) (q (w 0x141c6d1849f1ad6 0x24c019800f0202 0x4432380030b26 0x7400086570ca2) (w 0x6ec376400f9046 0x3c531849f0b06 0x19440088647003a 0x600180010cae)))))) (q (q (q (q (q (w 0x25a2007cf311505 0x4754401d88b2 0x382406180dc8067 0x23e1b5806d8462) (w 0x1b4049c57f0021 0x24f2054c36b1c12 0x288202bca1f00ae 0x1eac61740b58002)) (q (w 0x29c44638aa88187 0x199c127850a81bb 0x42080c62d0ada 0x23ac42241778c36) (w 0x61644188870f92 0x29c055844f0345 0x2364574419d9046 0x20120d0c8231efe))) (q (q (w 0xf641f28b59046e 0x22243ef83008347 0x18411880a88377 0x285c3b58a208153) (w 0xf6c7c181a2837b 0x208c7b8832107b2 0x68438581bc8347 0xf343fc41bd90c2)) (q (w 0x27242478b590832 0x14043038aa514da 0x1dbc5608e411efe 0x208c2ee81bd143a) (w 0x5d40548950837b 0x3afc44040a99f56 0x21840d08ea2838f 0x245c3978aae8343)))) (q (q (q (w 0x1c4c5ac86c30832 0x3dfc3038aa51392 0x34e441186bf1c82 0x7562ee81bd143a) (w 0x29b450e85011a71 0x25420eac82303aa 0x23e41b8095011e 0x4204ac8bd18d5)) (q (w 0x1d5439a81e996fa 0x26dc5e487530e96 0x10c50a89a30e1a 0x283450b81a30d86) (w 0x21840d0876f1432 0x33c7b883570fe2 0x6f40ea88230d7e 0x6862ee85df0bce))) (q (q (w 0x208c72d889d17a1 0x29fc0eacd39037b 0x2b020d0c5dd0342 0x68450e420d8ed6) (w 0x7560ea8a1c8343 0x68410bc0c90ef5 0x150c28f88868343 0x1c3434d4237844a)) (q (w 0x93e82e8a1c8477 0x16bc07b822507ce 0x266c0de8ac10b26 0x369c07587e884af) (w 0x4102075cda31886 0x29fa137c10507ce 0x30840fd425784ae 0x95a08dc5930236))))) (q (q (q (q (w 0x6842ee899b0bd6 0x396c32888d48343 0x95e4118f7f15d2 0x3be008868d01dd) (w 0x1b7c6b38da31c6e 0x164c68c9087026e 0x68610b81a08543 0xace4ba81270b5d)) (q (w 0x29fc4cd82b58b26 0x40dc61980a8856f 0xb067b78724857b 0xb0409f8c731eb1) (w 0x1f2447589111162 0xfa476a8883110e 0x2e444e442c18456 0x12546d081a90402))) (q (q (w 0x2872100c8230b26 0x2ad416082c58856 0x1542165ca6d14a6 0x1f3445886930d2a) (w 0xb5c14a839f1a92 0x9ac43188a511d6 0x41bc43f8883110e 0x8ac82983e91c92)) (q (w 0x1224270817284d7 0x35247e18567097a 0x210c40287cf1c2a 0x10a42118f0b1b26) (w 0x3dc07d826b0842 0x28741dc82bd20a6 0x2afc5298ab508ae 0x30ac2dc822b02ce)))) (q (q (q (w 0xbf417f827f154a 0x196c20e81ef06c2 0xb3c39582cb1372 0x2b0415b820114da) (w 0x29fc2f085ed0bba 0x2afc2f8899b0bd2 0x68621a88230342 0x2e4407b90411439)) (q (w 0x2b046d081a91392 0x208c2c980430432 0x9fe3b9838e84d7 0x11fa0d0c2170341) (w 0x9fc23f42b78ed6 0x33942f78444857b 0x23bc2b386391022 0x10bc1158017100a))) (q (q (w 0x24ba00bc2c1084a 0xfa400b834b04da 0xb2e1158a53156a 0xb4e692846f1391) (w 0x1fe2170c26d1741 0x28740a48aa505a6 0x2ad416589b91856 0x118a165ca6d1d56)) (q (w 0xb161f48219058a 0xace2c982cb0565 0x26e46f3888d059d 0x266c1598cb504d6) (w 0x2922135c3e914fe 0x9b413980171b36 0x3632136c07720d2 0x2994159c273166e))))))) (q (q (q (q (q (q (w 0x29c47c986571fca 0x410450c826d14ce 0x8ac43083e91fe6 0x2d6c0ba426d8912) (w 0x3dc13689a900ee 0x8ac8518bb5168e 0xb8400b426d9046 0x297c4d586cb00ee)) (q (w 0x9b423f8a7b147e 0x41541158ffa802f 0x428c5a3865b01ee 0x9b6411886107d2) (w 0xed40a48c9f14ed 0x29ec52f8457071e 0x9b40b387930bd2 0x178413580170bba))) (q (q (w 0x6842f485f10bda 0xed43c140178bba 0x2a0a136c4570dde 0x9b400b42cb8ed6) (w 0x17b42f0826b02ce 0x17740d085e90be2 0x26540938970802f 0x25bc093899284db)) (q (w 0xb8e32c907e85c3 0x9b41598d9b05c1 0x2ed45a3848901ee 0x5c15e886107d2) (w 0x17c42f685e104d6 0x6842ee87930bd2 0x1b441698aa4802f 0x2afc2ee81d484d7)))) (q (q (q (w 0x2044133426d802e 0x1c3424542679112 0x2a94589868b0daa 0x29b41a090251012) (w 0x140215ec10d0456 0xba675582e19046 0x17ac4cd8aaf057a 0x5c55f826d14fe)) (q (w 0x390410642bd8342 0x17745369025154a 0x266c170820c85df 0x29fc15e82ef0bd6) (w 0x68400b8abf04da 0x29fc0ea8abe84db 0x29b20eac0170bba 0xd3c00442bd8226))) (q (q (w 0x2df40f689510e46 0x12c414683d90d4e 0x3c24560803b0086 0x36ec36a8e410e1a) (w 0x2afc15e8aa50d16 0x622004c0f70b3e 0x8bc07b8457055e 0xba400489b902b2)) (q (w 0x5c55f81a10bba 0x17ac4cd826d12ea 0x3904755400983aa 0x17745368b5f154a) (w 0x75400b8abf0342 0x5c55f82e90012 0x2abc0ea85eb1336 0x95c0464009859a))))) (q (q (q (q (w 0x5c2ee8ab110c2 0x2a0a01dc00910c2 0xed20eaca8104ae 0x7545a3877f024e) (w 0x30bc3a486a283db 0xa82136c9b70eaa 0x21842c98b471886 0x1b8c1e08cd0851b)) (q (w 0xa861bd82570ef6 0x2d1c24480f71d19 0xa8461286c5176a 0x2400b81a10bba) (w 0x1c3413642a18076 0xbc444b826d8dc6 0x208c2ee82571ee2 0x2a9c1da8c9e857b))) (q (q (w 0x3d2a15ec457057a 0x17743f882570ed6 0x13ec0308b1e85d3 0x1bbc2c7901f0912) (w 0x8ac5128a6f12a6 0xba450289770562 0xaf434782730d8a 0x15c4d142bd8b3e)) (q (w 0x68c5af83d50086 0x1dcc50c8a0d1832 0x68c6b64043819e 0x225c0218abb01ba) (w 0x95c3bd86bf0dc6 0x179c2ef85dd0fe2 0x10e3a182bd019e 0x129412b876b001d)))) (q (q (q (w 0xec150859f0086 0x17740d080170012 0x20ec0e686b28013 0x2a5453b800f9a3a) (w 0x3dc6eb82b2802f 0x2d1c62184890966 0x9b43f88593176a 0xee4118f7105e2)) (q (w 0x3f4c1138e7d0c3d 0x28042be8011128a 0x297c4b48f270946 0x1b1401d8a7b14ea) (w 0x1e4c22b85b703da 0x5c13983210fe2 0x208c7b882f104da 0x10e29b8a96802f))) (q (q (w 0x21840218e051849 0x15c00b821680af 0x17dc45b88610086 0x6d400485dd0f26) (w 0x3d9417189ae802f 0x15e1f4896d152a 0x37681a8f6512dd 0xfa42db80571b36)) (q (w 0x366c3238aa880af 0x253202bc057034e 0x299c35f824b1fc6 0x1fc43bd883b1072) (w 0xacc1c28a9710ba 0x122407b805704e6 0x21848518bb5168e 0x128a02bc82307d2)))))) (q (q (q (q (q (w 0x22145d841a19b0e 0x1c41618a831072 0x26ac4a2834f1bd6 0x442c3845b0b12) (w 0x29dc13986c50342 0x29d44b48d9b1402 0x8e202bc05708fe 0x28047d081a38342)) (q (w 0x7b67028a75039b 0x15e0f68057042d 0x2aa20f6c3e91725 0xfa406e42278566) (w 0x5c02b8e3e81bb 0x2a5200bc0090bba 0xa861368057a04a 0x2184021825703fd))) (q (q (w 0x4347ae816a8087 0x18f4219897883ff 0x25bc4ac893504e6 0x353409e81ff12ce) (w 0x151425a800b09ae 0x1a245dd820703a2 0x16243d283d91f42 0x1c4c5ac858708b6)) (q (w 0x1dec10b80110d7e 0x10c6cd8a0105ea 0x21842cf87f104ae 0x10e00b80090bba) (w 0x3720e8c0090d69 0x2c9c49c40dd9302 0x10cc58d41ff92b2 0xfa406e827303fe)))) (q (q (q (w 0x9cc0868a2481bb 0x2aa44aa89790d8a 0x1a2410380dd1566 0x16246f5867f08b6) (w 0x28040d080110b0e 0x21842ee85b71b36 0x26cc0868f6481bb 0x37471f41ff92e2)) (q (w 0x74400b80090086 0x3760e885dd039a 0x3a8c1f4876b03fd 0x442c38deb08b6) (w 0x7364308a010342 0x337c3f68db307f5 0x48c1fd41ff812e 0x216c0c6818f02b6))) (q (q (w 0x91c1d981ff0272 0x38fc0e880dd039a 0x242ee80170086 0x38dc24f80ee802f) (w 0x346409b86df1ace 0x2ed45a38c43210e 0xb2a021c8610b26 0x68400885871bd6)) (q (w 0x10c23f8a751402 0x1cf418c86bc81bb 0x106c2ff878905fa 0x1c4c2c3852f0f4a) (w 0x95c4308a010022 0x38fc077c82305ea 0x48e35a84570bba 0x264c3778b971d01))))) (q (q (q (q (w 0x17d41f48d9b1e72 0x19fc52c81a2826f 0x4dc4ab41a38c8e 0x1ad44af81230bea) (w 0x1dac4ca4123842e 0x177409180dc826f 0x69a06ec0170012 0x2644308a970566)) (q (w 0x2d1c07b80e90912 0x3ba04cca75176a 0x10cc4d1412388ae 0x2d1c53c41cd885a) (w 0x7345f080f70ed6 0x19fc3448649040e 0x28040d080110b0e 0x264091890f10c2))) (q (q (w 0x3dc7f282268247 0x2d1c322863f0912 0x2acc1f390a3176a 0x2184091899f1506) (w 0x3a441180990346 0x1b8c5af8a948133 0x4443f8877b14c6 0x4da091c991042e)) (q (w 0x17740778e3f0bea 0x3a8c091886108ae 0x177409181a310c2 0x5c06e809901d2) (w 0x10d400bc0090bba 0x2b0432382848133 0xd3c0e3845e81bb 0x2d642c483d912a2)))) (q (q (q (w 0x26e41c589c90866 0x25d46dc82f51402 0x29b4185859c81df 0xd840ae87a3154a) (w 0x161c2c4840512a2 0x28044e48b590e26 0x30b2091c82305ea 0x19241ff8e090716)) (q (w 0x2544859824b06d6 0x4de4ba810d087a 0x3be4ba80ef0245 0x1a04647907d0471) (w 0x91c3248b6f02b2 0x1a0c2c383fe8247 0xbc41e5415d983e 0x37c06d81830196))) (q (q (w 0x7b2065c0ad1c12 0x115c1a1836706f2 0x37c0658fb48307 0x26e422b80ad0306) (w 0x276404d40cb957e 0x2a9407f86d50d16 0x2d540c3891f155e 0x220407b876b0e46)) (q (w 0x362c1a78be10fc2 0x98c0658951042a 0x2b0405985870866 0x18a4322864707fe) (w 0x2afc1f481231372 0x91c341824702ba 0x2b047b289b88137 0x4141f386470c92)))))))) (q (q (q (q (q (q (q (w 0x42059c99b12ea 0x32e7e982f51402 0x2bd207fd0c50b5d 0x3cec7c941838686) (w 0x29742c685870022 0x26456081c79bd6 0x177400480171532 0x3c747e281608013)) (q (w 0x5e3bd86e30fe2 0x177400b80431319 0x40946438f46802f 0x167c6208d1310c2) (w 0x85c3f8877f002e 0x1dec371800918f2 0x29dc10f83a2802f 0x25b204cca7512d2))) (q (q (w 0x226404c85eb0542 0x5c0da80431882 0x85c3bd8c790dc6 0x5e00485dd0fe2) (w 0x334415987951265 0x26635f8861142e 0x25bc4a585710e09 0xf144698704839b)) (q (w 0x136c43081cd203e 0x2eec3b78098839b 0x2e0425c87c309b6 0x324240866102be) (w 0x31e426d877b0966 0xfec3798bbf1b36 0x10c6f6848901ee 0x164c5da8b471886)))) (q (q (q (w 0xadc3d788610bba 0x28e204cc0170012 0x25b20afca2d0bd2 0x11b415885e900ae) (w 0x167c0af8d9b18f2 0x15e00480170132 0x7c204cc15f1451 0x5c15b85a50bd2)) (q (w 0x1ebc2ee80572146 0x2e3406b40179046 0x17a453c40578aba 0x2d9c4b440d79562) (w 0x7461f88cc282bf 0x40940ea803b0519 0x2acc44c826d1552 0x218412b8c791476))) (q (q (w 0xee00485dd0f26 0xec12b846d1475 0x7201dc0090bba 0x258c4bc8f7d0086) (w 0x7600485dd0076 0x5bc3ca86971011 0x1b0c50381451062 0x44517849f144e)) (q (w 0x195c24480f71fca 0x2d1c0b280070ca2 0x28c404c90a3176a 0x21842ee8a3b1472) (w 0x3a3455440079046 0x9d410381cc8077 0x1d3c3998cb904be 0x14f4240803b0e8a))))) (q (q (q (q (w 0x1afc47184b31fba 0x31e4148877b0fe2 0x1bcc5da84891b36 0x10c6f68c4307f6) (w 0x164c2ee8b4701ee 0x9fc06b403b9046 0x12fc186409990c2 0xec04c40d78976)) (q (w 0x25ba003c00708da 0x1dec7f286bf1d1a 0x194432b848901ee 0x428c5da8b4708da) (w 0x1c4b1815f12f2 0x5c00485dd003a 0x1e43080a51046 0x164c0754017886a))) (q (q (w 0x6f4560401d9046 0xee00385dd002e 0x10fa04cc3ab12a1 0x208c44c8e8717a2) (w 0x266c00b8ac101d7 0x177401d8a7f0bd6 0x1c0048a371532 0x3f0c6a481728077)) (q (w 0xff42eb81d882bf 0x341248fd1014e 0x190c167400d8262 0x2451b80171582) (w 0x1a45574131800e 0x28741dd877308e6 0x208c21f8365081a 0x2a940518a1c82cb)))) (q (q (q (w 0x29b44ba8ab502ca 0x208c84789b90402 0x45407b82ec82cb 0x29fc1008a6d00ee) (w 0x26e410985dd0bd2 0x266c0048a37211e 0x2c8a08ac8230be2 0x2edc477814301ae)) (q (w 0x84c03b867319ca 0x28c17680fb0212 0x2ad408a8aa504e6 0x1dc2f085ed14a6) (w 0x17a453f820114da 0x423c4dc82130bba 0x17c44cd8009146e 0x13404e40d79046))) (q (q (w 0x3424080ad01b6 0x15c44a8824906da 0x194432b80d70aca 0x423c0b2862917a2) (w 0x8045368009146e 0x17c44cd89750262 0x17a453f80171582 0x177454c803b157e)) (q (w 0x3252006c823000e 0x2abc39581db138e 0x29b400686bf0d96 0x5c56081310402) (w 0x17a42f88a7f1336 0x2a6451b803b157e 0x208c00485dd000e 0x360248a1c800f)))))) (q (q (q (q (q (w 0x5e31f86450749 0x256a01dc4911185 0x310c2d780ff210e 0xb3a026c8230b26) (w 0x28dc0038eab0ffe 0x17d485f409d8012 0x5e42c68a7f0d12 0x2b60068abf0bba)) (q (w 0x387c13986992119 0x13400b867b154a 0x3455f8975155e 0x28040e3883b1336) (w 0x27c249802881af 0x5ac09f81430f8a 0xe0c404883510ba 0x9ac55282731312))) (q (q (w 0x13431f80170ede 0x2b044a880d70d5a 0x3a3c50089b9040e 0x29fc120883b038e) (w 0x266c2fa810507e6 0x3455f8a530bba 0x2b4536809d00ee 0x25d40038009146e)) (q (w 0x208c1dd82328053 0xd1c7ac80d2809b 0x12ec77e88050532 0x744384803b09ca) (w 0x20244068b55114e 0x1344dc820f0682 0x366465f856512a2 0x1dc5298ab50bba)))) (q (q (q (w 0x17cc2f28975021a 0xa4126883b14fe 0x274365800d157e 0x2451b80ad14da) (w 0x191c106403b800e 0xee0038aaf0076 0x2a9469280bb1d55 0x93441d8a7f204a)) (q (w 0xa401d8a6d12ea 0x2451b80ad013a 0x3dac4b44029800e 0x183c7a38cd08077) (w 0x126024877f0ef6 0x29dc1f982731f1d 0x2eec1038d9b131a 0x3a3c2368c7909b6))) (q (q (w 0x124078803b1032 0x1a2412680430012 0x28040d080110b0e 0x1362ee8029000e) (w 0xec02685f51e71 0x136c021804901e2 0x242368c79049a 0x442c386891b36)) (q (w 0xa42ee8a010342 0x233c51d403b800e 0xa443081a30076 0x1e00485dd000e) (w 0x16bc621817b0d5d 0x1c6c7c48a7f0b26 0x98c6b340298bba 0x29fc62185ad1fca))))) (q (q (q (q (w 0x1d5c3c3899b0bd6 0x177459c89b70822 0x407c557403b946e 0x16b407b811b0912) (w 0x29fc2c985af1886 0x3aaa024c0070bba 0x1242f5899b01d6 0x2afc014803b154a)) (q (w 0x2451b80070bba 0x38144cd40299532 0xa42f485f114fe 0xa600385dd1532) (w 0x94c2fa883b14fd 0x28dc003813b157e 0x266a01dc0290012 0x28dc014803b021e))) (q (q (w 0xf0a014c0070012 0x59c01483c51ad2 0xf12003c009000e 0x266b481670786) (w 0xb3c014c6431d55 0x185c30280108077 0x1368478d388093 0x25447ff85711895)) (q (w 0x185c008409d94da 0x208c1008ebb0352 0x945898ece813f 0x2e1455f40ad91ce) (w 0x26e4560865b02d2 0x2ad4003826f046e 0x28dc1f3822b14a6 0x208c4ba899b020a)))) (q (q (q (w 0x3dfc18b81bc81a7 0x6fc08381c281af 0x18c40a2885f0fba 0x1c0698a7f09f2) (w 0x41451b83e70456 0x3b62069c9751336 0x4194710866f09fe 0x20445aa888711de)) (q (w 0xf9c1158809101e 0x355c073881c81b7 0x5d401f806f01cf 0x8ac7ea80db1f62) (w 0x5a207fc10507ce 0x23bc55f866f0c52 0x1c40488111da6 0x16dc07341079046))) (q (q (w 0x1682073ca53000e 0x45633784ff117e 0x22240dd84451c41 0x4fc3e9811511de) (w 0x5d401f806f01ce 0x3fc56081071f62 0x294c55a80070b6e 0x28dc08283e70456)) (q (w 0x2b043148dfe807f 0x16dc07f866f069a 0x8ac5298ab5000e 0x2ffc55f83e71dca) (w 0x266c069803f14fe 0x2a644ba803b146e 0x18640de403f94da 0x26e461580a881a7))))))) (q (q (q (q (q (q (w 0xfa43eb90411012 0x19bc26186748153 0x204456a888711de 0x2f2073c809101e) (w 0x21c0088de7033a 0x30ac118806d02fe 0x18bc160406d86d6 0x159403689b90856)) (q (w 0x19d483189510c52 0x2ad40038e790cde 0x34c55f822b14a6 0xfa405480f715ae) (w 0x1dbc56080d3157e 0x2a6451b822b000e 0x2d642c584ee80db 0x1e1430389c90e26))) (q (q (w 0x2afc3b78ac11efe 0x29fc0868bff013a 0x28dc115800700da 0x1b64118a6d1532) (w 0xb0445881e51705 0x19bc83188bf076e 0x2872043c22b01ce 0x25d401d803f00da)) (q (w 0x4f45868ac0807f 0xf9c2c9900920ba 0x8ac13789b9020a 0x1b45fe8a7e80db) (w 0x28740828a37000e 0x2a604f8eaa80db 0x3fa207fc06d1336 0x155429187eb03d6)))) (q (q (q (w 0x16a433786751aee 0x221c47783011c5a 0x203c4088b551626 0x456086822b1012) (w 0x22240dd87eb1fd1 0x19d4466856f01a2 0x355c056897d0cde 0x40840ba806300d6)) (q (w 0x7845e4808f022a 0x294c55a80070b6e 0x2afc08684db0456 0x26e2031c76f17fe) (w 0xb8456080631b02 0x29fc0868bff157e 0x28dc115800701fe 0x25d401f806d1336))) (q (q (w 0x103a01dc03b1532 0x26e451b823d0776 0x2b0455f8dd301b6 0x20440838ed311de) (w 0x27403b81751012 0x294c55a800714da 0x41454c821f0076 0x178a01fc82312ea)) (q (w 0x18e6d18da70d22 0x1ae01b8fbf1549 0x23e4ba81451439 0x25442c78833059d) (w 0x1ac0b5806100e2 0xec03189b9011e 0x25d40828a99043e 0x35c560899b007e))))) (q (q (q (q (w 0xfcc5c5838280c7 0x2a941398063157e 0x1c4cd803f006e 0x3dd201fc03b12ea) (w 0x34c4dc8ac10426 0xae2031c8231dbe 0x1e5c83188050a36 0x20e447781d10e12)) (q (w 0x20344088b5515aa 0x5d431686371012 0x3302035c07701fa 0x3aaa047c8230776) (w 0x34641180ada11e 0x2b641180ad007d 0x10fc20683bb08f5 0xdb412486291582))) (q (q (w 0x84c04e80fd00d6 0x18c55f80ad1372 0x294c55a800714da 0xfc01d8a9912ea) (w 0xfc51b80a91046 0x159c0808ac080c7 0x23bc55f867501a6 0x203c40880e7110e)) (q (w 0x29b403b80fd02ea 0x8ac5298ab5000e 0x2afc30c801c80d7 0x760038a1d0906) (w 0x25d403180a900d5 0x18e01f803b1532 0x2874411804d146d 0x35540ef84b2809b)))) (q (q (q (w 0x104459c8d431be2 0x1fd2035ce870c32 0x6e443d8297086e 0x204456a830911de) (w 0x4240a28c6f1012 0x2874109807701f6 0x1344dc806b157e 0x294c55a800714da)) (q (w 0x374a035ca3701ee 0x1aa04ec21307ea 0x3aaa035ca990152 0x222408040a981a6) (w 0x2f0c5f1892d0ace 0x42056c3e90f36 0x52405e8aa50ec2 0x6746078a1d0632))) (q (q (w 0x2b45608c2b0cb6 0x320c09e89510462 0x2afc07383e918de 0x294c55a80070152) (w 0x2a64118a6d0456 0x274477814304cd 0x3b3204ec22b1ba6 0x22243e780ad9c46)) (q (w 0x21c63788ef0286 0x34c55f80e707d2 0x2a44dc809d1582 0x2ad40038a6d00ee) (w 0x26e2043c22b14a6 0x2b0455f801d1fe6 0x8ac043809f169e 0x3dc08480fb00d6)))))) (q (q (q (q (q (w 0x25d42c9803f00c6 0xd0200ec03b1532 0x18e086803f98ca 0x264552406b843e) (w 0x67c1ec8269011e 0x28dc003806b021a 0x25d454c8c89157e 0x1ae00e8a7f0076)) (q (w 0x2024043c4791439 0xbe45908aa51f1a 0x1ac4dc863b1582 0x322455f810d146e) (w 0x29fc01d89751532 0x1b2035c823003a 0x25d454c806b08ae 0x1b6836801080d7))) (q (q (w 0x136035804d1335 0x1344dc8cb3010d 0x7453f8a99000e 0x8ac031404d92ea) (w 0xb841278ac080c7 0x43400388c4810f 0x210c6a48a1c811f 0x202421887d12042)) (q (w 0x2b045298ab51102 0x21c1ed83e505c2 0x2ffc55f800700c6 0x134047810d0456) (w 0x7453f806b1336 0x7601d8a9912ea 0x1d4c5e88711087d 0xee41186e513f6)))) (q (q (q (w 0x16f2026c6571b09 0x1f943ab85530622 0x1c341ad8b3919da 0x286a031c8230822) (w 0x382a035c3f3020a 0x6b2043c9511ffe 0x25d40868a1d028a 0x2664118acc811f)) (q (w 0x309a04ec82305f9 0x208c4fb409f9046 0x2f64118bc08153 0x35ba069c8231219) (w 0x208c21f40db9046 0x3ee41183e281cf 0x98207ec8231541 0x208c4e340ff9046))) (q (q (w 0x41e4118a7c8203 0x21d2084c82303f9 0x208c47a41159046 0x4c6411871e8237) (w 0x421209fc82305f1 0x208c07941499046 0x596411844e81e7 0x428a0b4c823061d)) (q (w 0x208c7f7417b9046 0x67e411823282ff 0x2ab20d0c82308a1 0x208c1c341a99046) (w 0x6e641181d6835b 0xb22015c8230055 0x208c13a41bb9046 0x2064118080837b))))) (q (q (q (q (w 0x357a017c823005d 0x208c42b41cd9046 0x756411872683a3 0xd520ebc823211d) (w 0x208c22341d99046 0x77e411890083b7 0xd820f0c8230bb5 0x208c15141e59046)) (q (w 0x7b6411832e83d7 0x1e620f8c8230d75 0x208c27641fd9046 0x806411825483ff) (w 0x16620fbc82303ed 0x208c181420d9046 0x69641181a4841f 0x9da022c8230089))) (q (q (w 0x208c05b42279046 0x1c579899a816f 0x7451b800d157e 0x1842e4423392ea) (w 0x21c0a280ab02e2 0x75c0de8cb31372 0x2e141ec876f1582 0x93441d8a7f021a)) (q (w 0x3455f80070466 0x25d451b86fd003a 0x333c55f4087943a 0x1c0c0bc8a7f001a) (w 0x2f9c29f824d1336 0x21c2c686fd075a 0x266a043c01d146e 0x26e4103824d007a)))) (q (q (q (w 0x2afc4ba82411076 0xf600e8a37001a 0x16441b6902b155d 0x333c4a8876b0e06) (w 0x67c560899b18ae 0x23c55289b9124a 0xeec01e8a7f204a 0x3455f8007143a)) (q (w 0x21c03b801d146e 0xea01eca6d12ea 0x9347aa408786ca 0x7451b803d0466) (w 0x23e2db81da807b 0x32a0b8cbfb14fd 0x254200bc60b002e 0x15ec21e875306d6))) (q (q (w 0x6c75f8f6d1012 0x74386801714fe 0x157c5368975007a 0x7421a80dc802f) (w 0x5c55f817101bb 0x266c1f38975000e 0x2d745d94017807a 0x29fa0cfc97514da)) (q (w 0x5c552819f01ba 0x5e01e80071336 0x6e309800f0035 0x1c2c9860d1759) (w 0x5c401e83e9003a 0x1c00d80dd957e 0x5c4ba803d003a 0x123c69e81368037))))))))) (q (q (q (q (q (q (q (q (w 0x1c0078a7f021a 0x37401e801d12ea 0x1c00b801b154a 0x5e5368975007a) (w 0x32a00dc03f14fd 0x7401e860b0166 0x26fc09e806a807f 0xfc55f84351582)) (q (w 0x266c10e81050036 0x1dc01e801d000e 0x6e4ba8a6d002e 0x3bc552808f1581) (w 0x184c0078a7f204a 0x29b401e801d12ea 0x6c06e801b002e 0x3e4ba803d000e))) (q (q (w 0x3aaa00bcc03157d 0x43400b801d00b6 0xf4007817914fe 0x3e0038975003a) (w 0x15aa00dc0f303f5 0x190c69c401d8256 0x35c69c403d946e 0x2d7c552403f94fe)) (q (w 0xfc2cf811103fa 0xfe51b8a6d1336 0x3084169801d0035 0x65c552401b8b26) (w 0x2a644cd800f0036 0x322453f401d957e 0xf401f8abf003a 0x764cd8a1d059e)))) (q (q (q (w 0x94c41d90a914fd 0x3c00e813b157e 0x159c0ca401d946e 0x10bc0df867107d6) (w 0x1f043ee88eb1102 0x8941f38c811da6 0xfe2b3903e807b 0xc421081831929)) (q (w 0x35c3958e6f14fe 0x2a6411282cf1a72 0x1f02035c01d1336 0x345c4dc808f8856) (w 0x2afc3b78ac1001e 0x1ac501899b1532 0x16e450e806b803a 0x2b144dc40b3859e))) (q (q (w 0x2b0452b8a7f1a2e 0x2d5446588810a86 0x1b54552891f10be 0x29b4007800700d6) (w 0xb3c54c899b07ce 0x1ae50e801d0166 0x1ac16782d11d55 0xd3c5ce8aa48167)) (q (w 0x254435f86d500ea 0x10d45608c6903fe 0xf9c03580b3059e 0x266c0078a6d003a) (w 0x1d6c41b8264803b 0x1ae49d8ef71232 0x2ce36e84cb1d56 0x76007801d059e))))) (q (q (q (q (w 0x6340c4811710b5 0x98c42d89308197 0x7412280cb02aa 0x1f9407540cb801e) (w 0x166c0d040dd9efe 0x4c44e440eb939e 0x3be7bf8bc9115a 0x3ce0ab846914a9)) (q (w 0x86449188810159 0x3dc60140ad87d2 0x3bc42d8abf030e 0x56432d8c0f20ae) (w 0x740078007045e 0x59c4ae80ca81df 0xafa065ca37001e 0x5a082c579098a))) (q (q (w 0x37046fb8d2f02ba 0x91c003818701ee 0x57200bc00f003a 0x98c00b410d8c26) (w 0x8544a880910cda 0x32c50e80070906 0x3c123810d157e 0x28da00bcac1003a)) (q (w 0x3252014c2cf0052 0x39bc0188b5902d2 0x10ac5cd40318e56 0x2afc4dc83e90432) (w 0x1c755803101de 0x2a6401485b9003a 0x72014c2cf143a 0x359c6f1403181a2)))) (q (q (q (w 0x32e8368593056a 0xb3c55285cd1d55 0x346007801d1b92 0x3be53681130051) (w 0x3c6e48a7f01a2 0x3460188a37003a 0x32e0ac81670195 0x3cc32d80691861)) (q (w 0xb3c3b782af1582 0x3c0ac801d045e 0x2a9407b8951143a 0x29fc0778c031906) (w 0x34455f83e90196 0x3c0038031146e 0xa454c8a6d003a 0x7406e8eaa8063))) (q (q (w 0x3044ee89c88197 0x34e42c9872b1ae2 0x3c00e82cf143a 0x40439583748183) (w 0x1842b2909c81a3 0x6f463a80410156 0xf6465088bf113e 0x239c02589c112a2)) (q (w 0x12641be88351146 0x123c7128b5f0552 0x1afc36a8aa504e6 0x1dbc560810101a2) (w 0x2ad452980070b6e 0x7412282cf0d5a 0x3c50e80cb157e 0x26e451b80c114fe)))))) (q (q (q (q (q (w 0x29b454c80290062 0x262444082c48083 0x6c55f8aa507d2 0xb3c00e800f1b92) (w 0x10401889b91532 0x239c32a401b8052 0x173455f80ad1fc2 0x2ad452984351582)) (q (w 0x2a9453f821914da 0x1c00d8a7f01de 0x26e40148a99059e 0x34ba00dc0410062) (w 0x3c0918b6f09a2 0x5a014c2cf003a 0xa44dc82cf05a2 0xce42e740178036))) (q (q (w 0x19146d590b7205e 0x26c697872d09a2 0x6c0878a37002e 0x5e167801d001e) (w 0x6e36e84cb00d5 0x3c16780b3002d 0x5e2448c22801f 0x4200ec861120d)) (q (w 0x21843e140298c12 0x1dcc430808c8063 0xb5c15682de8083 0x23610b800e80d7) (w 0xf1454f902514f1 0x10445c409b90c2 0x322a055c00f0083 0x934021867902a2)))) (q (q (q (w 0x10e2c982411076 0x2b654a902514e9 0x47a059d0251429 0x28c4d940c19efe) (w 0x28e5558a9f142e 0x20fc43685d11af5 0x32e4308f930b26 0x28544d182131f81)) (q (w 0x218401880a30ee6 0x30406580f71ef2 0x21846cd8f93003a 0x3c63c80ab011a) (w 0xc609f8f1e803b 0x1d543c581e90ea5 0x402c58783650e22 0x26ca051c6e3035a))) (q (q (w 0x285c53c8ab118aa 0x84c14d817481a3 0x1dcc50789a31e46 0xc405180d10e86) (w 0xc663c807710c2 0x26c3b980b3141d 0x747bc8c790062 0x3c055808d10c2)) (q (w 0x218402180a4803b 0x11ac3bf40319b36 0x218432385cb0f76 0x25b401880ac8087) (w 0x31e400e8d9b0086 0x76055808d001e 0x23400e83b50efd 0x359c436401d801e))))) (q (q (q (q (w 0x7422b8f1c8063 0x7600787f1001e 0x1dfc0be81810061 0x164c2518d9b1076) (w 0x1302018c861014a 0x86482440438ede 0x2ac44d98a9f0856 0xf44c1408d942e)) (q (w 0x18a429080f7024e 0x1343dd801110da 0x262444084630842 0x268c50a83e90432) (w 0x1dcc50c8a1f141a 0x3040648009011a 0x33c2c98d170ef6 0x21840208f931b36))) (q (q (w 0x3dfc0bb8256807b 0x90c0758159011a 0x2d7c4a680f71c1e 0x299c53c8a9f0552) (w 0xf400488611f26 0x2602080e91b36 0x3dfc246404d8ee6 0x1484053801115c2)) (q (w 0x5640ad850b07f6 0x2704075803f1ae6 0x12c12188a31196 0x32dc49e8e2511ee) (w 0x1b2c463827301ee 0x28545af82a91832 0x3e4c09c80cf141a 0x3a46cd866310c2)))) (q (q (q (w 0x283c50c80090082 0x2652004c03d009a 0x16c0e78e3f11e6 0x299c54b8a79153e) (w 0x3a44308d9b0062 0x2d7c0888990807b 0x298c0d38a750c36 0x3dfc12b805b0022)) (q (w 0x218407480311f26 0xd3c2108af4807f 0x252c3dd89930442 0x2a546348647039e) (w 0x3a4018849714ee 0xfc4308d691b36 0x23cc0e789828097 0x1dcc5078a13141a))) (q (q (w 0xf401f8e3f0096 0x10407480090062 0x3c00e87f110c2 0x2b1c4bf4007800e) (w 0x1c75a40099b7e 0x18d408489b8801f 0x2147d1401d8c52 0xf61af80988063)) (q (w 0x3655f800d146d 0x28440078007115d 0x3c4308f67000e 0x3e2c58010800f) (w 0xfe43087f114cd 0xfea025c7730789 0x21847b1404d88ea 0x13c480384d8810b))))))) (q (q (q (q (q (q (w 0x26e0198006811b 0x2842003c767000d 0x454840a3816a 0x26c68540a79586) (w 0x45154007800e 0x454e409b9476 0x161c39d40ab950a 0x25ac0009026815b)) (q (w 0x2d630a814e8167 0x3065548001150d 0x326530800114e1 0x3464cf8001131d) (w 0x1d4206ec0031505 0x17f401440e98dfa 0xeb401b8b030a32 0xce0198d0a8053))) (q (q (w 0x33ea01bc0031d51 0x2ec2bd864b03da 0x5644f9806c8177 0x3ae268840a80db) (w 0x4203cc07907f5 0x164448a8db70c82 0x36a453640ef84a2 0x1c6d440f3800e)) (q (w 0x42600388728203 0x1e842ea8fe5013a 0x1c3458b291a4a 0x43e1138d38821b) (w 0x446003840310e1 0x44e00383a10629 0x10d2086c10d0ff1 0x43454741178ed2)))) (q (q (q (w 0x1efa086c7750ed2 0x1cac034878b0ca2 0x2abc08b8ac105a6 0x1da4547810d0ee6) (w 0x1c10040698eea 0x1a43b180a2821b 0x366c0348a1d0ece 0x1c5bd8a2c80d3)) (q (w 0x47e2ec8974822f 0x2d82091c007074e 0x8ec4b48f2d0aca 0xb5c1fd8e1b0232) (w 0x3dc01c835703d6 0x33f424480bd0806 0x1c3461787a919f2 0x1c2af828300d2))) (q (q (w 0x33240d5825c8073 0x1bec008807d03ca 0x3cdc4a182df0362 0xa0c08284a7012e) (w 0x1f600381d10abe 0x39cc3ad88a10b89 0xdc41c8839507b2 0x250c1b581e5109a)) (q (w 0x36c403f815b05be 0x1f42af82830b46 0x198c22b81d10c42 0x1bea03fc00700d2) (w 0x168c03f83fb0116 0x744380862100fa 0x115c2af828300d2 0x16cc08f80070cc6))))) (q (q (q (q (w 0x1c68581230072 0x287405f87f88073 0xe40348b330006 0x1a401b4039800e) (w 0x1fe73287f880fb 0x25e201cc03913cd 0x1d8c003809b002a 0x22e01c80690006)) (q (w 0x22c4ba8015146d 0xe679f80070072 0x102459d8ce907f5 0x105c061408b800e) (w 0x17742f48abf0e1a 0x157c141806914fe 0x30342644097800e 0x26e0038b1315aa))) (q (q (w 0x2f61cc8cf917f1 0x2b04536820f0ff1 0xba05fc0070ede 0x2012017c0070462) (w 0x7cc71188631b8e 0x6146bc8465100e 0x152c0a2842b108a 0x8ac831866f063a)) (q (w 0x8c400c82928187 0x254406189b9005e 0x159431480bf1cf2 0x1a453f831d0cde) (w 0x1dbc5608097156a 0x26a05fc0070456 0x1a3c013809b87b2 0x1a453f855f0506)))) (q (q (q (w 0x26c1384027800e 0x302c0138ec5120a 0x239c444881115aa 0x1a3c11580bf11de) (w 0x29fc04b855f0506 0x39ca013c00700d2 0x33e416f808b0106 0x102437e83a10732)) (q (w 0x1c2af828300d2 0x2afc0878a8e8117 0x28dc01380979c26 0x25a013c0070116) (w 0x1c0348a7f0bd2 0x26e00380bc8117 0x207c06281c50725 0x46c0b283fb1bce))) (q (q (w 0x29fc04d82890516 0x26e43148ac100d2 0x31fa04dc0071676 0x3acc04d83d918ce) (w 0x2b040a380710332 0xef4045822b0cde 0x1f450e816708ae 0x2b540e4409b8072)) (q (w 0x23a46bc88651bea 0x142205ec31d0456 0x26e408382310032 0x152c04d8951017a) (w 0xc7433785650c52 0x1dbc56081470456 0x1a453f8ab50116 0x28740678039004e)))))) (q (q (q (q (q (w 0x1c03e86e509b6 0x302c78590008137 0x2b543fb827b1c52 0x239c01288891022) (w 0x37a012c22b11de 0x13e118804f033a 0x2fac56581f9103d 0xb41fd81b911f6)) (q (w 0xbc1188019009e 0x39e44dc8951020e 0x15943148a6d04b6 0x9418e866f0136) (w 0x1a453f876f1582 0xef4045822b156a 0x33c013816708ae 0x1c01c807d143a))) (q (q (w 0x1c03e8a1d012e 0x17a459c8abe8033 0x960348a7f0bba 0x1594547808701cd) (w 0x19bc6e88629003a 0x26e200ec06914fe 0x8a410989511116 0x25441448210805b)) (q (w 0x18a4536857101ce 0xb43378dd1003a 0x1a453f876f1582 0x2afc51b8409004a) (w 0x1f421a401d800e 0x38342fc8950804b 0x39944dc8aaf1826 0x13e003840903ae)))) (q (q (q (w 0x26e4536814518dd 0xb475a81d7009e 0x21a440880251582 0x2874013801d11de) (w 0x28dc2048039019e 0x76003807d0032 0xaea013c0631d65 0x2f444068f371072)) (q (w 0x254407380711826 0x51c1a1836d06ca 0x28dc013801c805b 0x128200cc07d0032) (w 0x1fc547401d8eb6 0x89c54740279c26 0x13e0038e13157e 0xc140a0834100e5))) (q (q (w 0x324c0b781750852 0x208444088091c42 0x29b402783ef19c2 0x29fc3b78ac1004e) (w 0x12da013c21f00d2 0x1bf41d0806b03be 0x1c3728283041e 0x34842b2803a80c7)) (q (w 0x782016c145005a 0xb44dc81ad06ca 0x17ac0318eb30dca 0x348c0138a37043e) (w 0x287400c899b02ce 0x9456080cf0072 0xb6034807d14fe 0x1dc464e8bd1151d))))) (q (q (q (q (w 0x168c557806b0f22 0x14c416f82d700a2 0xa0c2af86fd0742 0xd0201dc00700d2) (w 0xb401d80519252 0x87c0128ac1009e 0x29fc6918027146e 0x644cd816700d2)) (q (w 0x1f40678039143a 0x5940e688de8033 0x960038c4715b2 0x378200ccd9b0031) (w 0x27f464f4027830a 0x29fa016c00700d2 0xb6034802d1b8a 0x2b2a01cc0070729))) (q (q (w 0x1c1c9403b800e 0x1c6003840680c7 0xe62039c007072d 0x1c099407f800e) (w 0x22e0038118810f 0x4a204bc0070241 0x1c09a409b800e 0x2fe0038372817b)) (q (w 0xa2a062c0070511 0x1c57b40df800e 0x4660038afc821f 0x2e6208fc00713f9) (w 0x1c04f4121800e 0x2a600380a8813f 0x33fa091c00719e9 0x1c6524127800e)))) (q (q (q (w 0x4ae0038c3c8253 0x3562098c00719f1 0x1c06d4133800e 0x4d6003885481b7) (w 0xb9a07dc00701f5 0x1c0024137800e 0x3f600380fc800b 0x223a07fc00701fd)) (q (w 0x1c6f44139800e 0x4f600385068277 0x41a09fc0071c69 0x1c6d74107800e) (w 0x53e0038e9c8283 0x3c820a8c00715c9 0x1c40f4155800e 0x456003811482af))) (q (q (w 0x2cb208dc0070235 0x1c5bd415d800e 0x5be0038b3c82d3 0x13a20b8c00704f1) (w 0x1c3ed4177800e 0x60600385b282fb 0x2ca20c1c0071661 0x1c3504189800e)) (q (w 0x476003811c832b 0x4b2092c0070249 0x1c288412d800e 0x6760038408832f) (w 0xaa097c007025d 0x1c84c402b800e 0x68600381ba833f 0xa0a0d3c0070751)))))))) (q (q (q (q (q (q (w 0x1c00a41ab800e 0x6c600383a6802b 0x1baa0dcc0070741 0x1c14041bb800e) (w 0x4e0038012837b 0x7520e2c00704f9 0x1c37841c9800e 0x6de00381b6839b)) (q (w 0x14a20e7c00703bd 0x1c0f541d1800e 0x76e00386f483ab 0xa1a0efc00703ed) (w 0x1c02241e1800e 0x14e0038052808b 0x6920f4c0070419 0x1c10141a5800e))) (q (q (w 0x1e00388e083d7 0x4940c380d500f1 0x35610a844280f3 0x2a5c43080371531) (w 0x663b9801900d2 0x6240bb872f0139 0x4446cd90c100d2 0x12b20bbc1810e1a)) (q (w 0x1924836814901be 0x52669286d502b2 0x17d41f7820b18e1 0xfec1319016830f) (w 0x37c66e84ac83db 0x37e69282470daa 0x2fc09d859b07a5 0x91c09280df03da)))) (q (q (q (w 0x26e456081871336 0x1a2c36a81490176 0x1e4c6cd8aaf146e 0xb40bb83af002a) (w 0xb603e80190ee6 0x1b544ba80bb1d51 0x1dcc016897110c2 0xb6c0cc402d8032)) (q (w 0xb9205dc167135e 0x2bb404e870f0212 0x1a2c0c48d250f42 0x1dcc01b81ab155e) (w 0x27201bcd9b00d2 0xe6c7788129066a 0x4bc1fd40df8222 0x34480c80c88213))) (q (q (w 0x3740a080df1e5e 0x59c0348003014e 0x29c0278ac0814f 0x366c1de85b70ede) (w 0x72027c16708ae 0x6b401280c50e22 0x194765401d8dca 0x117c01081930322)) (q (w 0x21fc0e181bf02d6 0x219c431881b101e 0x5142158e0d10ca 0x17741f7801d1372) (w 0x2abc4cd8d23043a 0x59c84085171606 0x366c55a806914fe 0x4c4354401d8c8e))))) (q (q (q (q (w 0x314388803b0962 0x1a40d680fb11ae 0xe2c0cc40258c8e 0x142032c1671372) (w 0x944cd8d23043a 0x74536807700ca 0x1f453f8ac1028e 0xdc1de804f0ede)) (q (w 0x59c06780691b36 0xebc01684570032 0x1ac19d82d6803b 0x960dc86fd01d2) (w 0x16443fe802b047d 0x39c0c487f88057 0x28dc3b78ac10c8e 0x7400c8d9b00fa))) (q (q (w 0x366c0c54019875e 0x18a00ec7af0032 0x366c50e402d833a 0x6400e8a210006) (w 0x3cc4b3401980d2 0xde71f8abe803b 0x2a62027c0dd14fd 0xc54940518156)) (q (w 0xf423d4069951e 0xf60ce824d03b2 0x25e203ecc8d00a1 0x3a053c9750006) (w 0x63a007c0d90afe 0x20fc0be81cd03a6 0x1240968593020a 0x42062c019027e)))) (q (q (q (w 0x1b441f40d199e2 0x49c0f581591c8e 0x1b600c8593025a 0x25e04b80bd07f5) (w 0x36605e81bd0071 0x1fc1e881c50139 0x7341fd808b0276 0xd7c0e282d48117)) (q (w 0x1bf40db40df8372 0x6f403f40e9821e 0xb205ec3fb017a 0x5bc05e402d810e) (w 0x3ee1528222817b 0x2712082c11d0211 0x306c224410987de 0x10c4ed410f82f6))) (q (q (w 0x1cc178828e8087 0x4467d781a10b9e 0x1d6c2ca849f01a1 0x442068c1190b6a) (w 0x33c42bc875d0d3a 0x34405a86e9098e 0x4ac14740b58032 0x446080896681a3)) (q (w 0x1a7a08cc75f107d 0x226a08ec18d19c6 0x4a600c8593026a 0x1a12095c29f1609) (w 0x20242b28b1317ea 0x123c03b81730fde 0x142c2b48852825f 0x220c0a18e4b114a)))))) (q (q (w 0x25446c585ab0112 0x17742f285f3197e 0x21f46c5408994a6 0x17d47614131891e) (w 0x266c0b38a7f1a46 0x17d4247816c8277 0x266c0b38a7f1a46 0x640688038827f)) (w 0x73 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,17114521721),(1,17114497145),(2,1026874047126118425),(3,140204712927389),(4,3579091728798478155793),(6,1117016410968490048),(7,8043573129395905331336),(8,14631420108),(9,631424380373024951038085365846),(10,1581209),(11,487779811128832534119532724232),(12,229),(13,77078171625942894737825912),(14,109959216431128),(17,1261025489527685125),(18,8560325192477689806888),(19,17614238548353561537992164841858785305),(20,77078319172877735746412584),(21,8302034738402198544529),(22,959372835851485341),(23,9408776313736076075144),(24,9150274191577006022776),(25,991318),(27,138546787582048),(28,828760197904236585),(29,101166680875141),(30,9408852893623251083304),(31,16710942792),(32,2081017),(33,127),(34,140204712845502),(35,42374172972746327403024976074647937065),(36,121510330744989),(37,136893493075992),(38,8412674674293281439876),(39,136353669955668),(40,1117015861346697302),(41,631418941572175005576693555384),(43,569512871704780454913102643334),(45,140204712927447),(47,76170591758968490734878868),(49,103366442500244),(50,614066016482934736107558084616),(52,1117010369560166486),(53,70126183868681498664402984),(54,968391030222348441),(56,12953559213),(57,103366039732372),(60,5903665252851260735633),(61,79723788034088),(62,136354475262048),(63,103366442385556),(64,77078245241767559322599596),(65,110510113611816),(66,136899398918168),(67,14295474325),(68,12455149255128418419778715566162646542185572545625790263582745),(69,532371950037404646463723585576),(70,70126184003807081819349188),(71,4612122903329061986333),(72,84122371432488),(73,119860794851473),(74,240180014953576495066407682068),(75,14295408774),(76,140200686117036),(77,10268876933),(78,12483674284),(79,12685000861),(80,24483625863555102978187268),(81,69277353426998),(82,15436873824),(83,1117009266022006808),(84,12953559214),(85,1008875593884500054),(86,15101280465),(89,83571004588056),(90,626467786099295206876720037929),(91,9408879932815282020528),(92,1148541614467678398),(93,554644893711792767374341644296),(94,959370087072055336),(95,1466515),(96,1026889992394014806),(97,3925101313739088707830367226995083467469086745),(98,7933059319581344210984),(100,900789202827526216),(101,5172631011987444854845689304383636),(103,67),(105,1148557008301629588),(106,257513593465923039463133667345),(107,9408979024651468054648),(108,959367887646138408),(109,140204712845471),(110,116556689252436),(111,869289846979493928),(115,140202632290476),(116,139101174480936),(117,8523377664984241242311),(118,117658347577367),(119,1148541614333042833),(120,138555177050236),(121,109961431416904),(122,7748474770410060284051),(125,1040449724912885800),(126,140200686059680),(127,140204712665279),(128,2039961),(130,10537312390),(131,1148515222430130321),(132,37782658519637950900740125),(133,37782658519626953905217568),(134,1148541612991119505),(135,623997043697243931566235254940),(136,136902620020760),(137,959372834509135912),(138,140204712902815),(139,136904230830144),(140,8412674674295361929348),(141,1148513574035120285),(142,6789122479188201324584),(143,1121512867863625752),(144,136901613240344),(145,117112082825369),(146,10537345173),(147,118211795779737),(148,8191322759758336999576),(149,227806659411226739690329808904),(150,14295441557),(151,306291019551170707173462074810485612683286),(152,2048751176628414407002948767047697),(153,118208171581587),(154,125358621393043),(155,25389877308237277976117252),(156,120960709206173),(157,41210368126443441830722980003178553352),(158,118211795820677),(159,337595335691824675477282652186038709174280),(165,10330568516987066195975),(167,968375085693083795),(168,16980287645),(169,14020088499305101885472),(170,9408979010356273111198),(171,1148539963522310316),(174,7859258815443045720157),(175,8052809881137044397161287738605572),(176,14228062292),(178,140200551743647),(180,2040001),(184,107605171312670934074458116),(188,123709488275657),(191,1148544913002193028),(192,16912449560),(193,1013427027905683609),(194,794789545334485120562950823961),(202,123709756711065),(203,120960574750853),(204,19647073881740212246355976),(205,1148541613527785625),(206,12953559197),(207,140202900865211),(209,1148554809278431447),(210,9408825853331977175185),(211,16711622696),(212,1148544913673625793),(214,140202162356383),(215,16644882487),(216,12416393256),(217,9408879927316784029736),(219,869299194305052712),(220,12953526312),(221,124807187726484),(222,11074052136),(224,9408879931164336685096),(226,11611185192),(227,140202833838295),(228,17114833101),(230,846777895284154408),(231,77077581195012451778101424),(232,1044936280230658088),(234,70124560555203011552534568),(235,1148536115432775837),(237,7859213779448315928616),(238,1148544913472413897),(239,9408699752542410825861),(240,138000320405637),(241,12987070831177568362525),(242,12483698728),(243,86440004095051986280595478),(244,140204713033943),(247,9408879931163329945640),(248,614090199279714842849350058170),(267,2039848),(270,9150287705672744706081),(305,9150553418602596302968),(339,127004801294376),(341,136353804386328),(355,101716034101288),(358,16643981415),(359,16644882552),(360,1148544913673740328),(364,8560081975006121230376),(365,1008893188150665249),(366,8560118009300832550952),(373,980563370873363775201135149088),(403,99135754568056224505602065),(409,7084346956006177234985),(414,1008892088639037473),(415,9408852907918982635677),(424,32038674262801896899411984),(433,206716306792489),(437,11879456808),(443,136353804124263),(452,1008893187613794337),(462,16644751414),(470,15638011944),(471,1753143),(478,1116998273120534569),(483,981901830580838533),(507,1445708812404367385),(509,9798992004),(526,1148548761762881695),(540,14362288214),(545,257513593465923039463133675537),(568,9298199461219823001693),(575,116556286443604),(586,77078171553884201188122744),(587,15436611648),(603,1148524020469530799),(615,1148544912062472232),(617,140204511338671),(634,959382179619610757),(639,12986944719391476154397),(642,4612122911576070422557),(652,9408974512256620175567),(661,871608923411475771952847912968),(672,17047298174),(676,1040432680737505320),(678,11806208971389683359769),(679,869298094524833937),(698,37782658542155949306093600),(699,139646433427511),(715,10201530392),(732,15638257704),(739,999917329072046230),(741,1121520017173307552),(744,86871620378757),(765,1017935026518900883),(785,116556286296119),(789,2150175607069896720337864199553028),(801,1148544913002471464),(807,1148541613997547665),(810,8215247431306696700396243467370527),(820,108312969494662),(838,15436906723),(860,1884281),(875,123158792175712),(876,15033368672),(877,8560118002702353473576),(891,6789122479188067000360),(894,12953460776),(912,1135037413527748780),(923,140203236450511),(931,14362280022),(950,208924121587804),(976,127008761045032),(989,9408875427566387265726),(992,563003284097843229),(996,3449113),(1002,229254349103172),(1016,2040009),(1020,136354877866039),(1023,1148544913673560104),(1026,262470492037476332793191841836),(1031,3514649),(1032,3547417),(1033,12987070831176628543513),(1040,37782068079683264107937804),(1042,3514655),(1053,123709488275616),(1055,8412674679794329354372),(1068,17047404670),(1072,2040039),(1073,3383607),(1076,3547447),(1085,479138343962291096286975437379767795712031),(1086,176477790969924),(1092,3547457),(1097,140202431144086),(1102,140204712829133),(1108,3514697),(1131,1013431975707664541),(1133,1441187618040832017),(1134,2555846082063747991168796903096350),(1137,1067478469435760772),(1141,3514721),(1156,11806479192864682352657),(1164,140202431144134),(1168,1026930674324283433),(1171,1148540514352070815),(1227,1148545463832068262),(1247,1148541614467752086),(1320,4464580457792821952520),(1371,1022438075987951764),(1384,1148536116574019782),(1386,3416445),(1390,140203706269907),(1407,9150310206077084893214),(1410,10330469445491778330632),(1417,3416405),(1418,30528956037008634526957641),(1429,16711753912),(1433,2081016),(1512,9408956492909435781240),(1514,1139534965237276850),(1527,12544240884268099248148),(1548,1026930671908069430),(1552,1040449725516685447),(1557,1148538315798208669),(1572,29319845655362828647956497),(1574,1013431976647172249),(1583,16711745608),(1587,176480005619772),(1588,1148541614467260561),(1589,10330613566177009647636),(1591,10330505466592283009046),(1596,2039880),(1602,123159664394295),(1609,11806479192864883712025),(1637,3481957),(1648,1878069770600488980),(1666,9408884439714182652111),(1672,1135037413527888044),(1675,1148536116774953113),(1677,140202833731774),(1681,9150287705672744869909),(1693,257520848017014461657402974216),(1695,37782068115730203068801032),(1720,1148544913002610895),(1732,8523395679382683246727),(1737,1148555359436914878),(1763,1396146124343336982),(1775,1071983719337238694),(1779,9150553421901131186296),(1792,136349643104280),(1796,7563957791726800871560),(1807,9150634525732254580777),(1808,11806353092076257116189),(1809,11806479192865621934111),(1810,1878056576125411401),(1815,1148544913740849353),(1852,12986944727637813633041),(1853,77078319204407881946759340),(1864,16644882519),(1868,1148538315932745878),(1876,2080889),(1878,1753209),(1881,16644751480),(1882,2031830),(1885,1148536116775346377),(1886,10330505479785952755729),(1888,8523364151436311257238),(1929,120410818715796),(1951,2031703),(1953,15435751478),(1958,9408956494009484279928),(1960,16643981399),(1967,9150233644879191466009),(1979,136904834859108),(1980,15436283928),(1983,140204712845519),(1986,15436791862),(1994,11806208971389616332832),(2003,2039895),(2006,983127),(2009,1044962121573064870),(2012,8486186851289075605528),(2047,9150485859658302169097),(2050,105565935476894),(2055,8486511133003174191143),(2057,68916630976878448095764628),(2105,10330505465492771381255),(2109,11806479192864413949969),(2120,15385147562958632165449),(2133,3925101313739088702876491449669232917922283552),(2145,1148541614467727495)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2755941 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x34651b801512e9 0x474131809b0ded 0x6c44ba409b829e 0x127c046411d834e) (w 0x1d1c06b8ac0811b 0x197449341418086 0x1ae208ac115113a 0x5545ea41438d5a)) (q (w 0x3dfc0e487b50022 0x11606d81e9008a 0x4e20a1c1430599 0x2fc2fd41398092) (w 0x25c1fd85af00be 0xf7c2118462817f 0x842a580a0828f 0x204c3378305019a))) (q (q (w 0x20244738c9302ea 0x874670882107ee 0x17d41f781671a46 0x86021804f1336) (w 0x3ad2050c6ad1d21 0x272066cea90002 0x7143d0859b01ea 0x1fc0dd826307f6)) (q (w 0x2a3c5608013039a 0x10c4ba8125023a 0x24473c89508027 0x27c3ea854911ce) (w 0x11fc238848f0026 0x29b408e8aa5018a 0x1cac0f489750366 0x2b0454782d100fa)))) (q (q (q (w 0x640218143155e 0x19a436d825c8027 0x76c41f8c210136 0x1b42c98127025a) (w 0x6cc16885b9023a 0x644ba8a8f1582 0xf24045406d8086 0xb7404e81c1054e)) (q (w 0x2441b5854903a2 0x39e433789510c52 0x11fc24787d511ce 0x266c11285f100da) (w 0x29b40f48abf0026 0xb440d9872b00fa 0x2abc55284570b72 0x4745478ac10286))) (q (q (w 0x33400c804312ea 0x1b675d81388027 0x236c0a389092155 0x203c408888711de) (w 0x2475e862f0c72 0x4da004c1450456 0x1bc03381e701ca 0x219c0328095104a)) (q (w 0xfb41a88dc70646 0x8ac23181470a9a 0x26e4004842b028a 0x33c0668ab5143a) (w 0x1354070866880cb 0xb6409b8049156e 0x1847d986b7132e 0x2c14011829520e6))))) (q (q (q (q (w 0x218c3e4839f18d6 0xdac032887f1106 0x514215800912a2 0x287455a80cf1372) (w 0x7a455f822b0b72 0x21c0da859f0e56 0xb44028806d14da 0x3345578ac1151e)) (q (w 0x8e02180130286 0x1d7438b8d050021 0x6f40588073063e 0xfec08d809f03ca) (w 0x4cc6c481ef083a 0x21c011865b1856 0x50c557872b0b72 0x33454785931582))) (q (q (w 0x25c02f40238086 0x7a426584951232 0x10c2c98ac10e56 0x2b540af82ea8093) (w 0x239c1a488891022 0x141408180f911de 0x8ac2b88c491cf2 0x10a41a8405f8be2)) (q (w 0xfbc710814708ce 0x19d42b388dc80c3 0x23ac0a981e309fe 0x184440888715aa) (w 0x107404e82ff00be 0x23c4dc865b03de 0x17c41f7804914da 0x2ad406780231336)))) (q (q (q (w 0x2afc009822b143a 0xb44028872b03d2 0x3345578ac1151e 0x1ca011c0430286) (w 0x27c0828063058e 0x3ec2678ddf0eba 0xd42024c72b1c5e 0x23bc2a688691b8e)) (q (w 0x61400483df07da 0x260a280270186 0x170c2df889301d5 0x364c18f81df0e2e) (w 0x46c0f281e10162 0x7bc20e81bd013e 0x244dc865b02fe 0x2ad4067804914da))) (q (q (w 0x4c23f8abf143a 0xb44028802308e2 0x50c557872b03d2 0x10c0668ac1151e) (w 0x119c18280608013 0xfbc1fb805f1042 0x244cd80211a46 0x8ac55f802308fe)) (q (w 0xb44395805103d2 0x2abc50e8ab5019e 0x3345478ac10286 0x3d44021801302ce) (w 0x262004c217019a 0x2f40db808303a2 0x6e437e83ad039e 0x240668a3714da)))))) (q (q (q (q (q (w 0x4e021804f1666 0x44c3ac81c50101 0x860dc802d033a 0x11340d68071036d) (w 0x2bc5e840238dfa 0x15474c85c7001e 0x27406f805d00b2 0x6e405e84b700f6)) (q (w 0x190c346819f0dfa 0x164c5998009146e 0x34442d6400f8032 0x3642c581f111c6) (w 0x134c073875917a2 0x3c05480710e66 0x67c010802304b2 0x164c06b86430d1a))) (q (q (w 0x2ccc07e80d102ce 0x640048a370372 0x8607f80e8801f 0x1c40e281d50179) (w 0x2abc2dc8e7b05e6 0x3c54780210ee2 0x33451b81b90dfa 0x136c3318b330012)) (q (w 0x10c02780130032 0x3d34325808c801f 0x5e401483ad0b1a 0x2ccc0048a370042) (w 0x4c02983768027 0x2a640dc87ff155e 0x2ccc00480cd146e 0x3e021800f009e)))) (q (q (q (w 0x1ac009c1c50131 0xeb40e784b7036e 0x28dc0dc86fd0c86 0x2ccc007859f0006) (w 0x228c19340278012 0x6742a787d512a2 0x64552848f1532 0x5c432a88288053)) (q (w 0x23245898ccb11ce 0x348c09f8bef00de 0x17a436181450052 0x2afc1038aaf1372) (w 0x8407e86430046 0x6e40b38a53156a 0x240688a99146e 0x167c0018aa5091e))) (q (q (w 0x29b400c800f1666 0x167c0018a1d004e 0x8675a800f1666 0x73c012801308e5) (w 0x1bf40dc83ad0b1a 0xc51b80210ffe 0x2ccc004800f0b3e 0x29b47ff813e8027)) (q (w 0x3f457f81450026 0x343318a1d154a 0x34408689510436 0x6e4010803d1336) (w 0x167c0018009146e 0x85c00c8b33001e 0x10c2a08a708013 0x16dc0008140801f))))) (q (q (q (q (w 0x4b436e80b48027 0x25ac5448a610043 0x8455740238012 0x8c3b38e0101e6) (w 0x3c0c080130ee6 0x1fc408840218012 0x4c010839c8047 0x4e0c0800f0046)) (q (w 0x13c52f811f1655 0x1d9c06040218086 0x960218019154a 0x3ad4000806d14d9) (w 0x1a3405f40278042 0x6c2c98495027a 0x1e4c3b48a6d151e 0xa600c800f0042))) (q (q (w 0x1dd401480b312e9 0x3c0108013004e 0x28743b380a2801f 0x3e0118043001e) (w 0x4e0bc87f11d69 0x8e021800f14e2 0x158a013c0010871 0x1c84275874f0666)) (q (w 0x146456e90050246 0x3bc0cd8d1b0e62 0x44325858d002a 0x6400481950306) (w 0x9e3b380268053 0x34c014402d8046 0x3c016801d025a 0x1fc4155401d8046)))) (q (q (q (w 0x3c00e896702f2 0x1dd4002400f8042 0x64004800f003b 0x8e0218a210043) (w 0x8c54e817910b1 0x9c011c04314e2 0x2400c80048053 0xb42db83ae805b)) (q (w 0x1fc40108a1c805b 0x8601486d70052 0x10c01087670191 0xbc70480928053) (w 0x12017c231020e 0xfc531800f0ee2 0x24010802914da 0x29b2007c0130032))) (q (q (w 0x3c011802718be 0x13c3f88a5e801f 0x22007c043001e 0x40456040139f2a) (w 0x8602189791d52 0x10c5108a9d003a 0x9c00ec0190012 0x49c0ae80168047)) (q (w 0x15c403a87470b26 0xe2455780a10012 0x5440c0807d12a2 0x240808aa50da2) (w 0x404a00bc0430032 0x1dd43a385931ae2 0x136c0808a1d002e 0x3ee200bc019010e))))))) (q (q (q (q (q (q (w 0x1b4421580d510c2 0x25844ac8975126a 0x64004801712de 0x2b446b88056802f) (w 0x404c27a803502b6 0x49c09a8079107e 0x28743ba87470b26 0x21c26d81010486)) (q (w 0xeba00bc019002e 0x5c4b089750196 0x5e00c84db010e 0x1dd40a087c10301) (w 0x28744dc899b0856 0x10c00b810100fa 0x345c75940178b2e 0x196c08740298202))) (q (q (w 0x5c0148596806b 0x5e00e800f0046 0x59c07682db18dd 0x241b1891d1022) (w 0x6408c80388047 0x72c10240298012 0x55c08d8063018e 0xec0b1865d02ca)) (q (w 0xa40058197078e 0x6409a80871e26 0x19bc0a5862a8017 0x2b54002852b0eda) (w 0x246c47588a91226 0x136c4908a5101c6 0xd8c48e881102e6 0xe600c800900ee)))) (q (q (q (w 0xe4509814d0155 0xa400f81970bba 0xcf4528817301ee 0x2044011800b022a) (w 0x24841b183bd123a 0x115c26d87770002 0x10c067807702ce 0x12000c0190012)) (q (w 0x7e00c80091ea2 0x7c430802d1e85 0x7e0048019000a 0x2a6405d8861201d) (w 0x3c03b801f1426 0xef400540238012 0x142db8fa70012 0x240b3845709b6))) (q (q (w 0x401186d90032 0x2e007801d002e 0x3c00e80010045 0x3cfc0024023802e) (w 0x147d380190012 0x3212014c0090032 0xa45098a99006a 0x40058023022a)) (q (w 0x5c00e800f09b6 0x4040b489628003 0x400e802701a2 0x5e013801e8017) (w 0x9c00b81171531 0x6000801d0016 0x283c02180dd0c45 0x40470f40018002))))) (q (q (q (q (w 0x7d439b85190ba2 0x25c02680b90022 0x20ec86186090bfa 0x164c4df805b038e) (w 0x6400480330e8e 0x13c08089688017 0x16dc75640178086 0x3ad200ec4db0016)) (q (w 0x25d200fc5b70202 0x2c00e801f010a 0x3c26d8021002e 0x3aa42bb400b8002) (w 0x2e200bc0431442 0x20ec094860903ea 0x1d1c4df8647038e 0x9c7d684db02ce))) (q (q (w 0x7406e8160803b 0x400b800b001e 0xb451040018086 0x142005c043153a) (w 0x2400c8043000a 0x762cf8000801f 0x29b450e801b0ff1 0x74599800312ea)) (q (w 0x745998003151e 0xc50e8775001e 0x239a00dc01d1666 0x4c43d88052122) (w 0x17a410c810b1c46 0x34ea009c0090002 0x2c5200fc00900ea 0x15d400986390ace)))) (q (q (q (w 0x2202009c0010432 0x2afc23880131c4a 0x28dc0d7872b03d2 0xc5528a53156a) (w 0x6400e80011666 0x694018802e8043 0x8e00e81250006 0x8c4a8822d003d)) (q (w 0x36c0998abf0bd2 0x123c51b80211372 0xc4ba8aa50da2 0x6400e80011666) (w 0xc167401f8012 0x4a010c01d1666 0x1cac0f48abf10fa 0x294c55a8a370042))) (q (q (w 0xc552848f143a 0x6400085eb1666 0x42455f4013803a 0x17ac00989b901b6) (w 0x287451b801f1336 0x45998003154a 0xc547801d0032 0x2a64007801d1666)) (q (w 0x7400d8b330006 0x2ccc0018a1d0eea 0x7743fc4013803a 0x287400e80030c8e) (w 0x2ccc0018a6d0026 0x1a1a00dceb5003a 0x7e1238c4d015a 0x2ad421580890255)))))) (q (q (q (q (q (w 0x403b8aa5091e 0x387a010c0190012 0x14646f38add1d82 0x235c008803b0e62) (w 0x844dc833f035a 0xdc00f8975077a 0x136c3318a37000e 0x287400986470036)) (q (w 0x640048b330006 0x16c55f4007803a 0x4ea008c01d0006 0x31a44ba821d00ee) (w 0x17d4633907b12a2 0x28dc003899b07de 0x440018aa50036 0x2400e8b330026))) (q (q (w 0x1e75a80190002 0x1a008c77500d1 0x1405240138082 0x16dc08088611ef2) (w 0x1600380190012 0x252c0cc864f1361 0x3ddc14e80770886 0x40450a8a6512de)) (q (w 0x6e00480190d7e 0x8d44a681311365 0x1dc69f89950496 0x21844b88a67091e) (w 0x268a00fc0090002 0x92c11a893d0262 0x306403b8d3f1306 0x7c3b98121141a)))) (q (q (q (w 0x1dec2ee81010036 0x172c33e82070efe 0x1fc43dd84210346 0x24000864710c2) (w 0x1a3402280f10032 0x1c009800510c2 0x1c43084970032 0x21847c283af000b)) (q (w 0x115c002c007000a 0x4e00a8004800f 0x3a00ac0430a81 0xc55781a90eea) (w 0x31e40538773002a 0x4c002801d09b6 0x12c05340158086 0x10c003801d0026))) (q (q (w 0x3a005c00b0027 0x2c00180131ea2 0x2e0028169003a 0x2dc09780471ebd) (w 0x39c4dc8365028a 0x29b4368801303ae 0x191c01280150006 0x24005824d1666)) (q (w 0x600e80050002 0x25444dc844d0055 0x266c09d821b0412 0x2c00686470002) (w 0xc536801300ee 0x1401280151666 0x440038009003a 0x140b48043003a))))) (w 0x5c0018a1c8003 0x140b4801d0002 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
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
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h58 h59 h64 h91 h108 h120 h122 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2755941 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3425,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z774,Z4043,Z774,Z774⟩,Z1532,Z2359⟩,⟨⟨Z176,Z3615,Z176,Z176⟩,⟨Z923,Z4122,Z923,Z923⟩,(R u101 (R u65 Z1692 65) 101),(R Z2483 u108 108)⟩,⟨⟨Z469,Z3813,Z469,Z469⟩,(R u21 Z1077 21),(R u37 Z1875 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z603,Z3944,Z603,Z603⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),Z2048,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3458,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z791,(R Z4064 u91 91),Z791,Z791⟩,Z1553,Z2378⟩,⟨⟨(R Z270 u5 5),Z3652,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z962,Z4142,Z962,Z962⟩,Z1750,Z2583⟩,⟨⟨Z495,Z3868,Z495,Z495⟩,Z1129,Z1905,Z2804⟩,⟨⟨Z645,Z3962,Z645,Z645⟩,Z1431,Z2135,Z3192⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3519,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z813,Z4082,Z813,Z813⟩,Z1578,Z2411⟩,⟨⟨Z334,Z3694,Z334,Z334⟩,⟨(R Z1014 u28 28),Z4166,(R Z1014 u28 28),(R Z1014 u28 28)⟩,Z1787,Z2649⟩,⟨⟨Z515,Z3904,Z515,Z515⟩,Z1180,(R u101 Z1940 101),(R u120 Z2889 120)⟩,⟨⟨Z695,(R Z3985 u91 91),Z695,Z695⟩,(R u21 Z1449 21),(R (R Z2220 u108 108) u123 123),Z3317⟩⟩,⟨⟨⟨Z141,Z3570,Z141,Z141⟩,⟨(R u21 (R u1 Z842 1) 21),Z4104,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R (R Z1628 u28 28) u64 64),Z2432⟩,⟨⟨Z406,Z3756,Z406,Z406⟩,(R u21 Z1044 21),(R Z1840 u44 44),Z2683⟩,⟨⟨(R Z559 u91 91),(R Z3924 u91 91),(R Z559 u91 91),(R Z559 u91 91)⟩,(R u120 Z1221 120),(R u101 Z2000 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z724,Z4011,Z724,Z724⟩,Z1507,Z2332,Z3372⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3433,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z778,(R Z4051 u91 91),Z778,Z778⟩,Z1538,Z2366⟩,⟨⟨Z180,Z3619,Z180,Z180⟩,⟨Z927,Z4126,Z927,Z927⟩,Z1712,(R (R Z2487 u108 108) u128 128)⟩,⟨⟨Z473,Z3820,Z473,Z473⟩,(R u21 Z1083 21),(R u37 Z1882 37),(R Z2776 u56 56)⟩,⟨⟨(R Z614 u108 108),Z3948,(R Z614 u108 108),(R Z614 u108 108)⟩,Z1319,Z2052,(R u121 Z3138 121)⟩⟩,⟨⟨⟨Z61,Z3495,Z61,Z61⟩,⟨Z795,Z4068,Z795,Z795⟩,Z1558,Z2382⟩,⟨⟨Z286,Z3658,Z286,Z286⟩,⟨(R Z983 u91 91),Z4147,(R Z983 u91 91),(R Z983 u91 91)⟩,Z1755,(R Z2592 u122 122)⟩,⟨⟨Z499,Z3877,Z499,Z499⟩,(R u21 Z1133 21),(R u37 Z1909 37),(R Z2830 u56 56)⟩,⟨⟨Z651,Z3969,Z651,Z651⟩,Z1435,(R (R Z2143 u44 44) u58 58),(R (R Z3207 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3525,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z817,Z4087,Z817,Z817⟩,Z1587,Z2415⟩,⟨⟨(R Z348 u69 69),Z3712,(R Z348 u69 69),(R Z348 u69 69)⟩,Z1018,Z1798,Z2656⟩,⟨⟨Z520,Z3909,Z520,Z520⟩,Z1190,(R u37 Z1959 37),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z706,Z3992,Z706,Z706⟩,(R u85 Z1475 85),(R u37 Z2278 37),Z3322⟩⟩,⟨⟨⟨Z151,Z3579,Z151,Z151⟩,⟨(R u85 (R u65 Z875 65) 85),Z4108,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1635,Z2450⟩,⟨⟨(R u65 Z434 65),Z3760,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1050 21),Z1845,Z2687⟩,⟨⟨Z576,Z3929,Z576,Z576⟩,(R u120 Z1226 120),Z2018,(R u59 (R u57 Z3003 57) 59)⟩,⟨⟨Z746,Z4015,Z746,Z746⟩,Z1513,Z2341,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3439,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z783,(R Z4055 u91 91),Z783,Z783⟩,Z1542,Z2370⟩,⟨⟨Z184,Z3635,Z184,Z184⟩,⟨Z933,Z4131,Z933,Z933⟩,Z1727,Z2553⟩,⟨⟨Z478,Z3858,Z478,Z478⟩,(R u85 Z1106 85),(R u101 Z1891 101),(R u120 Z2792 120)⟩,⟨⟨Z619,Z3952,Z619,Z619⟩,(R Z1336 u122 122),(R u120 Z2057 120),Z3155⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3503,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z805,Z4072,Z805,Z805⟩,Z1562,Z2387⟩,⟨⟨Z290,Z3665,Z290,Z290⟩,⟨Z990,Z4152,Z990,Z990⟩,Z1760,Z2626⟩,⟨⟨Z503,Z3881,Z503,Z503⟩,(R u85 Z1157 85),(R u101 Z1932 101),(R u120 Z2840 120)⟩,⟨⟨(R Z668 u69 69),Z3973,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1439,(R (R Z2167 u108 108) u122 122),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3547,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z821,Z4092,Z821,Z821⟩,Z1599,Z2420⟩,⟨⟨Z372,Z3735,Z372,Z372⟩,Z1031,Z1808,Z2663⟩,⟨⟨Z538,Z3915,Z538,Z538⟩,(R Z1205 u56 56),(R u37 Z1969 37),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z711,Z3996,Z711,Z711⟩,(R u85 Z1487 85),(R u101 Z2310 101),Z3326⟩⟩,⟨⟨⟨Z158,Z3599,Z158,Z158⟩,⟨Z897,Z4113,Z897,Z897⟩,Z1649,(R Z2459 u64 64)⟩,⟨⟨(R u65 Z443 65),Z3776,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1060 85),(R Z1865 u108 108),(R u120 Z2691 120)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z3933,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R u121 Z1268 121),Z2029,(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨Z751,Z4019,Z751,Z751⟩,Z1518,Z2345,Z3399⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3449,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z787,(R Z4059 u91 91),Z787,Z787⟩,Z1546,Z2374⟩,⟨⟨Z188,Z3644,Z188,Z188⟩,⟨Z943,Z4138,Z943,Z943⟩,Z1734,(R (R Z2563 u49 49) u58 58)⟩,⟨⟨Z488,Z3862,Z488,Z488⟩,(R u85 Z1110 85),(R u101 Z1896 101),Z2796⟩,⟨⟨(R Z639 u5 5),Z3956,(R Z639 u5 5),(R Z639 u5 5)⟩,(R Z1340 u122 122),(R u121 Z2102 121),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3512,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z809,Z4077,Z809,Z809⟩,Z1571,Z2391⟩,⟨⟨(R Z322 u5 5),Z3689,(R Z322 u5 5),(R Z322 u5 5)⟩,⟨Z1001,Z4158,Z1001,Z1001⟩,Z1765,(R Z2644 u123 123)⟩,⟨⟨Z507,Z3897,Z507,Z507⟩,(R u85 Z1167 85),(R u101 Z1936 101),Z2850⟩,⟨⟨Z681,Z3978,Z681,Z681⟩,(R Z1443 u91 91),Z2209,(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3564,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z825,Z4100,Z825,Z825⟩,Z1608,Z2426⟩,⟨⟨Z402,Z3747,Z402,Z402⟩,Z1038,Z1817,Z2677⟩,⟨⟨Z545,Z3919,Z545,Z545⟩,Z1216,(R u101 Z1995 101),(R u121 Z2941 121)⟩,⟨⟨Z719,Z4002,Z719,Z719⟩,Z1500,(R u101 Z2322 101),Z3333⟩⟩,⟨⟨⟨Z172,Z3609,Z172,Z172⟩,⟨Z904,Z4117,Z904,Z904⟩,(R Z1657 u128 128),Z2465⟩,⟨⟨Z460,Z3783,Z460,Z460⟩,(R u85 Z1068 85),(R Z1869 u108 108),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z593,Z3939,Z593,Z593⟩,Z1305,(R u120 Z2043 120),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z764,Z4033,Z764,Z764⟩,Z1525,Z2354,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3427,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z775,Z4047,Z775,Z775⟩,Z1533,Z2361⟩,⟨⟨Z177,Z3616,Z177,Z177⟩,⟨Z924,Z4123,Z924,Z924⟩,(R u101 (R u65 Z1698 65) 101),(R (R Z2484 u108 108) u128 128)⟩,⟨⟨Z470,Z3816,Z470,Z470⟩,(R u21 Z1078 21),(R u37 Z1876 37),Z2753⟩,⟨⟨Z605,(R Z3945 u91 91),Z605,Z605⟩,(R (R Z1313 u25 25) u58 58),(R u120 Z2049 120),(R (R (R Z3103 u108 108) u123 123) u128 128)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3460,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z792,Z4065,Z792,Z792⟩,Z1554,Z2379⟩,⟨⟨(R Z271 u5 5),Z3653,(R Z271 u5 5),(R Z271 u5 5)⟩,⟨Z968,Z4143,Z968,Z968⟩,Z1752,(R Z2588 u122 122)⟩,⟨⟨Z496,Z3874,Z496,Z496⟩,(R u21 Z1130 21),(R u37 Z1906 37),Z2806⟩,⟨⟨Z647,(R Z3965 u91 91),Z647,Z647⟩,Z1432,(R (R (R Z2138 u41 41) u44 44) u58 58),Z3204⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3521,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z814,Z4083,Z814,Z814⟩,Z1579,Z2412⟩,⟨⟨Z335,Z3696,Z335,Z335⟩,⟨(R Z1015 u28 28),Z4167,(R Z1015 u28 28),(R Z1015 u28 28)⟩,Z1791,Z2650⟩,⟨⟨Z517,Z3906,Z517,Z517⟩,Z1182,(R u101 Z1941 101),(R u120 Z2891 120)⟩,⟨⟨Z697,(R Z3986 u91 91),Z697,Z697⟩,(R u21 Z1455 21),(R (R Z2221 u108 108) u123 123),Z3318⟩⟩,⟨⟨⟨Z146,Z3572,Z146,Z146⟩,⟨(R u85 (R u65 Z862 65) 85),Z4105,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R (R Z1629 u28 28) u64 64),Z2435⟩,⟨⟨(R u1 Z408 1),Z3757,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1046 21),(R Z1842 u44 44),(R u120 Z2684 120)⟩,⟨⟨(R Z562 u91 91),Z3925,(R Z562 u91 91),(R Z562 u91 91)⟩,Z1222,Z2009,(R u59 (R u57 Z3000 57) 59)⟩,⟨⟨Z740,Z4012,Z740,Z740⟩,Z1510,Z2333,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3434,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z780,(R Z4052 u91 91),Z780,Z780⟩,Z1539,Z2367⟩,⟨⟨Z181,Z3620,Z181,Z181⟩,⟨Z929,Z4127,Z929,Z929⟩,Z1723,(R u121 Z2516 121)⟩,⟨⟨Z474,Z3823,Z474,Z474⟩,(R u21 Z1085 21),(R u37 (R Z1888 u5 5) 37),(R Z2777 u56 56)⟩,⟨⟨(R Z615 u108 108),Z3949,(R Z615 u108 108),(R Z615 u108 108)⟩,Z1322,(R u120 Z2053 120),(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3496,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z796,Z4069,Z796,Z796⟩,Z1559,Z2383⟩,⟨⟨Z287,Z3660,Z287,Z287⟩,⟨(R Z986 u91 91),Z4148,(R Z986 u91 91),(R Z986 u91 91)⟩,Z1756,(R Z2593 u122 122)⟩,⟨⟨Z500,Z3878,Z500,Z500⟩,(R u21 Z1140 21),(R u37 Z1910 37),(R u120 Z2837 120)⟩,⟨⟨Z660,Z3970,Z660,Z660⟩,Z1436,Z2161,(R Z3209 u122 122)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3539,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z818,Z4088,Z818,Z818⟩,Z1588,Z2416⟩,⟨⟨(R Z352 u69 69),Z3713,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1019,Z1799,Z2657⟩,⟨⟨Z521,Z3910,Z521,Z521⟩,Z1193,(R u37 Z1960 37),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z707,Z3993,Z707,Z707⟩,(R u85 Z1481 85),(R u37 Z2291 37),Z3323⟩⟩,⟨⟨⟨Z152,Z3589,Z152,Z152⟩,⟨Z883,Z4109,Z883,Z883⟩,Z1638,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u65 Z437 65),Z3762,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1052 21),Z1847,Z2688⟩,⟨⟨(R Z586 u28 28),Z3930,(R Z586 u28 28),(R Z586 u28 28)⟩,(R u120 Z1227 120),Z2020,(R u59 (R u57 Z3010 57) 59)⟩,⟨⟨Z747,Z4016,Z747,Z747⟩,Z1514,Z2342,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3445,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z784,(R Z4056 u91 91),Z784,Z784⟩,Z1543,Z2371⟩,⟨⟨Z185,Z3639,Z185,Z185⟩,⟨Z934,Z4132,Z934,Z934⟩,Z1728,Z2554⟩,⟨⟨Z479,Z3859,Z479,Z479⟩,(R u85 Z1107 85),(R u101 Z1892 101),(R u120 Z2793 120)⟩,⟨⟨Z621,Z3953,Z621,Z621⟩,(R Z1337 u122 122),(R u121 Z2093 121),Z3158⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3506,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z806,Z4073,Z806,Z806⟩,Z1563,Z2388⟩,⟨⟨Z291,Z3666,Z291,Z291⟩,⟨Z992,Z4153,Z992,Z992⟩,Z1761,Z2630⟩,⟨⟨Z504,Z3886,Z504,Z504⟩,(R u85 Z1158 85),(R u101 Z1933 101),(R u120 Z2841 120)⟩,⟨⟨(R Z670 u69 69),Z3974,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1440,(R Z2168 u122 122),Z3251⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3550,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z822,Z4097,Z822,Z822⟩,(R Z1600 u91 91),Z2421⟩,⟨⟨Z374,Z3742,Z374,Z374⟩,Z1035,Z1809,Z2667⟩,⟨⟨Z539,Z3916,Z539,Z539⟩,(R Z1206 u56 56),(R u101 Z1985 101),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z713,Z3998,Z713,Z713⟩,(R u85 Z1490 85),(R u101 Z2311 101),Z3327⟩⟩,⟨⟨⟨Z159,Z3602,Z159,Z159⟩,⟨Z898,Z4114,Z898,Z898⟩,(R Z1654 u128 128),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u65 Z446 65),Z3778,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u85 Z1062 85),(R Z1866 u108 108),(R u120 Z2692 120)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z3935,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R u121 Z1271 121),(R Z2034 u56 56),(R u59 (R u57 Z3014 57) 59)⟩,⟨⟨Z753,Z4027,Z753,Z753⟩,Z1519,Z2346,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3452,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z788,(R Z4060 u91 91),Z788,Z788⟩,Z1547,Z2375⟩,⟨⟨Z190,Z3645,Z190,Z190⟩,⟨Z944,Z4139,Z944,Z944⟩,Z1735,(R (R Z2565 u49 49) u58 58)⟩,⟨⟨Z489,Z3863,Z489,Z489⟩,(R u85 Z1111 85),(R u101 Z1898 101),Z2797⟩,⟨⟨(R Z640 u5 5),Z3958,(R Z640 u5 5),(R Z640 u5 5)⟩,Z1358,(R u121 Z2106 121),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3514,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z810,Z4078,Z810,Z810⟩,Z1572,Z2392⟩,⟨⟨(R Z323 u5 5),Z3690,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨(R Z1010 u28 28),Z4160,(R Z1010 u28 28),(R Z1010 u28 28)⟩,Z1771,(R Z2645 u123 123)⟩,⟨⟨Z510,Z3899,Z510,Z510⟩,(R u85 Z1168 85),(R u101 Z1937 101),Z2852⟩,⟨⟨Z688,Z3979,Z688,Z688⟩,(R Z1444 u91 91),Z2214,(R (R Z3260 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3566,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z826,Z4101,Z826,Z826⟩,Z1614,Z2427⟩,⟨⟨Z403,Z3750,Z403,Z403⟩,Z1039,Z1818,(R u120 Z2678 120)⟩,⟨⟨Z547,Z3921,Z547,Z547⟩,(R u120 Z1217 120),(R u101 Z1996 101),(R u121 Z2942 121)⟩,⟨⟨Z720,Z4003,Z720,Z720⟩,Z1501,Z2325,Z3334⟩⟩,⟨⟨⟨Z173,Z3610,Z173,Z173⟩,⟨Z908,Z4118,Z908,Z908⟩,(R Z1658 u128 128),Z2470⟩,⟨⟨Z462,Z3784,Z462,Z462⟩,(R u85 Z1069 85),(R Z1870 u108 108),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z596,Z3940,Z596,Z596⟩,(R (R Z1309 u25 25) u28 28),(R u120 Z2045 120),(R (R (R (R Z3099 u108 108) u122 122) u123 123) u128 128)⟩,⟨⟨Z771,(R Z4034 u91 91),Z771,Z771⟩,Z1527,Z2355,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3428,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z776,Z4048,Z776,Z776⟩,Z1536,Z2362⟩,⟨⟨Z178,Z3617,Z178,Z178⟩,⟨Z925,Z4124,Z925,Z925⟩,(R u101 (R u65 Z1703 65) 101),(R Z2485 u128 128)⟩,⟨⟨Z471,Z3817,Z471,Z471⟩,(R u21 Z1079 21),(R u37 Z1879 37),Z2770⟩,⟨⟨Z612,Z3946,Z612,Z612⟩,(R (R Z1314 u28 28) u58 58),Z2050,(R u121 Z3132 121)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3465,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z793,Z4066,Z793,Z793⟩,Z1556,Z2380⟩,⟨⟨(R Z272 u5 5),Z3654,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z969,Z4145,Z969,Z969⟩,Z1753,(R Z2589 u122 122)⟩,⟨⟨Z497,Z3875,Z497,Z497⟩,(R u21 Z1131 21),(R u37 Z1907 37),(R Z2827 u56 56)⟩,⟨⟨Z648,Z3966,Z648,Z648⟩,Z1433,(R (R (R Z2140 u41 41) u44 44) u58 58),(R (R Z3205 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3522,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z815,Z4084,Z815,Z815⟩,Z1582,Z2413⟩,⟨⟨Z343,Z3708,Z343,Z343⟩,Z1016,Z1796,Z2651⟩,⟨⟨Z518,Z3907,Z518,Z518⟩,Z1187,Z1957,(R u120 Z2892 120)⟩,⟨⟨Z698,Z3988,Z698,Z698⟩,(R u21 Z1461 21),(R Z2222 u123 123),Z3319⟩⟩,⟨⟨⟨Z149,Z3574,Z149,Z149⟩,⟨(R u85 (R u65 Z868 65) 85),Z4106,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R (R Z1631 u28 28) u64 64),Z2437⟩,⟨⟨(R u1 Z411 1),Z3758,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u21 Z1048 21),(R Z1843 u44 44),(R u120 Z2685 120)⟩,⟨⟨(R Z564 u91 91),Z3927,(R Z564 u91 91),(R Z564 u91 91)⟩,(R u120 Z1223 120),Z2011,(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨Z743,Z4013,Z743,Z743⟩,Z1511,Z2335,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3436,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z781,(R Z4053 u91 91),Z781,Z781⟩,Z1540,Z2368⟩,⟨⟨Z182,Z3632,Z182,Z182⟩,⟨Z930,Z4128,Z930,Z930⟩,Z1724,Z2537⟩,⟨⟨Z475,Z3830,Z475,Z475⟩,(R u85 Z1103 85),(R u101 Z1889 101),(R u120 Z2790 120)⟩,⟨⟨(R Z616 u108 108),Z3950,(R Z616 u108 108),(R Z616 u108 108)⟩,Z1325,(R u120 Z2054 120),(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3500,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z797,Z4070,Z797,Z797⟩,Z1560,Z2385⟩,⟨⟨Z288,Z3661,Z288,Z288⟩,⟨(R Z988 u91 91),Z4149,(R Z988 u91 91),(R Z988 u91 91)⟩,Z1757,Z2594⟩,⟨⟨Z501,Z3879,Z501,Z501⟩,Z1154,(R u37 Z1911 37),(R u120 Z2838 120)⟩,⟨⟨(R Z665 u69 69),Z3971,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1437,(R (R Z2164 u108 108) u122 122),(R (R Z3210 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3545,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z819,Z4089,Z819,Z819⟩,Z1589,Z2417⟩,⟨⟨Z365,Z3715,Z365,Z365⟩,Z1027,Z1800,Z2661⟩,⟨⟨Z522,Z3911,Z522,Z522⟩,Z1196,(R u37 Z1961 37),(R u120 Z2908 120)⟩,⟨⟨Z709,Z3994,Z709,Z709⟩,(R u85 Z1482 85),(R (R Z2299 u41 41) u61 61),Z3324⟩⟩,⟨⟨⟨Z155,Z3596,Z155,Z155⟩,⟨Z894,Z4111,Z894,Z894⟩,Z1644,(R Z2457 u44 44)⟩,⟨⟨(R u65 Z440 65),Z3763,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u21 Z1057 21),Z1850,Z2689⟩,⟨⟨(R Z587 u44 44),Z3931,(R Z587 u44 44),(R Z587 u44 44)⟩,(R u120 Z1228 120),Z2022,(R u59 (R u57 Z3011 57) 59)⟩,⟨⟨Z748,Z4017,Z748,Z748⟩,Z1515,Z2343,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3446,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z785,(R Z4057 u91 91),Z785,Z785⟩,Z1544,Z2372⟩,⟨⟨Z186,Z3641,Z186,Z186⟩,⟨Z936,Z4133,Z936,Z936⟩,Z1729,Z2560⟩,⟨⟨Z484,Z3860,Z484,Z484⟩,(R u85 Z1108 85),(R u101 Z1894 101),(R u120 Z2794 120)⟩,⟨⟨Z622,Z3954,Z622,Z622⟩,(R Z1338 u122 122),(R u121 Z2096 121),Z3178⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3509,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z807,Z4074,Z807,Z807⟩,Z1565,Z2389⟩,⟨⟨Z293,Z3668,Z293,Z293⟩,⟨Z995,Z4156,Z995,Z995⟩,Z1762,(R Z2641 u123 123)⟩,⟨⟨Z505,Z3895,Z505,Z505⟩,(R u85 Z1159 85),(R u101 Z1934 101),(R u120 Z2842 120)⟩,⟨⟨Z671,Z3975,Z671,Z671⟩,(R Z1441 u91 91),(R (R Z2169 u108 108) u122 122),Z3257⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3551,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z823,Z4098,Z823,Z823⟩,(R Z1601 u91 91),Z2424⟩,⟨⟨Z400,Z3745,Z400,Z400⟩,Z1036,Z1811,(R u120 Z2674 120)⟩,⟨⟨Z542,Z3917,Z542,Z542⟩,Z1213,(R u101 Z1986 101),(R u121 Z2939 121)⟩,⟨⟨Z714,Z4000,Z714,Z714⟩,(R u85 Z1493 85),(R u101 Z2316 101),Z3328⟩⟩,⟨⟨⟨Z160,Z3606,Z160,Z160⟩,⟨Z899,Z4115,Z899,Z899⟩,(R Z1655 u128 128),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z455,Z3780,Z455,Z455⟩,(R u85 Z1065 85),Z1867,Z2697⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z3937,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R u121 Z1280 121),(R Z2035 u56 56),(R u59 (R u57 Z3015 57) 59)⟩,⟨⟨Z756,Z4031,Z756,Z756⟩,Z1520,Z2348,Z3413⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3454,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z789,(R Z4062 u91 91),Z789,Z789⟩,Z1548,Z2376⟩,⟨⟨Z191,Z3649,Z191,Z191⟩,⟨Z945,Z4140,Z945,Z945⟩,Z1737,(R Z2567 u58 58)⟩,⟨⟨Z491,Z3864,Z491,Z491⟩,(R u85 Z1112 85),(R u101 Z1901 101),Z2798⟩,⟨⟨(R Z643 u5 5),Z3959,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u59 Z1361 59),(R u121 Z2109 121),(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨Z88,Z3515,Z88,Z88⟩,⟨Z811,Z4079,Z811,Z811⟩,Z1575,Z2408⟩,⟨⟨(R Z326 u5 5),Z3691,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R Z1011 u28 28),Z4161,(R Z1011 u28 28),(R Z1011 u28 28)⟩,Z1772,(R Z2646 u123 123)⟩,⟨⟨Z512,(R Z3902 u91 91),Z512,Z512⟩,(R u85 Z1169 85),(R u101 Z1938 101),Z2858⟩,⟨⟨Z693,Z3980,Z693,Z693⟩,(R Z1445 u91 91),(R (R Z2217 u108 108) u123 123),(R (R Z3262 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3568,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z827,Z4102,Z827,Z827⟩,Z1620,Z2428⟩,⟨⟨Z404,Z3752,Z404,Z404⟩,Z1040,Z1825,(R u120 Z2679 120)⟩,⟨⟨Z551,Z3922,Z551,Z551⟩,(R u120 Z1218 120),(R u101 Z1997 101),(R u121 Z2943 121)⟩,⟨⟨Z722,Z4004,Z722,Z722⟩,Z1503,Z2329,Z3337⟩⟩,⟨⟨⟨Z174,Z3613,Z174,Z174⟩,⟨Z920,Z4119,Z920,Z920⟩,(R u37 (R u1 Z1666 1) 37),Z2476⟩,⟨⟨Z463,Z3810,Z463,Z463⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1873 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z597,Z3941,Z597,Z597⟩,(R (R (R Z1310 u25 25) u28 28) u58 58),Z2046,(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨Z772,Z4039,Z772,Z772⟩,Z1529,Z2356,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3432,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z777,(R Z4050 u91 91),Z777,Z777⟩,Z1537,Z2365⟩,⟨⟨Z179,Z3618,Z179,Z179⟩,⟨Z926,Z4125,Z926,Z926⟩,(R u101 (R u65 Z1704 65) 101),(R (R Z2486 u108 108) u128 128)⟩,⟨⟨Z472,Z3818,Z472,Z472⟩,(R u21 Z1080 21),(R u37 Z1880 37),Z2771⟩,⟨⟨(R Z613 u108 108),Z3947,(R Z613 u108 108),(R Z613 u108 108)⟩,Z1317,(R u120 Z2051 120),(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3467,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z794,Z4067,Z794,Z794⟩,Z1557,Z2381⟩,⟨⟨Z284,Z3656,Z284,Z284⟩,⟨Z972,Z4146,Z972,Z972⟩,Z1754,(R Z2591 u122 122)⟩,⟨⟨Z498,Z3876,Z498,Z498⟩,(R u21 Z1132 21),(R u37 Z1908 37),(R Z2829 u56 56)⟩,⟨⟨Z650,Z3967,Z650,Z650⟩,Z1434,(R (R (R Z2141 u41 41) u44 44) u58 58),(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3524,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z816,Z4086,Z816,Z816⟩,Z1583,Z2414⟩,⟨⟨Z346,Z3710,Z346,Z346⟩,Z1017,Z1797,Z2655⟩,⟨⟨Z519,Z3908,Z519,Z519⟩,Z1188,Z1958,(R u120 Z2897 120)⟩,⟨⟨Z702,Z3991,Z702,Z702⟩,(R (R Z1470 u25 25) u61 61),Z2276,Z3321⟩⟩,⟨⟨⟨Z150,Z3578,Z150,Z150⟩,⟨(R u85 (R u65 Z873 65) 85),Z4107,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R (R Z1632 u28 28) u64 64),Z2444⟩,⟨⟨(R u1 Z417 1),Z3759,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u21 Z1049 21),(R Z1844 u44 44),(R u120 Z2686 120)⟩,⟨⟨Z565,Z3928,Z565,Z565⟩,(R u120 Z1224 120),Z2016,(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨Z745,Z4014,Z745,Z745⟩,Z1512,Z2340,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3437,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z782,(R Z4054 u91 91),Z782,Z782⟩,Z1541,Z2369⟩,⟨⟨Z183,Z3633,Z183,Z183⟩,⟨Z932,Z4130,Z932,Z932⟩,Z1726,Z2541⟩,⟨⟨Z476,Z3854,Z476,Z476⟩,(R u85 Z1104 85),(R u101 Z1890 101),(R u120 Z2791 120)⟩,⟨⟨(R Z617 u108 108),Z3951,(R Z617 u108 108),(R Z617 u108 108)⟩,Z1326,(R u120 Z2056 120),(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3501,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z804,Z4071,Z804,Z804⟩,Z1561,Z2386⟩,⟨⟨Z289,Z3663,Z289,Z289⟩,⟨Z989,Z4151,Z989,Z989⟩,Z1758,(R Z2617 u49 49)⟩,⟨⟨Z502,Z3880,Z502,Z502⟩,(R u85 Z1156 85),(R u37 Z1913 37),(R u120 Z2839 120)⟩,⟨⟨(R Z666 u69 69),Z3972,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1438,(R (R Z2166 u108 108) u122 122),Z3211⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3546,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z820,Z4090,Z820,Z820⟩,Z1595,Z2418⟩,⟨⟨Z369,Z3733,Z369,Z369⟩,Z1029,Z1801,Z2662⟩,⟨⟨Z536,Z3913,Z536,Z536⟩,Z1199,(R u37 Z1962 37),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z710,Z3995,Z710,Z710⟩,(R u85 Z1484 85),(R u101 Z2304 101),Z3325⟩⟩,⟨⟨⟨Z156,Z3598,Z156,Z156⟩,⟨Z896,Z4112,Z896,Z896⟩,Z1646,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u65 Z441 65),Z3764,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u21 (R Z1059 u5 5) 21),Z1851,(R u120 Z2690 120)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z3932,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,Z1229,Z2026,(R u59 (R u57 Z3012 57) 59)⟩,⟨⟨Z749,(R Z4018 u91 91),Z749,Z749⟩,Z1516,Z2344,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3447,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z786,(R Z4058 u91 91),Z786,Z786⟩,Z1545,Z2373⟩,⟨⟨Z187,Z3642,Z187,Z187⟩,⟨Z941,Z4134,Z941,Z941⟩,Z1732,(R (R Z2562 u49 49) u58 58)⟩,⟨⟨Z486,Z3861,Z486,Z486⟩,(R u85 Z1109 85),(R u101 Z1895 101),(R u120 Z2795 120)⟩,⟨⟨Z634,Z3955,Z634,Z634⟩,(R Z1339 u122 122),(R u121 Z2100 121),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3510,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z808,Z4076,Z808,Z808⟩,Z1570,Z2390⟩,⟨⟨(R Z298 u69 69),Z3670,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z996,Z4157,Z996,Z996⟩,Z1763,(R Z2642 u123 123)⟩,⟨⟨Z506,Z3896,Z506,Z506⟩,(R u85 Z1166 85),(R u101 Z1935 101),Z2849⟩,⟨⟨Z678,Z3976,Z678,Z678⟩,(R Z1442 u91 91),Z2170,(R (R Z3258 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3563,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z824,Z4099,Z824,Z824⟩,Z1606,Z2425⟩,⟨⟨Z401,Z3746,Z401,Z401⟩,Z1037,Z1814,Z2676⟩,⟨⟨Z543,Z3918,Z543,Z543⟩,(R u120 Z1215 120),(R u101 Z1987 101),(R u121 Z2940 121)⟩,⟨⟨Z718,Z4001,Z718,Z718⟩,Z1496,(R u101 Z2317 101),Z3331⟩⟩,⟨⟨⟨Z161,Z3608,Z161,Z161⟩,⟨Z903,Z4116,Z903,Z903⟩,(R Z1656 u128 128),Z2463⟩,⟨⟨Z459,Z3782,Z459,Z459⟩,(R u85 Z1066 85),(R Z1868 u108 108),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z592,Z3938,Z592,Z592⟩,Z1288,Z2042,Z3052⟩,⟨⟨Z762,Z4032,Z762,Z762⟩,Z1521,Z2352,Z3417⟩⟩⟩,⟨⟨⟨⟨Z35,Z3456,Z35,Z35⟩,⟨Z790,(R Z4063 u91 91),Z790,Z790⟩,Z1550,Z2377⟩,⟨⟨Z258,Z3651,Z258,Z258⟩,⟨Z946,Z4141,Z946,Z946⟩,Z1749,Z2579⟩,⟨⟨Z492,Z3866,Z492,Z492⟩,Z1128,(R u101 (R Z1904 u69 69) 101),Z2799⟩,⟨⟨(R Z644 u5 5),Z3960,(R Z644 u5 5),(R Z644 u5 5)⟩,(R (R Z1362 u25 25) u28 28),Z2117,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3517,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z812,Z4081,Z812,Z812⟩,Z1576,Z2409⟩,⟨⟨Z331,Z3692,Z331,Z331⟩,⟨(R Z1013 u28 28),Z4165,(R Z1013 u28 28),(R Z1013 u28 28)⟩,Z1775,Z2647⟩,⟨⟨Z513,Z3903,Z513,Z513⟩,(R u85 Z1170 85),(R u101 Z1939 101),(R u120 Z2888 120)⟩,⟨⟨Z694,Z3984,Z694,Z694⟩,Z1447,(R (R Z2219 u108 108) u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨⟨Z139,Z3569,Z139,Z139⟩,⟨(R u21 (R u1 Z836 1) 21),Z4103,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R Z1627 u28 28),Z2430⟩,⟨⟨Z405,Z3755,Z405,Z405⟩,Z1041,(R Z1839 u44 44),(R u120 Z2680 120)⟩,⟨⟨Z556,Z3923,Z556,Z556⟩,Z1219,(R u101 Z1998 101),(R u121 Z2944 121)⟩,⟨⟨Z723,Z4008,Z723,Z723⟩,Z1504,Z2330,Z3339⟩⟩,⟨⟨⟨Z175,Z3614,Z175,Z175⟩,⟨Z922,Z4121,Z922,Z922⟩,(R u37 (R u1 Z1672 1) 37),(R (R Z2482 u108 108) u128 128)⟩,⟨⟨Z465,Z3811,Z465,Z465⟩,Z1076,(R u37 Z1874 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z602,Z3942,Z602,Z602⟩,(R (R (R Z1311 u25 25) u28 28) u58 58),(R u120 Z2047 120),(R (R (R (R Z3101 u108 108) u122 122) u123 123) u128 128)⟩,⟨⟨Z773,Z4040,Z773,Z773⟩,Z1530,Z2358,Z3424⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
