import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2755933 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 86871619387416) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 106113677861009) (lf 98530627489893313900199942) (lf 136904835899593)) (node (node (lf 92919001391241) (lf 12080283700) (lf 92919001391241) (lf 92919001391241)) (lf 1925307) (lf 16040730831) (lf 827445)) (node (node (lf 30238650343447) (lf 139652339056726) (lf 30238650343447) (lf 30238650343447)) (lf 1499191) (lf 1117012018962432152) (lf 3383707)) (node (lf 33537050976269) (lf 106115691372719) (lf 12987084341976450695248) (lf 3293515))) (node (node (node (lf 11074084997) (lf 139648178307096) (lf 11074084997) (lf 11074084997)) (lf 125906229469349) (lf 57729796874309) (lf 15906676941)) (node (node (lf 113810124972175) (lf 136351656640566) (lf 113810124972175) (lf 113810124972175)) (lf 4228259887) (lf 114912858284177) (lf 2072701)) (node (node (lf 100615582834823) (lf 139653412798566) (lf 100615582834823) (lf 100615582834823)) (lf 12685107379) (lf 68725987057693) (lf 3490079)) (node (lf 122608365609119) (lf 9371806279240076607646) (lf 1876069) (lf 3318163))) (node (node (node (lf 13355786375) (lf 98966650126366) (lf 13355786375) (lf 13355786375)) (lf 127005338443943) (lf 1679555) (lf 16040714415)) (node (node (lf 10134659219) (lf 15301640259) (lf 10134659219) (lf 10134659219)) (lf 35737416605737) (lf 14430134419) (lf 1720444884026638398)) (node (lf 10330320810210796666888) (lf 139101174472891) (lf 69825498701915) (lf 3178801)) (node (lf 18144022437905) (lf 869299194305052832) (lf 131407277777063) (lf 3309933))) (node (node (node (lf 22541666230281) (lf 688163) (lf 22541666230281) (lf 22541666230281)) (lf 10920940892388331929636) (lf 14832771277) (lf 130857454665904)) (node (node (lf 46732801155093) (lf 139651399532616) (lf 46732801155093) (lf 46732801155093)) (lf 11879653521) (lf 972895731106496662) (lf 70926889394241)) (node (lf 972865490711117960) (lf 9298010295745849426076) (lf 140202833862871) (lf 3293509)) (node (lf 87046200935750735069642768) (lf 97926090784102505085681668) (lf 57731139051561) (lf 3506559)))) (node (node (node (node (lf 1204359) (lf 105563317338136) (lf 1204359) (lf 1204359)) (lf 8264866511433774596240) (lf 127007486189767) (lf 16712016041)) (node (node (lf 7379454317793297612932) (lf 126455917625396) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 4094042157) (lf 16040845519) (lf 16712007896)) (node (node (lf 47832447000599) (lf 136354475212896) (lf 47832447000599) (lf 47832447000599)) (lf 170427993604118) (lf 14967070931) (lf 3277077)) (node (lf 121506840682645) (lf 140200686117039) (lf 12987084341976316379168) (lf 3293521))) (node (node (node (lf 11074183301) (lf 105563585773596) (lf 11074183301) (lf 11074183301)) (lf 125906229436549) (lf 12101532530700077006856) (lf 15906480301)) (node (node (lf 113811198828687) (lf 12885590080) (lf 113811198828687) (lf 113811198828687)) (lf 12819243183) (lf 123709085556937) (lf 139105000063196)) (node (node (lf 118208171532435) (lf 16913358972) (lf 118208171532435) (lf 118208171532435)) (lf 16845889723) (lf 139103053766813) (lf 3227941)) (node (lf 122608365592727) (lf 11806208975238779502624) (lf 1062977070778040484) (lf 3490145))) (node (node (node (lf 11208417415) (lf 109961766567966) (lf 11208417415) (lf 11208417415)) (lf 100617059360903) (lf 1794255) (lf 140203773255855)) (node (node (lf 12013723795) (lf 16643981379) (lf 12013723795) (lf 12013723795)) (lf 106114751783081) (lf 1531274456545656852) (lf 140204511707326)) (node (lf 1261025489527668744) (lf 106115557138605) (lf 53332690001951) (lf 3424567)) (node (lf 53328528793617) (lf 581699) (lf 1044962122311188646) (lf 3252619))) (node (node (node (lf 79790579942186610048679940) (lf 100066832859176) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 128104984289447) (lf 13758931085) (lf 2056371)) (node (node (lf 99516071190675) (lf 15435874388) (lf 99516071190675) (lf 99516071190675)) (lf 12550840499) (lf 136904298930391) (lf 3195139)) (node (lf 10404369013426501148690) (lf 35738356211759) (lf 140202833862815) (lf 3227975)) (node (lf 123705863954589) (lf 125907571875973) (lf 136904835916005) (lf 86871082516496)))) (node (node (node (node (lf 1089541) (lf 117657945423896) (lf 1089541) (lf 1089541)) (lf 1351717) (lf 127008023109831) (lf 909419)) (node (node (lf 112710479126669) (lf 139650057355316) (lf 112710479126669) (lf 112710479126669)) (lf 15906250925) (lf 1712209) (lf 16712007896)) (node (node (lf 84022336846697872777953286) (lf 15301697636) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 104465887019158) (lf 9224371956933029675162) (lf 3408153)) (node (lf 8117414157133615939724) (lf 140200551866527) (lf 123709890961569) (lf 3539285))) (node (node (node (lf 1543577607) (lf 117658213859356) (lf 1543577607) (lf 1543577607)) (lf 1368103) (lf 8560262142083443769540) (lf 1957999)) (node (node (lf 7674566190327676371080) (lf 136352327729216) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 16040452263) (lf 123709085556881) (lf 139104060407996)) (node (node (lf 118209782210711) (lf 139654889193596) (lf 118209782210711) (lf 118209782210711)) (lf 35738222026781) (lf 139103053652125) (lf 3424553)) (node (lf 8191210140627843104910) (lf 11806492703664705503264) (lf 1892455) (lf 3539301))) (node (node (node (lf 1122313) (lf 125354929586206) (lf 1122313) (lf 1122313)) (lf 1035927981531660455) (lf 1053962173398220994) (lf 16040927441)) (node (node (lf 1220629) (lf 13422461000) (lf 1220629) (lf 1220629)) (lf 11879702673) (lf 188022797295638) (lf 70927023841401)) (node (lf 119307817394327) (lf 139101174472877) (lf 69825364451415) (lf 3277117)) (node (lf 53328528777241) (lf 1859779) (lf 66527500755045) (lf 3506553))) (node (node (node (lf 92919001325703) (lf 123156577386536) (lf 92919001325703) (lf 92919001325703)) (lf 1044931881915957384) (lf 1695823) (lf 137454121795762)) (node (node (lf 99516339626117) (lf 16912449620) (lf 99516339626117) (lf 99516339626117)) (lf 12550824083) (lf 136903762043033) (lf 3293443)) (node (lf 120409073885339) (lf 69823350956063) (lf 140202699579599) (lf 3408201)) (node (lf 106113677910161) (lf 1026932878448541828) (lf 15638257865) (lf 9664364560)))) (node (node (node (node (lf 4630683653) (lf 10201423896) (lf 4630683653) (lf 4630683653)) (lf 99517413531813) (lf 7896134315035445444742) (lf 2056427)) (node (node (lf 918828892453707908) (lf 117659958689846) (lf 918828892453707908) (lf 918828892453707908)) (lf 15906349229) (lf 53331750363153) (lf 17114816731)) (node (node (lf 118207768879251) (lf 139653278580836) (lf 118207768879251) (lf 118207768879251)) (lf 1531963) (lf 53332555767885) (lf 3522841)) (node (lf 86441664369572614550798358) (lf 140200551768223) (lf 1013431976446263456) (lf 3490135))) (node (node (node (lf 4764917767) (lf 136349911810076) (lf 4764917767) (lf 4764917767)) (lf 56628540153895) (lf 8560262142083443769480) (lf 16040911055)) (node (node (lf 1204243) (lf 688195) (lf 1204243) (lf 1204243)) (lf 8781505959783715618958) (lf 14027399313) (lf 1720445434923434078)) (node (lf 7896026202252887867526) (lf 68723839311901) (lf 1135028616763637916) (lf 3162411)) (node (lf 18144022470681) (lf 106115557105825) (lf 1612349146718330950) (lf 3506535))) (node (node (node (lf 13745036271621) (lf 136350046027806) (lf 13745036271621) (lf 13745036271621)) (lf 26940786663461) (lf 6241755205) (lf 130857723298000)) (node (node (lf 15944596496389) (lf 126457259802696) (lf 15944596496389) (lf 15944596496389)) (lf 106114751766673) (lf 122610110881991) (lf 70927023808577)) (node (lf 7969714099905612644488) (lf 139100905971869) (lf 123710025195735) (lf 3440961)) (node (lf 35736342700049) (lf 55531042054213) (lf 66527500754985) (lf 3416479))) (node (node (node (lf 110510650499205) (lf 138549740404776) (lf 110510650499205) (lf 110510650499205)) (lf 1532077) (lf 7449731143) (lf 991285)) (node (node (lf 17044108140563) (lf 126458199326806) (lf 17044108140563) (lf 17044108140563)) (lf 103366241173652) (lf 136903761928345) (lf 3449251)) (node (lf 981886983952621714) (lf 69823216672799) (lf 8265145767599913156766) (lf 3539273)) (node (lf 106113677893785) (lf 47833655336967) (lf 128108608430249) (lf 136349106503696))))) (node (node (node (node (node (lf 1106053) (lf 92369177608216) (lf 1106053) (lf 1106053)) (lf 123705863905425) (lf 98531217785703672605851654) (lf 136904835899561)) (node (node (lf 110511187435657) (lf 117659824472116) (lf 110511187435657) (lf 110511187435657)) (lf 128655344124076) (lf 14966972615) (lf 696373)) (node (node (lf 47830836387863) (lf 125359358771296) (lf 47830836387863) (lf 47830836387863)) (lf 34638307581975) (lf 1117015867454455960) (lf 3211529)) (node (lf 51131384569877) (lf 106115691372703) (lf 12986944728738600452128) (lf 3342667))) (node (node (node (lf 13221568645) (lf 86871887822876) (lf 13221568645) (lf 13221568645)) (lf 125905424130181) (lf 12101532530700077023300) (lf 15906676909)) (node (node (lf 113811198713999) (lf 138550679928886) (lf 113811198713999) (lf 113811198713999)) (lf 7449485359) (lf 15101206735) (lf 139105067180253)) (node (node (lf 118207768879239) (lf 16643981419) (lf 118207768879239) (lf 118207768879239)) (lf 12685107355) (lf 105181121517887267174711324) (lf 3522847)) (node (lf 87421577519247) (lf 1581121) (lf 13134568226422339960868) (lf 3375457))) (node (node (node (lf 10134610055) (lf 100066161770526) (lf 10134610055) (lf 10134610055)) (lf 100616656707719) (lf 1794253) (lf 140203773452495)) (node (node (lf 10403094675) (lf 15302418532) (lf 10403094675) (lf 10403094675)) (lf 35737416572945) (lf 14698569875) (lf 140204578693311)) (node (lf 1261025489527685140) (lf 103916399665309) (lf 53332690034719) (lf 3211569)) (node (lf 35736342749209) (lf 106115624206496) (lf 128108608413863) (lf 3285391))) (node (node (node (lf 40133852274697) (lf 15301640227) (lf 40133852274697) (lf 40133852274697)) (lf 10920940888539839889416) (lf 15906513101) (lf 129757943038128)) (node (node (lf 46731190509573) (lf 14362001492) (lf 46731190509573) (lf 46731190509573)) (lf 12953460881) (lf 999917878962077846) (lf 70926620958785)) (node (lf 32437673631771) (lf 1564735) (lf 123710025162911) (lf 3342661)) (node (lf 88521357631641) (lf 97926681115943859833552900) (lf 66527500509225) (lf 3539327)))) (node (node (node (node (lf 1597575) (lf 13087473688) (lf 1597575) (lf 1597575)) (lf 8265006124671624773776) (lf 127008023060679) (lf 15638012073)) (node (node (lf 86321394720901) (lf 15772057652) (lf 86321394720901) (lf 86321394720901)) (lf 7315365933) (lf 14966972559) (lf 2040040)) (node (node (lf 47832446984211) (lf 138553498501216) (lf 47832446984211) (lf 47832446984211)) (lf 1396149973036613654) (lf 16846151899) (lf 3211543)) (node (lf 103914386137229) (lf 140200686117023) (lf 123710025212121) (lf 3375445))) (node (node (node (lf 13221666949) (lf 13087506460) (lf 13221666949) (lf 13221666949)) (lf 810742502202318980) (lf 114912455614661) (lf 139104127590605)) (node (node (lf 927837191354310790) (lf 117660629778496) (lf 927837191354310790) (lf 927837191354310790)) (lf 16040468655) (lf 14027432137) (lf 139105000063164)) (node (node (lf 118209782145171) (lf 17047576702) (lf 118209782145171) (lf 118209782145171)) (lf 9224227824150620029082) (lf 139103322218701) (lf 3309861)) (node (lf 7010483411371519295630) (lf 11806492703664705601584) (lf 1044961022799544484) (lf 3514795))) (node (node (node (lf 13355901063) (lf 10603888670) (lf 13355901063) (lf 13355901063)) (lf 127005875364007) (lf 1925327) (lf 9372022478413690945710)) (node (node (lf 14161207443) (lf 16644595832) (lf 14161207443) (lf 14161207443)) (lf 11879702697) (lf 1761367) (lf 140204511576254)) (node (lf 88520954929301) (lf 106115557138589) (lf 69825498701903) (lf 3473719)) (node (lf 53330676293663) (lf 1614019) (lf 1071984270166769830) (lf 3375481))) (node (node (node (lf 84122371432583) (lf 13087604776) (lf 84122371432583) (lf 84122371432583)) (lf 792726454291169416) (lf 15906611405) (lf 1859795)) (node (node (lf 99516339626131) (lf 876628) (lf 99516339626131) (lf 99516339626131)) (lf 12148170899) (lf 123709622509721) (lf 3227907)) (node (lf 87421711769747) (lf 35738356211743) (lf 140202699612375) (lf 3293511)) (node (lf 88521357598865) (lf 125907840311429) (lf 128108608659657) (lf 105562780467216)))) (node (node (node (node (lf 1409359877) (lf 123155503644696) (lf 1409359877) (lf 1409359877)) (lf 55528894308389) (lf 118211393151111) (lf 1941739)) (node (node (lf 112710479093893) (lf 13087719478) (lf 112710479093893) (lf 112710479093893)) (lf 12684992677) (lf 53331750412361) (lf 17114833147)) (node (node (lf 84023517546408279781031942) (lf 15772450916) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 100617260679318) (lf 1810525) (lf 3424537)) (node (lf 8117414155484147122316) (lf 105015642808479) (lf 1013431976714764496) (lf 3359063))) (node (node (node (lf 2617319431) (lf 123155772080156) (lf 2617319431) (lf 2617319431)) (lf 30239724216359) (lf 7969930299079227113608) (lf 69826438291535)) (node (node (lf 7674638256168252850316) (lf 138551351017536) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12819226767) (lf 14027432081) (lf 2089087)) (node (lf 118209782145159) (lf 35738221977629) (lf 1135030266232520908) (lf 3457321)) (node (lf 8191210140627843072142) (lf 11806492703664571285536) (lf 61029942616135) (lf 3359079))) (node (node (node (lf 22541666164743) (lf 126454441230366) (lf 22541666164743) (lf 22541666164743)) (lf 1035923583082487942) (lf 5436448837) (lf 16040927409)) (node (node (lf 15944596496403) (lf 117661166649416) (lf 15944596496403) (lf 15944596496403)) (lf 106114751766697) (lf 188022327394326) (lf 70927023841377)) (node (lf 119307280507017) (lf 139101174472861) (lf 52232909938719) (lf 3350935)) (node (lf 35736342732817) (lf 1613893) (lf 57731273498697) (lf 3539321))) (node (node (node (lf 110511187370119) (lf 125355600674856) (lf 110511187370119) (lf 110511187370119)) (lf 1044931881915941000) (lf 5436465223) (lf 1024121)) (node (node (lf 702645114753925252) (lf 17046683732) (lf 702645114753925252) (lf 702645114753925252)) (lf 1482805) (lf 136904298930377) (lf 3326211)) (node (lf 120409073901723) (lf 69823216705591) (lf 122609976598687) (lf 3424585)) (node (lf 123705863954577) (lf 1630279) (lf 15638257833) (lf 123154966773776)))) (node (node (node (node (lf 4630814725) (lf 15771828248) (lf 4630814725) (lf 4630814725)) (lf 95119098552453) (lf 8486430125394151096454) (lf 13429788191944845590572)) (node (node (lf 87420906365063) (lf 123157516910646) (lf 87420906365063) (lf 87420906365063)) (lf 15906218125) (lf 12396576851988690042896) (lf 17114816699)) (node (node (lf 87421443301511) (lf 15772467302) (lf 87421443301511) (lf 87421443301511)) (lf 4228358203) (lf 68725987057749) (lf 3244315)) (node (lf 88521357615255) (lf 7084410014100092207262) (lf 1013430876934635680) (lf 3539287))) (node (node (node (lf 9597689991) (lf 138548935098396) (lf 9597689991) (lf 9597689991)) (lf 56627600613383) (lf 8560262142083443753096) (lf 16040911023)) (node (node (lf 1543675923) (lf 1597524) (lf 1543675923) (lf 1543675923)) (lf 1450033) (lf 15101206673) (lf 1720445434923434046)) (node (lf 1253401) (lf 95509714816837451367415836) (lf 1135030266232406172) (lf 3244331)) (node (lf 18144022470673) (lf 869299194305052832) (lf 1612349146718330918) (lf 3539303))) (node (node (node (lf 22541666164741) (lf 138549069316126) (lf 22541666164741) (lf 22541666164741)) (lf 57727649128487) (lf 7315628109) (lf 130857723297968)) (node (node (lf 29139004497941) (lf 15772221512) (lf 29139004497941) (lf 29139004497941)) (lf 12953460909) (lf 122610110881943) (lf 70927023611969)) (node (lf 972865490711134356) (lf 139100905906333) (lf 140202833862875) (lf 3506497)) (node (lf 53328528744465) (lf 46734143692805) (lf 57731273269289) (lf 3359103))) (node (node (node (lf 92919001325701) (lf 100067638165556) (lf 92919001325701) (lf 92919001325701)) (lf 1925293) (lf 7449862223) (lf 1024101)) (node (node (lf 30238247673875) (lf 15772336214) (lf 30238247673875) (lf 30238247673875)) (lf 99517749035156) (lf 1117015867454570696) (lf 3482023)) (node (lf 1286173) (lf 106115691405495) (lf 9371954918371161129118) (lf 3162443)) (node (lf 123705863938201) (lf 56629748359175) (lf 16712016101) (lf 138548129792016))))) (node (node (node (node (node (lf 1204357) (lf 98966247473176) (lf 1204357) (lf 1204357)) (lf 123708011454617) (lf 98531217821735768159698950) (lf 128108474212521)) (node (node (lf 110512261243017) (lf 123157382692916) (lf 110512261243017) (lf 110512261243017)) (lf 1417261) (lf 16040714439) (lf 2039929)) (node (node (lf 30238247673863) (lf 126458870415456) (lf 30238247673863) (lf 30238247673863)) (lf 170428463505446) (lf 14967087323) (lf 3391763)) (node (lf 85837127537679366701088780) (lf 140200686117047) (lf 12987084341976450695200) (lf 3391821))) (node (node (node (lf 11074117765) (lf 98966515908636) (lf 11074117765) (lf 11074117765)) (lf 99517413499013) (lf 12101532526851584983048) (lf 16980484301)) (node (node (lf 96217938911367) (lf 139650191573046) (lf 96217938911367) (lf 96217938911367)) (lf 7449468967) (lf 123709085573265) (lf 139105067049149)) (node (node (lf 118209782161559) (lf 16644923512) (lf 118209782161559) (lf 118209782161559)) (lf 16845873339) (lf 139103322218715) (lf 3244321)) (node (lf 105014032031895) (lf 35738356162593) (lf 130307766132901) (lf 3408225))) (node (node (node (lf 11208351879) (lf 105563719991326) (lf 11208351879) (lf 11208351879)) (lf 127005875314855) (lf 1925325) (lf 140203773452463)) (node (node (lf 14161191059) (lf 15436636262) (lf 14161191059) (lf 14161191059)) (lf 11215841098488869093392) (lf 981902380672499858) (lf 140203773386943)) (node (lf 1261021641035644936) (lf 139100906021045) (lf 53332690001999) (lf 3359031)) (node (lf 53328528793625) (lf 106115489988768) (lf 1071984270166999238) (lf 3309935))) (node (node (node (lf 40134926016521) (lf 16643981347) (lf 40134926016521) (lf 40134926016521)) (lf 10920940892388331929608) (lf 14832738501) (lf 2056419)) (node (node (lf 83417800140907063963435012) (lf 15033172052) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 7084346957107568115856) (lf 999917328870719638) (lf 3162371)) (node (lf 50029859676187) (lf 35738356244535) (lf 140202833862863) (lf 3162439)) (node (lf 88521357631633) (lf 125907840344261) (lf 13282196222757368004680) (lf 83572547584016)))) (node (node (node (node (lf 1597587) (lf 109961363914776) (lf 1597587) (lf 1597587)) (lf 303139) (lf 118210990497927) (lf 9150634525732254580904)) (node (node (lf 95117487743109) (lf 136351522422836) (lf 95117487743109) (lf 95117487743109)) (lf 11879686309) (lf 16040714383) (lf 2040024)) (node (node (lf 47832447049751) (lf 139653010145376) (lf 47832447049751) (lf 47832447049751)) (lf 1396149973036613654) (lf 14967070875) (lf 3277079)) (node (lf 6936696433977169445004) (lf 105015911309471) (lf 123710025212065) (lf 3391829))) (node (node (node (lf 13221798021) (lf 109961632350236) (lf 13221798021) (lf 13221798021)) (lf 1026915284316102788) (lf 119310502125765) (lf 139104127590573)) (node (node (lf 1187857) (lf 125357211287616) (lf 1187857) (lf 1187857)) (lf 12819226791) (lf 114912724066449) (lf 139104999932092)) (node (node (lf 100615985488007) (lf 138555109113976) (lf 100615985488007) (lf 100615985488007)) (lf 1548349) (lf 123709890863261) (lf 3326245)) (node (lf 8191075032088930599054) (lf 11806492703664705601568) (lf 1062975421309026468) (lf 3539297))) (node (node (node (lf 13356032135) (lf 117658348077086) (lf 13356032135) (lf 13356032135)) (lf 127005875298439) (lf 1794243) (lf 16040960233)) (node (node (lf 14161240211) (lf 16913031292) (lf 14161240211) (lf 14161240211)) (lf 106114751783057) (lf 52232641372183) (lf 140203706269886)) (node (lf 84122774184073) (lf 139101174472885) (lf 53332689936415) (lf 3506487)) (node (lf 18143888220177) (lf 1630403) (lf 1071983720075411622) (lf 3424633))) (node (node (node (lf 92918464454791) (lf 109962437656616) (lf 92918464454791) (lf 92918464454791)) (lf 1044931881915957412) (lf 15906480269) (lf 1859763)) (node (node (lf 99516339658901) (lf 1925204) (lf 99516339658901) (lf 99516339658901)) (lf 12550856883) (lf 136903762043081) (lf 3252619)) (node (lf 102815008792731) (lf 69823350956087) (lf 122610245099679) (lf 3342663)) (node (lf 106113677910169) (lf 918844288368394372) (lf 128108608659625) (lf 13087408144)))) (node (node (node (node (lf 4630585349) (lf 125354526933016) (lf 4630585349) (lf 4630585349)) (lf 55528088969221) (lf 127008023044231) (lf 1958123)) (node (node (lf 112711552966797) (lf 109963377180726) (lf 112711552966797) (lf 112711552966797)) (lf 11611185293) (lf 53331750395977) (lf 16980599003)) (node (node (lf 87421443301523) (lf 136354743648356) (lf 87421443301523) (lf 87421443301523)) (lf 104465886920854) (lf 53332555817045) (lf 3473689)) (node (lf 8117414157133615890572) (lf 140200551833775) (lf 1013431976714764448) (lf 3424599))) (node (node (node (lf 4764803079) (lf 125354795368476) (lf 4764803079) (lf 4764803079)) (lf 56628003282983) (lf 8560226109437932765320) (lf 13503516619794991923246)) (node (node (lf 7674638256168252850312) (lf 139650862661696) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16040583343) (lf 15101206729) (lf 70927023726687)) (node (lf 6715326495144419672198) (lf 68723839311925) (lf 1008927827197264028) (lf 3506473)) (node (lf 8191210140077751713934) (lf 106115691421873) (lf 61029942616103) (lf 3424615))) (node (node (node (lf 40133852209159) (lf 10604077086) (lf 40133852209159) (lf 40133852209159)) (lf 1035927981531652230) (lf 6241787981) (lf 15906709713)) (node (node (lf 46730922074131) (lf 123158724870216) (lf 46730922074131) (lf 46730922074131)) (lf 97318390276241) (lf 1540282755446259734) (lf 70927023841345)) (node (lf 119307817394325) (lf 103915996946589) (lf 69825364418639) (lf 3375425)) (node (lf 53328528777233) (lf 46734412161093) (lf 57731273498665) (lf 3187075))) (node (node (node (lf 110512261111943) (lf 15771959336) (lf 110512261111943) (lf 110512261111943)) (lf 10994736881380318609442) (lf 7449747535) (lf 991333)) (node (node (lf 810733704834072708) (lf 123159664394326) (lf 810733704834072708) (lf 810733704834072708)) (lf 103915996881045) (lf 123709622395033) (lf 3350935)) (node (lf 837756402579759250) (lf 69823216705567) (lf 140202699579551) (lf 3457353)) (node (lf 123708011454623) (lf 47834058006599) (lf 136904835915977) (lf 125353990062096)))) (node (node (node (node (lf 9463472261) (lf 136349643374616) (lf 9463472261) (lf 9463472261)) (lf 125905692598437) (lf 1646665) (lf 13429788191944845393964)) (node (node (lf 113809185431687) (lf 125356540198966) (lf 113809185431687) (lf 113809185431687)) (lf 8707709976289488437388) (lf 123709085573321) (lf 16846119099)) (node (node (lf 100615985504407) (lf 136354877866086) (lf 100615985504407) (lf 100615985504407)) (lf 4094124059) (lf 53332555767837) (lf 3391773)) (node (lf 105014166282391) (lf 9371810785588751548590) (lf 15504023779) (lf 3178845))) (node (node (node (lf 10134560903) (lf 139648446742556) (lf 10134560903) (lf 10134560903)) (lf 100617059377319) (lf 12175328519692063703106) (lf 17114718415)) (node (node (lf 1812127763) (lf 14362894422) (lf 1812127763) (lf 1812127763)) (lf 35737416622121) (lf 8265082710607389065360) (lf 1720445434923302974)) (node (lf 18143619768341) (lf 106115557187765) (lf 1826911) (lf 3260715)) (node (lf 35736342749213) (lf 106115624304816) (lf 1612345848116068390) (lf 3178857))) (node (node (node (lf 40133852209157) (lf 139648580960286) (lf 40133852209157) (lf 40133852209157)) (lf 26940786647049) (lf 100344827939109294114897932) (lf 1071986469257216176)) (node (node (lf 46731190542357) (lf 136352864600136) (lf 46731190542357) (lf 46731190542357)) (lf 11879686289) (lf 999917878962176198) (lf 70926889590881)) (node (lf 972861642219094152) (lf 7084401006900703232156) (lf 123710025195679) (lf 3522881)) (node (lf 53330676293657) (lf 55530236715013) (lf 66527500738633) (lf 3383707))) (node (node (node (lf 110511187370117) (lf 13087703092) (lf 110511187370117) (lf 110511187370117)) (lf 1532079) (lf 14027448519) (lf 1024085)) (node (node (lf 47830433718291) (lf 136353804124246) (lf 47830433718291) (lf 47830433718291)) (lf 846776247694688404) (lf 1008925627905540248) (lf 3514795)) (node (lf 33537051025429) (lf 106115691405471) (lf 1843297) (lf 3244363)) (node (lf 123705863938193) (lf 56630687948871) (lf 15638241481) (lf 139647641436176))))) (node (node (node (node (node (lf 1597573) (lf 100065759117336) (lf 1597573) (lf 1597573)) (lf 123708011454609) (lf 118211393167559) (lf 16712016073)) (node (node (lf 7379454313395251101828) (lf 125356405981236) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 3288703013) (lf 13893165199) (lf 206716776947816)) (node (node (lf 47830433718279) (lf 15772418144) (lf 47830433718279) (lf 47830433718279)) (lf 170428463505430) (lf 14832853147) (lf 3178773)) (node (lf 85837127663781805736280084) (lf 106115691307167) (lf 12987084341976450596896) (lf 3178833))) (node (node (node (lf 13221601413) (lf 100066027552796) (lf 13221601413) (lf 13221601413)) (lf 125906229502117) (lf 12101532530700077023240) (lf 16980484269)) (node (node (lf 113810124955783) (lf 13087801408) (lf 113810124955783) (lf 113810124955783)) (lf 11879702695) (lf 14027448465) (lf 139104127525053)) (node (node (lf 100615985488019) (lf 16912449643) (lf 100615985488019) (lf 100615985488019)) (lf 12819325083) (lf 123709890977949) (lf 3178789)) (node (lf 105014031999119) (lf 70922862567473) (lf 1062977070778040516) (lf 3440993))) (node (node (node (lf 13355835527) (lf 13087522846) (lf 13355835527) (lf 13355835527)) (lf 127004935774343) (lf 1695939) (lf 131407143362735)) (node (node (lf 10403111059) (lf 1925315) (lf 10403111059) (lf 10403111059)) (lf 11215908654132681342992) (lf 6241820693) (lf 140204511707358)) (node (lf 1261025489527685128) (lf 139100906021021) (lf 69825498701911) (lf 3408183)) (node (lf 35736342749201) (lf 565315) (lf 1071984270166999206) (lf 3482023))) (node (node (node (lf 40134926082057) (lf 98967321215016) (lf 40134926082057) (lf 40134926082057)) (lf 10920940892388331913224) (lf 15906480325) (lf 2056403)) (node (node (lf 83418980840616371454885892) (lf 15301640276) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12282405043) (lf 123709622509769) (lf 3187075)) (node (lf 32437673615379) (lf 69823350956091) (lf 123710025097375) (lf 3211591)) (node (lf 106113677910173) (lf 112713432342661) (lf 15638257893) (lf 85771570872336)))) (node (node (node (node (lf 106662426886276) (lf 10201235480) (lf 106662426886276) (lf 106662426886276)) (lf 319523) (lf 127007083520135) (lf 893035)) (node (node (lf 95118293082253) (lf 138550545711156) (lf 95118293082253) (lf 95118293082253)) (lf 12685025453) (lf 8781650092566125265038) (lf 16712007896)) (node (node (lf 47832446984199) (lf 126459138850916) (lf 47832446984199) (lf 47832446984199)) (lf 104465887019174) (lf 14698569883) (lf 3375385)) (node (lf 8117288054694580748428) (lf 140200551866551) (lf 123710025179345) (lf 3424597))) (node (node (node (lf 1105927) (lf 10469670940) (lf 1105927) (lf 1105927)) (lf 1026919682631049348) (lf 119311039013061) (lf 9298226494919463764140)) (node (node (lf 6493974569610265067656) (lf 15772155968) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11745419407) (lf 15101206733) (lf 1139548160517701820)) (node (node (lf 118208171532423) (lf 139654620758136) (lf 118208171532423) (lf 118208171532423)) (lf 35738222026805) (lf 139103322218653) (lf 3375401)) (node (lf 8191210140627843104918) (lf 96718788228421268288176160) (lf 1062977070777794724) (lf 3391845))) (node (node (node (lf 7305658333200028598407) (lf 123155906297886) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 819750800968704134) (lf 1925339) (lf 16040960177)) (node (node (lf 7748434236364146507923) (lf 17047249022) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12953460911) (lf 188022797295686) (lf 1148555359906676926)) (node (lf 119307280507029) (lf 106115557073053) (lf 69825498701855) (lf 3522871)) (node (lf 35736342732825) (lf 1728707) (lf 1908841) (lf 3449251))) (node (node (node (lf 110510650499207) (lf 11274977320) (lf 110510650499207) (lf 110510650499207)) (lf 1044928033423917192) (lf 8707854109071898083468) (lf 1728691)) (node (node (lf 99516071190661) (lf 16643981396) (lf 99516071190661) (lf 99516071190661)) (lf 12282388627) (lf 119311441666201) (lf 3260675)) (node (lf 120407194837147) (lf 69823350956079) (lf 140202699612319) (lf 3375433)) (node (lf 123705863954585) (lf 1026930679425286276) (lf 16712016103) (lf 109960827043856)))) (node (node (node (node (lf 2483200005) (lf 126454038577176) (lf 2483200005) (lf 2483200005)) (lf 88255274414894044026257412) (lf 8486466157489772093634) (lf 1925347)) (node (node (lf 918828891648401540) (lf 12214501430) (lf 918828891648401540) (lf 918828891648401540)) (lf 15906218149) (lf 53331750395921) (lf 16980598971)) (node (node (lf 100615582834835) (lf 138553766936676) (lf 100615582834835) (lf 100615582834835)) (lf 855784546461073558) (lf 53332555816989) (lf 3490073)) (node (lf 1302559) (lf 140200551833759) (lf 1013431976714698912) (lf 3473751))) (node (node (node (lf 2617434119) (lf 10469859356) (lf 2617434119) (lf 2617434119)) (lf 30239321546759) (lf 8560262138234951729288) (lf 17114718439)) (node (node (lf 7674638256168252833928) (lf 13422362691) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040452239) (lf 123709085524113) (lf 69826438225983)) (node (lf 7895918115861830975622) (lf 35738221912093) (lf 1135030266232520860) (lf 3522857)) (node (lf 1318945) (lf 106115691421857) (lf 61029808136231) (lf 3457383))) (node (node (node (lf 40134925950983) (lf 15771877406) (lf 40134925950983) (lf 40134925950983)) (lf 1384489) (lf 5436448781) (lf 15906709681)) (node (node (lf 46731190509587) (lf 125357748158536) (lf 46731190509587) (lf 46731190509587)) (lf 11879686313) (lf 122610110882003) (lf 70927023808609)) (node (lf 720660063086346376) (lf 139100905971885) (lf 69825364418591) (lf 3408193)) (node (lf 53330676293661) (lf 55530505183301) (lf 66527500755017) (lf 3219847))) (node (node (node (lf 84122371432581) (lf 136350717116456) (lf 84122371432581) (lf 84122371432581)) (lf 1433773) (lf 6375989319) (lf 991317)) (node (node (lf 1237015) (lf 125358687682646) (lf 1237015) (lf 1237015)) (lf 103366241173668) (lf 136904298930329) (lf 3416479)) (node (lf 981886983818403986) (lf 69823216672815) (lf 140202699514015) (lf 3490121)) (node (lf 88521223381137) (lf 56630687899719) (lf 136904835915945) (lf 15771762704)))) (node (node (node (node (lf 10000343173) (lf 138548666662936) (lf 10000343173) (lf 10000343173)) (lf 99517145063557) (lf 44535120453641) (lf 16980484325)) (node (node (lf 96217938927759) (lf 15772074038) (lf 96217938927759) (lf 96217938927759)) (lf 3288719399) (lf 14027448521) (lf 9372081034554964132026)) (node (node (lf 118208171548823) (lf 138553901154406) (lf 118208171548823) (lf 118208171548823)) (lf 12819341499) (lf 53332555702301) (lf 3440925)) (node (lf 122606352326807) (lf 9371810785588751483038) (lf 1053968771944571074) (lf 3277149))) (node (node (node (lf 11208302727) (lf 92369580261406) (lf 11208302727) (lf 11208302727)) (lf 96218610196615) (lf 1695949) (lf 17114718383)) (node (node (lf 1234000593027235859) (lf 15033983072) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 26941189333009) (lf 14698602707) (lf 14093889002892771967038)) (node (lf 13745439023113) (lf 106115557187741) (lf 53332690034775) (lf 3309867)) (node (lf 53328528793629) (lf 106115624304800) (lf 13208364209916567142438) (lf 3178861))) (node (node (node (lf 40134925950981) (lf 13422362659) (lf 40134925950981) (lf 40134925950981)) (lf 10920688686960707141640) (lf 14027432133) (lf 130857723101360)) (node (node (lf 46730922074117) (lf 138551887888456) (lf 46730922074117) (lf 46730922074117)) (lf 12953460905) (lf 999917878962176150) (lf 70926889590849)) (node (lf 972865490711134344) (lf 9298023808194401632412) (lf 123710025162959) (lf 3547567)) (node (lf 53330676293649) (lf 55531042021381) (lf 66527500738601) (lf 3441023))) (node (node (node (lf 110512261111941) (lf 109963242962996) (lf 110512261111941) (lf 110512261111941)) (lf 1925295) (lf 14966989007) (lf 827477)) (node (node (lf 17044108140551) (lf 138552827412566) (lf 17044108140551) (lf 17044108140551)) (lf 103366241058964) (lf 1117015867454570648) (lf 3547567)) (node (lf 33537319477269) (lf 140200686117051) (lf 53332690051153) (lf 3260747)) (node (lf 123708011454621) (lf 56630687883271) (lf 15638241449) (lf 85772107743256))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x24ce0de836b0759 0x1e9a49ac3f7099d 0xd5417f49378f9e 0xc4249cc0f1044a) (w 0x87c17f493b85ce 0xa540c6493d81e2 0xe24141493f8526 0x1f643d7437f86fe)) (q (w 0x1c043c984d48f5f 0x15244a0c1470e1e 0x25162a484d49287 0x1e4a4a3c57109b9) (w 0x1edc2de49498fba 0x135437dc7970df6 0x252e1fb85db0472 0x1c3c4a6c7dd0e89))) (q (q (w 0x50c4a8c307129f 0x14c02d800092a7 0x255e084814292ab 0x63c0ca832302f1) (w 0x256e4a4870e92b3 0x1f7c35e495d89a2 0xc1a4afc7950df2 0x1a4c3544961821a)) (q (w 0x25963ee87da92c7 0x259e0b580eb0319 0x13424b4c10d09a5 0x4342ab896b92be) (w 0x157c20384e292db 0x2516081894492df 0x223e447861f110d 0x25c6478861f11cd)))) (q (q (q (w 0x23c44b9c34d0d55 0x7bc0af49759152 0xdf41c3828292ef 0x25e60f6815e86fb) (w 0x23bc4bdc4f911a1 0x13dc46a497d901e 0x13d446e497f89f2 0x204a4bfc97f1212)) (q (w 0x25fc40e880d09e6 0x1c763ec871c9303 0x22c24c1c6930d59 0x2616484885903ea) (w 0x260a4b1c61f12c5 0x1f743d14987869a 0x161c4c5c7db1313 0x263e36c86bc931b))) (q (q (w 0x264647284f511a1 0x264e3db87c70f2d 0x1e324cac3970621 0x180440e49978fb2) (w 0x1e4a4ccc80d102a 0x266e2c189899312 0x1ea24cec989099d 0x267e3ad87a98f56)) (q (w 0x137a4d0c40b09c1 0x1bf43f049a38ac6 0x269e34986aa934b 0x86411089130505) (w 0x26ae20684e29353 0x1d524d6c36d0d79 0x1c2c08849af8fba 0x1c2e4a687548223))))) (q (q (q (q (w 0x181c34849b1860a 0x26d616982829367 0x26de43f84f91119 0x26e6476837f11e5) (w 0xc124ddc2df0789 0x12d42cd49bd8e8a 0x25604a8190937f 0x1aaa4e0c61f0d61)) (q (w 0x1e843c049c38cd2 0x271613a843d0e7e 0x23724e3c63f0505 0x90c18949c98d1a) (w 0x273617582f89397 0x3a4e7c2df0779 0x86417f49d1881a 0x27561a686ac93a7))) (q (q (w 0x1c7c37c878f0991 0xf0a0c2c51d030a 0xc5237cc1ed0716 0x90c027471f8486) (w 0x275e1ac86ac8f1f 0x22024ecc6970505 0xa0a4edc82f01da 0x232c00749dd851a)) (q (w 0x277e31286b09197 0xd6417c49e18a62 0x279611e831493c7 0x1f6a4f3c38f0505) (w 0xf344e847db935e 0x239410288a8935f 0x27a616f827293a3 0x1f363ac87cf0f99)))) (q (q (q (w 0x138a4d5c5591355 0x1f743d949eb8ac6 0x27be30f865893db 0x164a4f8c66f0625) (w 0x1cfc13a49f38a56 0x27d629789d68e7f 0x120c282846508a1 0x13424fbc5990b36)) (q (w 0x1e8c4fcc7010f26 0x211e423800e93f7 0x9c24f1c2e713c5 0xf124fec60b05be) (w 0xeb24ffc1f906a6 0x20c0ac4a018e16 0x280e1b6830482b3 0x28061b68a010609))) (q (q (w 0x281639887cf0eb1 0x2002503c69d0ce1 0x1e642674a098396 0x151c182874d0dfa) (w 0x1f3c3ca46fd86da 0x133c505c7df0f2b 0x283e1b883b0941b 0x1f3c3b94a118396)) (q (w 0x109c509c7a70ee7 0x1b1a50bc587142b 0x1f3c3a44a198d26 0x1af43a4c3050fbe) (w 0x28763e486ea9437 0x1cc250fc3570505 0xd1450f4a218f9e 0x450e877c943f)))))) (q (q (q (q (q (w 0xb9c17d4a1d887a 0x28962a384ce9447 0x289e0b785290a21 0xec2514c62b0b4d) (w 0x2440584a2b86da 0xd1c1ad8282945b 0x28c64c586bc945f 0x28ce1b8854f0b0e)) (q (w 0x6cc0d683270739 0x1bce37a86f2873b 0xbe41c682930505 0x1bd6173893b05f6) (w 0x1e6251ac2ed0ce1 0x28de3a687998f56 0xa0a4e6c0eb1399 0x3c44f14a3985da))) (q (q (w 0x28f634a86709477 0x1a2a51fc683101d 0xdec1df45c38b86 0x16144cf83ac9483) (w 0x26764ce8584933f 0x196c23e862908a1 0x1612521c3cd0cc2 0x136434449899312)) (q (w 0x291e34d8282948b 0x250a524ca370611 0x1eac3bb49438206 0x1c6637f87188eef) (w 0x1622525c0dd1049 0x1bac0004a4d8922 0x1c044de4a4f8dda 0xab415383bc937b)))) (q (q (q (w 0x294e2f0842494a3 0x51a0d7c16d035d 0x12fc5034a5580c2 0x294e0338a5294af) (w 0xfba52cc2bb0761 0xb9c17b43ef805a 0x1cc649b873094b7 0x1d3a39bc6ff0e6d)) (q (w 0x1d3e18286ff8dfe 0x235a49bc2410505 0x296a1efc3df07b6 0x284c2c44a5d844e) (w 0x1cee39d827494bf 0x10f2530c0670849 0xcf4141477d8efa 0xd541a1828294c7))) (q (q (w 0x299e33f891694cb 0x16a2534c67f1231 0x19fc4564a6b8c3e 0x29be01482f894db) (w 0x1dd2538c29305f1 0x38452547758f8e 0x29ce047829c9497 0x29d638087451405)) (q (w 0x29de0ee85870f46 0x1bde37b878d0991 0x16a23c6c7590761 0x4041854a798c5a) (w 0x7740e8882894f7 0x29f64a781469053 0x253fc9970e21 0x29ea372c6e70dca))))) (q (q (q (q (w 0x292426946e786f2 0x1cce3e387329503 0x256c2694a838e2a 0x2a1e0848957150b) (w 0x291a544c51d0b09 0x4140a34a478c32 0x1bac4aa80011517 0x7144a146eb8dda)) (q (w 0x1c4e3e787128ddb 0x25560a189438eb2 0x2892546c36b0615 0x1b224c4c5471312) (w 0x1a0c4414a8f8d26 0x2a4e1b1830a9523 0x161254ac1031085 0x19c0a341838306))) (q (q (w 0x2a6633d88e6952f 0xc2254dc0b50fe1 0x404380c7010e8a 0x2a7e04780b2953b) (w 0x20fa550c2dd0165 0x1cba551c84900ce 0x1d163a287dd8fba 0x2ba4b6c37912d9)) (q (w 0xb0c1d94aa5855e 0xc3451b84d2954f 0x298e1a48a629553 0x1312555c29306bd) (w 0x13dc3444aad8196 0x25564aa83b2955f 0x2ac62ab83710d79 0x2aa2559c11d0621)))) (q (q (q (w 0x2ade1bc8ab5821a 0x2ae60808a7d14f5 0x52255dc2af0155 0x19c1324abd9506) (w 0x231c5568670957f 0x231e30c844f0c2e 0xf0c1df82cd14c5 0x2b0606080f2955b)) (q (w 0x1a32561c5fb0d15 0xa3417b4ac589d2 0x2b1e14886ab0cd2 0x2d2564c2cf0785) (w 0x5944e24acb813e 0x1f3c3ef416382c6 0x1c5c4d286bc82cb 0x26962f7868a8f9f))) (q (q (w 0x2b3613b8279073d 0x2b3e0028003026d 0x1372568c6450505 0x29bc52d4ad38abe) (w 0x156426e4a6f85ce 0x13042704ad5897e 0x256296809495af 0xbfa56cc12b1195)) (q (w 0x1b2a56dc3c5051a 0x1e4a56ec3850ac2 0x1843f747938fba 0x24a453147ef80ce) (w 0x40c4254adf869a 0xcfc1a7828295c3 0xd3e2b486ca867f 0xf12571c2db0505))))))) (q (q (q (q (q (q (w 0x18043474ae585b6 0xbda573c4f30d1f 0x2ba613c82e9045a 0x2bae025804d0625) (w 0x296c06080291195 0x10ea576c2e705f2 0x13cc4d94aef896a 0x2bce2ce85c695e3)) (q (w 0x27c418882ad04a5 0x141c0bb4af58cde 0x2be601f815e95ef 0x3bc0b0802105f5) (w 0xc363a5830c95f7 0xf0c1e28381067d 0xa0c19f8a4095fb 0x290657e82db059e))) (q (q (w 0x2b9257fc2cf14c5 0x4341864ae58692 0x12a42cd430d86f2 0x181c46d4b018a56) (w 0x5960b287b49607 0xdf23dac5fb1139 0x2c161df83c505b6 0x16623dbc7c70f6d)) (q (w 0x158c2cc47c78946 0x128c2af8598960f 0x1ece3ee87b29613 0x94a3eec60711a1) (w 0xc3c18882a70242 0x1b242e0830e9617 0x3dc1894b0d870a 0x7c0ad4b0f8462)))) (q (q (q (w 0xc7c5554b1182be 0xbfa555c2fb05f2 0xa9c1e14b1381da 0xd24531837d162b) (w 0xf1416c837c962f 0x27c15c4b19877e 0x2c5c1be82cd0573 0x2c5e58c834914c6)) (q (w 0x2b8a58dc66905f1 0xefc1e2837b0702 0x2c76125830e95c7 0xcaa58fc37b0505) (w 0x282c268416d82da 0x2c861c2830e9417 0x2c8e00f802105fd 0x19cc592c67711e1))) (q (q (w 0x2ca630f86aa964f 0x2772595c4eb02bd 0xd2456d49dd8552 0xbfc17489dc95b7) (w 0x1b22596c3c505f2 0x2b22597c5cd0cca 0x19b417b4b3186fe 0x2cd631b86c69667)) (q (w 0x1b2259bc66d05f5 0x118c2cd4b398556 0x17f425a86609677 0x1bce3798000967b) (w 0x197a59fc55909c5 0xb3c1e18b41856a 0x16742f385c89687 0xe0458a830e968b))))) (q (q (q (q (w 0x2d2601f8312968f 0x298a5a5c24d0625 0x2d361e283c30702 0x6ca5a7c3f71551) (w 0x26c05a4b51813e 0x2d5618f839e96a7 0xd7a4f3c39513cd 0x8a417d435f84fa)) (q (w 0x2d66158830e96af 0x2d6e34983950d92 0xb9c49d82ad0625 0x2d7e34b828316bb) (w 0x2d5649d8b5d16a9 0x1d72538ca7105f5 0xabc0d9475d8ebe 0xc525b0c393062a))) (q (q (w 0x279c49d4b63854e 0x2d9e25d80b696cb 0x2ac25b4c3f70b79 0x1b54505c5571416) (w 0x2d7437a8b5496d7 0x1ac25b6c2e705f2 0xe1449d4b6f852e 0x123e050848e96e3)) (q (w 0x2dce1738b5b143d 0x10e25baca470d91 0x2ba5bbc4b50be2 0xf0a5bcc03f008a) (w 0x20525bdc1f506fa 0xc0794b7d8cfe 0x1241874b7f8012 0xa0c1c08ac89703)))) (q (q (q (w 0xa0a564c3510682 0xd825c1c3510682 0x2a3a5c2c27704fa 0x1b225c3cb830556) (w 0x16742e24b898cd2 0xe045b183c29717 0x1c8e3af872296c7 0xec23afc40f16ed)) (q (w 0x18fc5234b778f9a 0x26525c6c6cd0d96 0x2e461738b8f823a 0x2bfe5a68aff15c5) (w 0x1b2a5a6c6650b59 0x2e4e52382830722 0x2cb433486130d55 0x2cb61a683bf05f2))) (q (q (w 0x9601282950459 0x1a7a55dc0451575 0x1854325469f8c32 0x105e1e684168c97) (w 0x167a20dc3cd0835 0xf3420c459f87a2 0x13161e784c48833 0xfb21f8c3cb07e1)) (q (w 0x139c4b743ed8796 0x18be309862e92df 0x18721f7c3cb07dd 0x183c30d461d8c1e) (w 0xf8e1e383e28c37 0x1012200c3c90801 0xf2420144058792 0xf1e1e383e08807)))))) (q (q (q (q (q (w 0x85a1f0c6110c69 0x174c5b4420d841a 0x18460868a8c842f 0x27da31ac357158d) (w 0x9ec52149f78796 0x2a360f88b189487 0x28ca53bc6db14ed 0x7c458b4a338db6)) (q (w 0x1bd65ae86f4958f 0x2378c6f10001 0x1bbc00046e98dd2 0x2fe38280be8003) (w 0x9d2377c73904e9 0x1dec21e42758e7a 0x1ce63bf843c8e0b 0x10f239ec7810879))) (q (q (w 0x1e1422e443d8f06 0x2fe3ec80be88bb 0x1c5a22ec7d908b9 0x1eac39047178f56) (w 0x1d963ea87648e43 0x1c12377c7d50ddd 0x1f5c37447058faa 0x1ca63e487288dd3)) (q (w 0x23b4c7c90ed1 0x1f0c13a40018f86 0x1ce63e1873884eb 0x1daa3b0c7a10ec1) (w 0x1e843c4476b8f42 0x1bc63d086f08ef7 0x1cb239ec7a10e79 0x111c007472d8ea6)))) (q (q (q (w 0xf3e1e7800e888f 0x3a1e5c3cb001d 0xf4400743cd879a 0x1106220800e87a3) (w 0x3a226c44d001d 0x230c007475390d6 0x1e0645d800e8eff 0x3a3c1c8a7001d)) (q (w 0x233c0074785919a 0x1e8645e800e8f13 0x3a3d5c893001d 0x202c00747c3918a) (w 0x1f5645f800e8f93 0x3a3ebc87d001d 0x20ac00747d98fda 0x360068450801f))) (q (q (w 0x1142003c00708a1 0x1b54558400b8016 0x1fb60e58a3288a3 0x1d7a405c3b5170d) (w 0x84116475f80e6 0x232a415c2fb14e2 0x2494003800b001a 0x12d41f4843a90d7)) (q (w 0x45c465487d8bfa 0xdac4b048938242 0x22ee37f8306914f 0x1b444b648bd8fc6) (w 0x156c2b2800a8da3 0x230e4f38310917f 0x10e2462c7cd0759 0x239a466c4b50c16))))) (q (q (q (q (w 0x28ce33b88cf8cea 0x286436582b50735 0x87c17d4b178d26 0x17744684b1985ce) (w 0x19d448b4b6991ce 0xe241e14b878ce6 0x202e5c1880b172b 0xefc16682d9163d)) (q (w 0xe041e14b1f878a 0x2c7c5c182cd172f 0x202e40583be963f 0x4cc5cccb790625) (w 0xaa415980ae9737 0x2e7e01482f6973b 0xa0c574cae905d2 0xf141df86350552))) (q (q (w 0x940ca4ba1965a 0x29fc2644ba385fe 0x3745d2c14914ff 0x297c2144ba78a3a) (w 0x1ab414889d894bf 0x1a4c36549d98d62 0x2e861a68ba09753 0xbe401482970459)) (q (w 0x1ac4356866905ee 0xba457482f89757 0xb641668282975b 0xb6607d8a4e859b) (w 0x1af25d7c3791095 0x3ac3c04bb18a82 0x2ed633384e09767 0x16ea5dbc0d90291)))) (q (q (q (w 0x150c2c24bb98472 0x2eee174816c8a87 0x2ef60a3830304c9 0x1a542b684bf144d) (w 0x130409480ce944f 0x5ae075816b05d6 0x2ef639b87191779 0x2efe42881f10fe9)) (q (w 0x44e08980010e19 0x37c06a81050de5 0x50a386c149028e 0x1bca5e0c0fb01aa) (w 0x1c345e1c05b00a6 0x262c2c2470d9782 0x14542a08bb11783 0x2f1e07d8306978b))) (q (q (w 0x99410a82370de6 0x2f0e5e38bc304ce 0xb9c09883830621 0x2f2e2a085849793) (w 0x14542a14bcd8a2a 0x35407c81428a87 0x2f462b5886a979f 0x1d425e9c6970d59)) (q (w 0x1c2213ac33b04ea 0x39c08280018002 0x51c1338bc7002e 0x1c6437f8bbd0292) (w 0x145c5e5433b8e6e 0x1d46146822c8e13 0x2f0a5dec2390b79 0x21aa5e1c6ff0e6e)))))))) (q (q (q (q (q (q (q (w 0x1bc25e5c5730ada 0x343c14bd581a6 0x2da3c1c0070016 0x2d4a03cc08b00f2) (w 0xe2c1e04b5380de 0x26c04780ae97af 0x22b45e4889c97b3 0xdd61ba86bc97b7)) (q (w 0x2f7602980ff028d 0x296a16cc10505b1 0x1c8c0cc4bdf8422 0x259435e47238fc6) (w 0x2f8e2b984e297c3 0x1e603c8b531195 0x2d4e094812f1195 0x1aea56cc13315b1))) (q (q (w 0x1afa5f2c2a10546 0x197a150c2a10546 0x1bbc3a04be78c62 0x1c143c34be9858e) (w 0x40442547878936 0x2fb617382f897d7 0x2ea215cc3930571 0xac450f4bef872e)) (q (w 0xd245c64bf18c2a 0x126a5f9c385077a 0x7c45eb449b8ef6 0x600080e68ef7) (w 0x522073c0390b79 0x2fa5ebc05b01be 0x1ba406a816701f2 0x2fe1638be90e86)))) (q (q (q (w 0x59e23b847b0b71 0x1d8c0a48067078d 0x1bca000c6f30002 0x8540a481470176) (w 0xd2c41d425d84ba 0xd345f642c7869a 0x39e01b80e6878f 0x1df223bc7190fa5)) (q (w 0x3e4374447b8926 0x296a07ccbdd028e 0x34c2914743869a 0x1ce4527879f01aa) (w 0x19a435647398efa 0x2fa61a6879f85fa 0x19725fac4770d0d 0x102c2e24bf78972))) (q (q (w 0x2fee19683ac97f3 0x152c2c384750d71 0x2ffe01683ca97fb 0x2a2a600c0670291) (w 0x5c1314a8b80a6 0x34005877e9807 0x18dc3674c05800e 0x85402d8266980f)) (q (w 0x302e3bb87d09813 0x1a1a606c6370b95 0x1f3637183b30f9a 0x1e0a607c131062d) (w 0x4041844783915e 0x304e31e8a189823 0x30561ab8627134d 0x287260bc00d0799))))) (q (q (q (q (w 0x2f5c2a18bdd179e 0x3066003877e943b 0x1cfa0b6c69702d9 0x171a60dc2bd0582) (w 0x2e3260ec63b0496 0x2fce1c28bf305b6 0x34003800b0f41 0xe041de4c1f91f6)) (q (w 0x161c50984289843 0x2f865f087549427 0x171203cc1e500f1 0x992611c4e50cd6) (w 0xda4502c3b1140a 0x262c4d64c258466 0x309e33d89149317 0x1a4c60a89e70d95))) (q (q (w 0x30ae3ae83ac9853 0x2454616c67f11dd 0x285650a8588985f 0xd9c1b783370e7d) (w 0x30ba618c3b10766 0x2f841d64c2f9466 0x1e741b385230662 0x98a5f0c705138a)) (q (w 0xdc39c4c338462 0x51c0a48c0904ca 0x30c43ac87131442 0x1c1439e879d0a46) (w 0x1af201bc0670bc2 0xeb2291c9c506ce 0x1baa382c7130eb2 0x1bfc38c877d178e)))) (q (q (q (w 0x297c3d683dd07ae 0x1bae03385e10b12 0x2f843f187190e19 0xb0415e8523087a) (w 0x1e764a181488e73 0x1afa5f0c9650d7d 0x21aa3edc3b10fb6 0x1aba604c5310a52)) (q (w 0x25341834c318d2e 0x30de1bf8b8c986b 0x2dd23d9c7b304c9 0x30e616d82cf06fe) (w 0x2ee43b48a8b0809 0x1adc3be871913da 0x1bac1eb87ad0f46 0x178450a8a5f0b12))) (q (q (w 0x1bae2a0854b00ce 0xc2a50ac23904c5 0x37c5d24a7d94fa 0x30f61b9873e9877) (w 0x30fe17181f10781 0x17545dc84790b79 0x1bfc6084c418472 0x2a743874c438f76)) (q (w 0x31160a38239153b 0x1002623c40709b9 0x1c3462085bd0eda 0x1eb43d1871913da) (w 0x253c3734c498472 0xac414146e7828e 0x199434b85c90b8a 0x312e35886ad0c4e)))))) (q (q (q (q (q (w 0x2a2a373c1010dcd 0x31263d68c490e32 0x313624f84ab10d5 0x85418286f11879) (w 0x1cdc1328263057e 0x278443542bf8dfe 0x313e33f88d0987b 0x29941aa83951719)) (q (w 0x314e33f88d698a3 0x315603388d100ce 0x1af262bc6970d55 0xad45c94bc19782) (w 0x316660a8ba91432 0x1c344a7c94f178d 0x316e3be843d149e 0x94a627cc4f11ad))) (q (q (w 0x24ec187863f0266 0x23ca62ec2e70d9a 0x23c262fc84b0a9e 0x1d645fd4c618cf6) (w 0x51c3c0871314de 0x2fee07b81330256 0x2db45aa8ae9073d 0x2fec574c93b16ba)) (q (w 0x2f7c1314c6386e2 0x1c54079873318a2 0x94c0a480090006 0x29c418980d10462) (w 0xe544f386e117f6 0x30a462e88f106c6 0x23b417382570276 0x318a5efc68b0bde)))) (q (q (q (w 0x212c5ef88f30db6 0x8b25efc25711da 0x2f7a628ca5b14de 0x245a5efc5e10cfe) (w 0x1e741d84c5d8cfa 0x244c6148c5c8f3b 0x3dc3e7814698c7 0x153c1b88ae90f9f)) (q (w 0x239c63189190db6 0x95c5ef891310a2 0x8441968a5a95d3 0x1ccc3ac8263075a) (w 0x3440a487150e26 0x23b42f086db0dea 0xd8c4ca88e711e6 0xb9c18982311276))) (q (q (w 0x318e541826297bf 0x319606882110292 0xa0c50f86270d55 0x4c433f8bde98cf) (w 0x1dfc26084e498d3 0x176c487824d0b86 0x296c537821104c6 0x1ccc3ac83ad065a)) (q (w 0x3440a487150e26 0x244c48c86f50db6 0x26541b1823118d2 0x2ba4098893b0626) (w 0x1dcc2124ae985ce 0x28743b387a7080a 0x3e65ee8bd701f2 0xec431882bb0cc1))))) (q (q (q (q (w 0x1c4c4b287590d7e 0x16c42f780f90e1e 0x284c24a84930922 0x293a07cc6db0a9e) (w 0x1d9e5ee8bcf17ae 0x287644e867f112d 0x30bc62a8c4f15d2 0x2f761188c6495d3)) (q (w 0x2ba4632ca6d1151 0x24ec26d868c95d3 0x1b0c3384c6986c6 0x135c26d859f1276) (w 0xb9c345868d0bde 0x2d545668c508d87 0x31a45fd8b559276 0x2fee47686c31152))) (q (q (w 0x1b6c5fd813117bd 0x22a447686c311e6 0x135c3384bdf84ae 0x1b0c34686190c2e) (w 0x136c5aa46c385ce 0x2fee36182570d1a 0x11d415e84950a45 0x1afc1d88587179a)) (q (w 0x1c4c4b287590f4e 0x34414281490e1e 0x246437a82830db6 0x244c48888631182) (w 0x2d741b1838d0cfe 0x14f45fd81311276 0x2f7c53686c317be 0x2c5ff4bdf989e)))) (q (q (q (w 0x2ba45ef8a1c97f7 0xc1a574cc55185e 0x19942e34bdf86da 0x2ffe2f786370d8e) (w 0x23cc36d854f0d79 0x8c411c88e917fe 0x1c3c4a689650616 0x31a61b58101028e)) (q (w 0x170c36386650b89 0x2ffe2f78bff0c6e 0x3182635c6ff0f75 0x212c47388ed18b2) (w 0x150439e4c6998d2 0x9741314c6d8a96 0x1c6439b8bc31516 0x2f0e15e8c2484bb))) (q (q (w 0x30962a585410ef9 0xf741eb82d91436 0x31be1b68a7d0db6 0x1254214874f0ef1) (w 0x31c6637836d0bc2 0x168c30e828b1401 0xb6412e82150f62 0x31b4612843d0f82)) (q (w 0x17842a5854118e2 0x31bc1b68a7d0db6 0x85636d836d1436 0xb64527894f028d) (w 0x5240c1800084bb 0x1c643d483ad178e 0x1f8c3f0875d0dfe 0x11e42498a168003))))))) (q (q (q (q (q (q (w 0x45d886bf0efa 0xf741eb825d184a 0x61b686db0bc2 0x294c3b789650d75) (w 0x1f143b483e1080a 0xdb436d8c6d184a 0x9642d141838a96 0x1de43b8833b0f5e)) (q (w 0x1bac214851f08b6 0x1b6c5e18183092a 0x8dc00082390bc2 0x1c2413a4183842a) (w 0x1f8418c87a9138a 0x18c431d86bf0506 0xaec33186610c4e 0x1b6c1d683b10512))) (q (q (w 0x161439c803684b3 0x1d6c4b287a91762 0x124c24a82590eaa 0x40c18a130922) (w 0x8e411b88e90bde 0x19ec4788bc3042a 0x31a447986db06da 0x23b447588b90bc2)) (q (w 0xbcc46888e710c2 0x2ba462a88a9185e 0x60e4de872e806f 0x124c24a80df18b5) (w 0xa2e5e28a5f174a 0xc6631c84110b95 0xb641068c63028d 0xf6c61d433b8e52)))) (q (q (q (w 0xa1428d873b0676 0x24645d48b8d122e 0x24441b1836d06ca 0x98a202c8c110c6) (w 0x1c9c106845b8306 0x3ec46088630dca 0x1ce448c4541820a 0x245c249857f18b2)) (q (w 0x145428d85190852 0x37c38a8ba50eea 0x21442a083db17ae 0x29f450281010582) (w 0x244c1798bc3080a 0x101646088631222 0xd8c2a0cab910a1 0x245c48c8ba918b2))) (q (q (w 0x15fe48986e10db6 0xf5453b854b18b5 0x10861b6842107be 0x168e489800b1831) (w 0x168c31c84111845 0x245c513835913c2 0x2e9c41a816b0cfa 0x214407b81050842)) (q (w 0xdb43738bc514fa 0x176c4878bff1232 0x24442bf84050b9e 0x101646b88c110c6) (w 0x11e4210cbe10f45 0x30942498a170b0e 0xf7c1ea825d18b6 0x10442d14479978a))))) (q (q (q (q (w 0x2784625869502d6 0x3e41ac89d710a2 0x20d4289851b122e 0x244c23c8ba70516) (w 0x235c46088631222 0xdb436d8c2f0bde 0x278418c85a281f3 0x19f448b8359144e)) (q (w 0x374428883502d6 0x1c4c0a381490202 0x3e412d83b10eb2 0x2ffc48c86db06da) (w 0x8e411b890f0bde 0x30bc33f84050462 0x2ba462a803714da 0x23cc2ba884a806f))) (q (q (w 0xc661b6836b0517 0x2184475867b0429 0x40414588b911a2 0x212210ac31914fa) (w 0x2142202c8e10aea 0xdb41b589190aea 0x85610a88e688f3 0x15fe2f78a451819)) (q (w 0x1afa2d1c8f311d2 0x1d542e589650c62 0x1254344825909b2 0x23c450984910926) (w 0x19ec2f080010bde 0x23b447588b911d2 0x8dc2d182f311a2 0xc6410782310466)))) (q (q (q (w 0x14f461782150472 0x1b6c2d1400191ce 0x85411882390002 0x2ba462a88a9185e) (w 0x12542c14001806e 0x15fc48742158a32 0x40453e82310472 0x11e448c857510a2)) (q (w 0x161212ccc2f0cfe 0x1c3c3d18149098e 0xc6629e86db14ea 0x161c10a849318b5) (w 0x1d6c38987a917ae 0x3e412d83b10eb2 0x244446088d7121e 0x83c11c82370cfe))) (q (q (w 0x1b6c1b68bc50632 0x4536853d04b2 0x662a8ae9006e 0x175411c87b30b79) (w 0x9945418146806f 0xc3c49d823101ee 0xad453140f985ce 0x7c45468ac7155a)) (q (w 0x83e28d858483e3 0x237c41681e71741 0x85646d851b0a3a 0x8de44b8bf311e5) (w 0x29a433f8bf31139 0x14842c24237846e 0x1e9c478882f04b3 0xef4389834d0696)))))) (q (q (q (q (q (w 0x3e407b82bb028e 0x2f7418940f99276 0xedc3e78a5b17da 0x153c17380f906c6) (w 0x2f9a07ccbc91096 0x14d410486c10966 0xd8c34a818912ca 0xef44ba86b10e1e)) (q (w 0x34414682970292 0xd341e3874318a2 0x153c07c86d311e2 0x23b45e48aff1096) (w 0x95c2be813b112e 0x3e634585cf0746 0xc6616d82cf0505 0x1f3c3998c330625))) (q (q (w 0xef40a483630e2a 0x2fb418c821101a2 0xb9c12b8bad14b6 0xedc1a68c5c876f) (w 0x8ec05f43b79226 0x98c1ef80ad054a 0x2e9410486c104ce 0x144c0c489650e66)) (q (w 0x1c44387871506c6 0xa140a483bd0d62 0x344108828d052e 0xd341e3874318a2) (w 0x153c1db86d3122e 0x2f6c4878aff10a2 0x244443188c1113a 0x8dc07c867f1226)))) (q (q (q (w 0xe8c12b857d0276 0x19c34585ef0b9e 0xe2c5f58a7c817f 0xd2416d83bd06c6) (w 0x23a44798c370472 0x1b1c495420991da 0x19fc10442378c32 0x8da104c68b0bde)) (q (w 0x19c10442378c2a 0xd8c1c585408413 0x30dc1a482db077a 0x82448789190472) (w 0x19c34585ef046e 0x1df428b85828413 0xf741eb825d184a 0x1eb43dd84291882))) (q (q (w 0xa1415f84990ef2 0x3ec08287f1105e 0x29f40f881e706fa 0xf1437383631096) (w 0x23a418c8239077a 0x218447688eb1172 0x160a11bc06711ce 0x1c4c19d87a7184a)) (q (w 0x2e9c0a483df07aa 0x20d4142851d01ba 0x2efc0f3837d0932 0xef41e286e710a2) (w 0x230448783190472 0x19fc489891110c6 0x95c1798bad046e 0x3184473423780ce))))) (q (q (q (q (w 0x97433f8c5c84bb 0x82411bc237069a 0x17bc2e78c4f017e 0x2fe61780010d16) (w 0x10043b68a9d0e19 0x14c6218c410b7a 0x40462282098472 0x238420286c3112a)) (q (w 0x217c45b87dd11b2 0xa162f785cf11ae 0xa9644b86c311e5 0x19fc44e86c31231) (w 0x40462242a5854a 0xdfa15fc8e90516 0x2a740a3433b982a 0x8e42ba88510202))) (q (q (w 0xafc33f890f1232 0x17bc1428067054a 0xa1605f8c2f0d16 0x1ac4152c18901e5) (w 0x29bc5f686270012 0xa0c129850b0d3e 0x2bfc338837b14c6 0xb9c49d8b5d0626)) (q (w 0x236c44a82bf8b3e 0x22721dbc68b0bde 0x3e433f8913057e 0x95c09d83b700ce) (w 0x136c26b868b0bde 0x2a8a07cc6b30d1a 0x95c3f7820903e2 0x82645b88db10be)))) (q (q (q (w 0x2eb40d083190779 0x1b4c46f834d1742 0x1b9c42482150b0a 0x236411c8c490412) (w 0x217c46d88b70fba 0x17bc2e7825711ae 0x3e411b853d185e 0x173c2f780bf050a)) (q (w 0x661780010d16 0x1fc205fc1dd18c9 0x3e6476884b03e2 0x1fa41a582e30789) (w 0xb8c3fb41a19046 0x20d2104c3c5160a 0x8241a582158cfe 0x7140e881b70342))) (q (q (w 0x76c05f80f903b6 0x305a000c001038a 0x63205fc407081a 0x2ca0d0c2fd004a) (w 0x19fc44e420985a2 0xa1633f88f0846f 0x30d215fc3e70875 0x1c4c3c643b786da)) (q (w 0x1bc25c843887bb 0xf7e33f87f480df 0x10c21f3c6170b3d 0x992202c4390046) (w 0x2e7c17c443b8e62 0x131e07b830a88f3 0x426bc4ed1365 0x4cc2714001985e))))))))) (q (q (q (q (q (q (q (q (w 0x13041e744d9881a 0x13b631f86c889b7 0x142e168809f0165 0x150631f83990d91) (w 0x296a2bfcb7318a1 0x2dcc2bf86ab052e 0xdc43ed457f8d26 0x19fc47145838a9e)) (q (w 0x6000859f91ee 0x13f22d1c1011099 0x1876345868d0c0e 0x16e20b3c1670b0d) (w 0x59c360c47508e6 0x1b9e1ca830e82cf 0x1bae05a801d0165 0xc3a2a6c54d0b0d))) (q (q (w 0x15ac26e470d847a 0x17142e185c68e53 0x1cc606381788b87 0x1a3234fc3290d3d) (w 0x110c29b473989e2 0x1ea43e845378a76 0x2d400e80988a77 0x75c544401d8166)) (q (w 0x1da624e85988133 0x2b6c1bf476d8ace 0x1de626286708ee3 0x1aa23c6c4f70d19) (w 0x2404347af8c3e 0x2c440ad815f01ea 0x1ece1c2880a8f63 0x30e23e0cac915c5)))) (q (q (q (w 0x1c04347cf8c6e 0x1f6e25d84af0016 0x269a405c9fb0b09 0x18fc5c183bd0c9e) (w 0x189c358464f951e 0x217e03b8160905b 0x22de09289f109c1 0x1ac0f5811b02bd)) (q (w 0x253e2fd869091af 0x25d6572837f077d 0x26f60ad803d02c1 0x27c617d8a710459) (w 0x16a24fdc08f016d 0x1b1a311c623044e 0x15242c3464d8c9a 0xe4c5594a138396))) (q (q (w 0x289e2ce85a8942f 0x29162f4859d0b4d 0x294e04f82a7015d 0x24ea52fc2b516b1) (w 0x193a53bc2e71702 0x124432f4a838676 0x2a361fb84d49513 0x92c3228b891641)) (q (w 0x2a8e0248252953b 0xc3c06080490ea5 0x17a434547538622 0x2ace303868a8bd3) (w 0x1b343658a5f148d 0x25242694ab993ce 0x2b2615586cc958f 0x198a56dc2a704a5))))) (q (q (q (q (w 0x59435d4ae3896a 0x2ba61038b1e82cb 0x2d5a58fc35514b9 0x4242694b5981e2) (w 0x2e260e88ba69703 0x74428e8a7f0285 0x13f43464a7f81ba 0x36e06d8142973f)) (q (w 0x13225d3c1dd0285 0x26225dfc0dd0a3a 0x2625e1c51d03ae 0x1e6a04cc5470db6) (w 0x18fc36648bb9176 0x1b3415b81b29793 0x15240df880a97af 0x19dc45c4bdb821a))) (q (q (w 0x2f8625d859697bb 0x171203ec07d10f9 0x6ca5f3c6430812 0x88417f40a98152) (w 0x24e049895897d7 0x1b324accc0b0849 0x1ac25ffc63d0aca 0x187c4d34c0b86a6)) (q (w 0x2a62b380a8982f 0x1b3260cc5690d99 0x1aaa611c63d0aee 0x30ce316869306a2) (w 0x230261ac69313e9 0x1a4c2a048c18cfe 0x137c24184e09877 0x7741b58bc09883)))) (q (q (q (w 0x311606e8a869887 0x2efa4d1c4e91345 0xec23abc757132e 0x13a44a74bbf8586) (w 0x137402584de9893 0x22e42fd88c09897 0x18c42e548c18d16 0x17d62fa868a98ab)) (q (w 0x51a62dc6030d15 0x8e437e4c6380c6 0x2a0611c8a808dfb 0x23064608bdd1191) (w 0x1ac25eec6671895 0xf942194b3b9676 0xd344dd4c658952 0xbac26080ce98d3))) (q (q (w 0x2a067c11901d2 0x315a4d5c96f1356 0xaa432f4c578c3e 0x103463289aa98df) (w 0xeaa4d5c0730246 0x1a642884c6586da 0x12043664c718ab6 0x18243484c7388fe)) (q (w 0x31de25f8c4a98eb 0x268263cc9ed0b79 0x263435f4c7b8982 0xdb436d895e931b) (w 0xd644e0495f8a8e 0x1a4c1ac8b2898fb 0x3206304868a98ff 0x120633184810cb5)))))) (q (q (q (q (q (w 0x1962641c6410cb5 0x75c1d64c858c7a 0x1cc23f8432990f 0x197a644c12309c6) (w 0x7b41df4c7398e6 0x323625f84de9917 0x484039c07302bd 0x32461228312991f)) (q (w 0x22de01f8041116d 0xbea649c4430af5 0x2a3a64ac22101d2 0x15843634c978c62) (w 0x304e2b28c129933 0x288a64dc397062d 0x343c04c9d8442 0x327e476800b000e))) (q (q (w 0x29945ddc3911775 0xb741688283148e 0x3a407787809943 0x137c20a84da9947) (w 0x2440c744db89c6 0xba417b418f8a5a 0xb244da4ca58442 0x8ae016822a936b)) (q (w 0x19942d485a70526 0x329e30f89c10d52 0x2822247c4a1091d 0x28bc61844a183ba) (w 0x343e44a098506 0x32a640d80070016 0x2a0bbc32702ed 0x2a3a193c49d0952)))) (q (q (q (w 0x4241834cab93ce 0xc7c1414cad929a 0x32be35686a90532 0x9aa658c6e30b09) (w 0x1ca2659c029003e 0x5dc0d64729897e 0x12640e4858682ef 0x32d62a384d0835b)) (q (w 0x1a2c2fd867f10c5 0x1e64268486390c2 0x32e60868cb78e9a 0x2594558496192c2) (w 0x85c4c984d49977 0x1c140a14cbd87ee 0x19c1fb86ec8e0b 0x1c361c0870c8ddb))) (q (q (w 0x1e7603082c30f39 0x2184431867710c9 0x218e0778b1890c3 0x219610f801f04dd) (w 0x32fe08186d91415 0x330612180c7026d 0x2bca661c1bd0759 0x18c450c4af38496)) (q (w 0x102c5a24cc58a7a 0x12ec10180b4998f 0x332e03081489993 0x269a45bc8b702bd) (w 0x15845d44ccd8c4a 0x1d2c3db85ba999f 0x292652484d08e97 0x2a3a668c22714f1))))) (q (q (q (q (w 0x16745fc4cd38c6e 0x335623383ec97f3 0x32c266bc66709c9 0x12642c44cd98a26) (w 0x337619e8ca499b7 0x25d45728b3114c5 0x86e10d827292eb 0x1ab24dfc4f5137d)) (q (w 0x18fc5c14b318a5e 0x338623f859a99bf 0x338e36c83710759 0x33962a381dd1961) (w 0x31ea673c07b02c1 0x1441314c7b8232 0x33ae01683ec99d3 0x33b631284af0cc5))) (q (q (w 0x166259dc52b1675 0x2782677c2030976 0x13bc63d4cf186a6 0x1d7e27a875e98f7) (w 0x1dea073c5d101cd 0x13d403e42e385c6 0x63e0fe818e80fb 0x1f6a3bdc4ef1355)) (q (w 0x72c2c147db8946 0x1e760ec879c8b07 0x2ee24d5c2eb1929 0x12d43ed4c958baa) (w 0x160e36d85828fb7 0x329a54ec3951539 0x1d44654ca78bf6 0x30456b4cf390ee)))) (q (q (q (w 0x33d610c874295af 0xa9600180090549 0x145628a85190879 0x2f5643080d917a9) (w 0x2fea63ec52f18f9 0x14c1314bfb801a 0x8e41844cf78476 0x140f4817899f3)) (q (w 0x941168193032a 0x1a5429489d68327 0x1a2c2fd8a6c93af 0x2ca433285a894db) (w 0x29b44544cfb8c3e 0x33f623386b094db 0xfdc0a2895b1701 0x166a4adc10900ce))) (q (q (w 0x11946754cff896e 0x134a681c5a91a03 0x1402682c3f701fa 0x341e2ca8597096a) (w 0x16e24aec95d0285 0x4240a24d0987ee 0x30164898c049a17 0x343631383570d61)) (q (w 0x10da687c0fd09a1 0xc07a4d118be2 0xfdc2694d138012 0x1b9438380e49a2b) (w 0xa1c10640e590c2 0x1c1e077885e850f 0x217e08c80e902b5 0x9aa68bc0f71979))))))) (q (q (q (q (q (q (w 0x15244804d1985be 0x151c42e4d1b8a9e 0x1b3a68dcd1b109a 0x19d44924d1d8c8a) (w 0x155c2684d1f9226 0x19cc4854d21821a 0x349633989089a47 0x208a693c67311fd)) (q (w 0x1f9a694c7e903aa 0x72669481bf0392 0x2b462e6861515a1 0x138a670cce10b29) (w 0x2b52694c03d0082 0x4341854d2b8816 0x154c2684d2d86f2 0x129400345538206))) (q (q (w 0x70c0a34d2f8962 0x11542c24d318206 0x21840b144558b0e 0x1b9643086e482c7) (w 0x1bca374c8610dd1 0x218452746f390c2 0x1bc643086f0949f 0x1cea39fc8610e7d)) (q (w 0x2184377473b90c2 0x44e43081128ddf 0x2712291c8610a45 0x218460d49c590c2) (w 0x9d643082749837 0xb623b3c8610ecd 0x14142bc42d990c2 0xaec248866290c3)))) (q (q (q (w 0x238c278880e9a67 0x2fe62f58bf89a6b 0x1afa615cc2b0fc5 0x4244ae4d378a8e) (w 0x196269dc0dd1a73 0x10f269ec6250956 0xd9460d4d3f8de6 0x9626a0c3ad0766)) (q (w 0x1224654425983ae 0x11ac61b8a8f0a0a 0xcec1a689a7130e 0x32a26a1cc151036) (w 0x4ac26f4d458aca 0x119467e4d478982 0x1ac434a853499fb 0x1b8c3434d498d56))) (q (q (w 0x337e66f8a8e9a97 0x3536138802104d9 0x166a6a7c6690d51 0x138a6a8c20509d6) (w 0xf026a9c4db0836 0x442148c2990522 0x40c4ae41118dd2 0x13bc0ac4d558386)) (q (w 0x39605d80e482b3 0x355e2a2853f0ef9 0x28e2151c2a307c1 0xf8618a88c3047a) (w 0x1b3a51cc0ef16ad 0x1c2c4994d5993ce 0x34fa385c36b060e 0x1864355493387aa))))) (q (q (q (q (w 0x33ac2d44d5b8c26 0x184c2228d5d8b4e 0x19dc49244458c2e 0x35862f385c69abf) (w 0x1f4a6b1c67711d9 0x3596343874f8e9e 0x23b26b3c67f11d9 0x3040b04d698cfa)) (q (w 0x1d141324d6b82be 0x8e41824745860a 0x29ee11c8a7a9adb 0x241a53ec23914f9) (w 0x10bc2224d6f958a 0x17ec2d386590d22 0x1a4630b86130c2a 0x19e449489731115))) (q (q (w 0x249430986190ce6 0xf4c26446918d22 0x35c638c814492e7 0x992348c6911225) (w 0x1a044454d738472 0xc3c55183109aeb 0x264e4c989349aef 0x1a3427c88db042e)) (q (w 0x24a456f8d5a9af3 0xc3a56fcd6904fe 0x2a8e173893b1546 0x1a463488adf1ae9) (w 0xfb2380c1090e01 0x18643544adf8056 0x8ac2d34d5b8c26 0x12457c4d698b52)))) (q (q (q (w 0x185c30a85c295f3 0x35ee6b189248b87 0x72c42b45c38b86 0x257c26a4d7d8762) (w 0x25944c74d7f8a8e 0x31924c7c3b10eaa 0x179c68f4c658db2 0x352a2e1c5c30bde)) (q (w 0x29d43aa4b7796ee 0x77c17087f694eb 0x244c4d485a88fef 0x185c309828104fe) (w 0x26a633c86751116 0x352e3e589491701 0xc3a3fbc7f70761 0x186464c4d8185ce))) (q (q (w 0x1a2c4924c998c2a 0x231c18949a99352 0x252449a48c785ce 0x356e6ad89289b07) (w 0x280a6c2c6811225 0x361e3e986ff0472 0xaec1b183971af9 0xc126bec691115e)) (q (w 0x134a6c4c89f06c6 0x356a6c5c3ff021e 0x23ea6adc5130a36 0x9fc1cd8575126a) (w 0x246c29e86910502 0x244a6c6c9490b86 0x12e447684450cfe 0x9ec4d482e50cb2)))))) (q (q (q (q (q (w 0x1a44309827f0c2a 0xe5c39c8578888b 0x1b1c364844f0896 0x23ea4d4c6150c32) (w 0xe6c11c85751af2 0x246c14089a9113e 0x244c364857d0b86 0x9fc34884450bf6)) (q (w 0x185430c86c70a7a 0x84c361888a9353 0x28841cb82670af2 0x112c3aa87591b1a) (w 0x244c2be82bb089e 0x269c494421380ce 0xea41d8832d0dc2 0xaec30981dd0426))) (q (q (w 0x84e1b18691115e 0x1b1c10989a91035 0x185430c85fb0d92 0x3622109c4450b9e) (w 0x246c6be889f0472 0x1f4c37f875d0b86 0x1a4445786e30d0e 0x185430c86c88897)) (q (w 0x26a60ee83b09253 0x84c492844b1251 0x347a109c4450b9e 0x84c46d8b030bfa) (w 0xd8c3fb4213888a 0x1a1c3e9875d1252 0x1a4445782bb0dc6 0x111410988750b9e)))) (q (q (q (w 0x112c30489248897 0x84e222821310ea 0x2502225c8c71ae9 0x244a3fbc1c30206) (w 0x15a41cd85fb0896 0x358c49286c90d8e 0x186410989071932 0x1a44140827f0c2a)) (q (w 0x132c2254213888a 0x80c263815e8503 0x1eec40d86ff09ee 0xdc10b805100ce) (w 0xa0444f823906da 0x84c49588af0576 0x17ec48982e510ea 0x1a4413d8b0307ee))) (q (q (w 0x170c48d844504fe 0xc4c1738d74806f 0x24ac1fb86fd113e 0x22bc2e1891b0426) (w 0x77454b427b8d22 0x284442b811d1036 0x13543cd875d0e32 0x1b6c15d827b01ee)) (q (w 0xfdc37e889f0a8e 0x170c48d82131256 0x17ec4898691115e 0x11145818037120e) (w 0x3845d2403790ea 0x77400080671116 0x206a109c91307b2 0x23b46ad82130e72))))) (q (q (q (q (w 0x11142fd8b0310ea 0x1a44457803711f6 0x9ee2fd8d848427 0xdc47d82131add) (w 0x1d3a01bc4450c12 0x19c13342138472 0xde01b8d7a8503 0x1f2a172cd870d0d)) (q (w 0x9a4345439b98f2 0x9a66b18925006e 0x9ee6b1827b1249 0x222c17387390ef1) (w 0x185c227861904f6 0x9a412882530012 0x24942e1803704fe 0x46b742519ac6))) (q (q (w 0x85c47d827b1116 0x206c55f872f13da 0x17ec581891304a2 0x8c448d82bb0b9e) (w 0xdc43a8d63124a 0x249434582690b86 0x185432d40379ac6 0x1afa01bc0370c26)) (q (w 0x151c084836d117a 0x9a64a48d1484a3 0x151c6bf85b71435 0x946084836d04a2) (w 0xdc2fd8d671225 0x9ee54586f0806f 0x50a023c0470835 0x18cc35c427f81f6)))) (q (q (q (w 0xdc6af44458a96 0x10a422c8588806f 0xd9c35d444b892a 0x10a60338428889f) (w 0x116607e81070de5 0x108a263c2390615 0x14642c443d787ae 0xdbc1b3873e8a33)) (q (w 0x184e2978c0a8b87 0x271230ac0851199 0x43c527447588ea 0x186646286868c2f) (w 0x2efa348c5ff045d 0xdc47646b983be 0x1de62b48bee806f 0x94a0bfc17f0755))) (q (q (w 0xe5c0d98045055e 0x206e2b481e91936 0x1b3242bc56917c1 0x21d631b8569072e) (w 0xf1c3a1802901e5 0x222e1a68baa8053 0x227e0ff852f1a0d 0xa1e131828704c9)) (q (w 0x227644e83c7122d 0x207a185c5b70615 0x204c41087ff186a 0x2e4442748af900a) (w 0x17c425a8430918b 0x187c2fe8662918f 0x236e07689e2919b 0x982462c8c51135)))))))) (q (q (q (q (q (q (q (w 0xfd469f420d841a 0xd341e243f587b6 0x207c6a1882091db 0xdc5af48fb900a) (w 0x244e12685c8920f 0xc441bd83810505 0x4c601491b806e 0x24a61738312924b)) (q (w 0x10c2495c20511d9 0x250627a84b50bfa 0x13a508c62d0b59 0xc6c35e4b038136) (w 0x179c31b8b8a8637 0x7ee0fd89be96bf 0x279a601c0371955 0x17f42d749e7806e))) (q (q (w 0x14bc4114c0b8c3e 0x192450c4c3590b6 0x5f60be83a88c93 0xfd61ea83f907e9) (w 0x2e3450c831f138d 0x1a4c5948c0b0526 0x14bc0fd4293806e 0xfe6028826483f7)) (q (w 0x35824e3c10b09a5 0x16fa63cc59d0c6e 0x23144094c998472 0x326e2f385a6918b) (w 0xefa655c10b060d 0x1dc601b82050ee2 0xdfa64dc59d1935 0xdc141437f806e)))) (q (q (q (w 0x27de01b89f68507 0x1bd21bec03706f9 0xdc51746f5806e 0x299601b8a64945f) (w 0xcfa531c03714c5 0xdc57e433f806e 0x2c1601b8b0495fb 0x277257fc03715fd)) (q (w 0xdc5bd49dd806e 0x2e0e01b8b8296f7 0x2e4a50fc037143d 0xdc5b64b93806e) (w 0x2dce01b8b7296db 0x2ab25b2c03716c9 0xdc4614aad806e 0x1e01b80069187))) (q (q (w 0x27625d0c0371741 0xdc16649d9806e 0x2e01b800a859b 0x22fa006c0370019) (w 0xdc61448bf806e 0x316601b8c589853 0x319a61cc0371871 0xdc61b4c67806e)) (q (w 0x1f6e01b87da986f 0x193a541c0371505 0xdc0f8464f806e 0xc6601b831883e3) (w 0x25d22bfc0370afd 0xdc19d4975806e 0x1f3e01b87ce8677 0x1eca3e0c0370f81))))) (q (q (q (q (w 0xdc52047b3806e 0x2fe01b80be9483 0x1dea55cc0371571 0xdc574477b806e) (w 0x32be01b8cae95d3 0x32824dac0371369 0xdc1934ca1806e 0x282601b8a08864f)) (q (w 0x2fea68fc0371a5d 0xdc6ac4bfb806e 0x24de01b89369a5f 0xf8266fc03719bd) (w 0x23144864037806e 0x1c3eb43e1910a 0x208c5c8883c918b 0xda439f4827904e))) (q (q (w 0x1c00687aa9a87 0x3400587c28f57 0x18c43304d59800e 0x30326adc4b50c16) (w 0xd241bf4c0d8be6 0xefa6afc3c3078a 0xb241698a6306fe 0x182c5774d5f9abe)) (q (w 0x2c4624aef810a 0x279c5c648c5801a 0xd3419d89ce971b 0x358e4da83c29ac3) (w 0xf141df837b1369 0x2e0c4da8b969acf 0x2e4a4dacd670682 0xe645e44b978a82)))) (q (q (q (w 0x9aa6baca1f1adf 0xa0a6bcc2ab17e2 0x2dcc5f64d7b8732 0x35fe1748b169afb) (w 0x46c05381770365 0xc3c0cd8cc0814f 0xdc14182ed0656 0x5de27a8614806f)) (q (w 0x1f9a0cdc63f143d 0x187c2d7461583b2 0x13d45774cc18bfe 0x35fc1cc8ba895df) (w 0x8845f582fb143e 0x362611f826e9b0b 0x34725ebc39917ad 0x18c43664d1d8732))) (q (q (w 0x78c0f587e69b1b 0x36466ba89829b1f 0xe544f38a6513a5 0x364e0e387e493a7) (w 0xa0a38fc1210e3d 0x291a6cac2cb05ae 0x88452d4d9785a6 0xe4c1c682829b33)) (q (w 0x7fc1a98d669b37 0x367e33489f49b3b 0xda47dc8fb1011 0xe141de82c905a6) (w 0x198c1558a1e806f 0x18942558d3d0d56 0x365431f865e9a7b 0x1aac2308345143e)))))) (q (q (q (q (q (w 0x368634986250d52 0x13e11f80a5009d 0x298c01b8d970779 0xe14590823d1abe) (w 0x15a462c403785ce 0x3ac07887c89abf 0xb9c4e54d978ffe 0x369627a89769b47)) (q (w 0x2b426c8c5691b21 0xa0c49b8d1d0cca 0x1eae00587aa95a3 0x30846d3c37b0505) (w 0x33d41a682df077a 0x32461738c909843 0x115422c84730879 0x4f406f8587179a))) (q (q (w 0xbe209ec3c90a8e 0x2c6c4ea44739b3e 0x366c4f24b1b869a 0x55a4f2c357143e) (w 0xdf26cfc0710236 0xb4e64583c505a6 0x1c7c645c3811b4d 0x1a44138471f99ea)) (q (w 0x13d4647469184d6 0x24ce1ed8932991f 0x369e093812d0fa9 0x36a606a80df0de5) (w 0x36ae50f82a904d5 0x36b612385ed04dd 0x11ca6d2c0851b49 0x128c2cb447386b2)))) (q (q (q (w 0x366c0d782829b5f 0x36c65c183be835f 0xcfa520c1ff1481 0x359e6b38afd0592) (w 0x36ce09681271195 0x36d641c80dd1039 0x20826dbcc811119 0x224a6dcc83d01ba)) (q (w 0x49c0074dbb90c6 0x134409e84ce9b7b 0x2d9209ec7990f52 0x246c5b64dbf9126) (w 0x298a6e0c2e714e2 0x40c5b5470d8e1a 0xbd617a8daa9b87 0x36ae10c821f1b7d))) (q (q (w 0x224c4e5c9cb1195 0x3ca6e2c0ef01d2 0x371e06080030242 0x2aae17c8a1f1555) (w 0x3712386c2e70e19 0x17fc4324dc585ce 0x32746dd80c101e6 0x28345584dbb847a)) (q (w 0x247442c83f70aae 0xd646dd8c9113ca 0x1d0c4588d99143e 0x30418a4a0d8442) (w 0x9b413782a919e6 0x327412b860510ca 0x24ba558c23d0442 0x2ac446e8a0d0dce))))) (q (q (q (q (w 0x24546cc8a1f047a 0x1a2a373c2e7125a 0x320437345f78bee 0x1b9e33b867d0cfe) (w 0x23746cc8ab1143d 0x29e2506c92d122a 0x1b9c6db421d843a 0x46c46546e78cee)) (q (w 0x18ec2e34115822a 0xa0c5238bba8237 0x2eee0ef8cda9563 0x21625c0c6fb1701) (w 0x12ec2cd4bdb97b6 0x1a542b38c3c9923 0x336e2b3886a987b 0xd644fa8c3d1a0d))) (q (q (w 0x36ba61ec1e9125a 0x118c2cb4d078ace 0x36be320865e88c7 0x36de50f86a70596) (w 0x3a407780a71195 0x30f62978c3c9b77 0x21aa6e4c0711195 0x257c2684dcb8ade)) (q (w 0x1ec465495f8a8e 0x2f626cfcd9f02ae 0x17fc2d44bd980da 0x373e59b8dcd8c3e) (w 0x21ac295862b1a9d 0xbec6c285650ab6 0xbd45644d4f8442 0x18ac11f88bf04d6)))) (q (q (q (w 0x8844c186a9143e 0xd645894ac98d26 0x105c24181b29627 0x8fc052804f05ea) (w 0x36ec435404f943e 0x1ab4292852b0b16 0x25dc02782f70cd2 0x3bc46580711b5a)) (q (w 0x26ac6d281ef1b3e 0xa0a027c2211626 0x11941f640a594f2 0x120e1028c6885eb) (w 0x13c08a80ef1b9d 0x25de48a82210996 0x25dc42c810d1415 0x13a4bbc4831162))) (q (q (w 0xd1458b404f822a 0x22fc0278d7f05ee 0x232c0388ac90a56 0x25dc4978d4f01de) (w 0x26ac11084cb1142 0x292027c483122a 0xa9c50f8ca51666 0x1814052c26f04e6)) (q (w 0x2622241c221010a 0x57c48e81b707ee 0x232c08a80711b5a 0x3dc0db880a92ef) (w 0x3bc03d815d02c2 0x26ac110854712ee 0x134c085893292ef 0x1e8c4cb89490992))))))) (q (q (q (q (q (q (w 0x162429f85450f4a 0x6dc1fb8499133a 0x57c48e87f901a2 0x1c46d688d702ba) (w 0xbe4658115005e 0x6740cf8d790d9d 0xbfc0ae8161143e 0x1a4c01780ef00f6)) (q (w 0x23744d58977125e 0x2c4c41c851d0906 0x13ec28e8bdb0442 0x20e4241804f1212) (w 0x132c45088c11626 0x1c12017c9150442 0x20e46da81cf06da 0xcb41a683591162))) (q (q (w 0x27d4079404f903a 0xbfc17b866905d6 0x88433e892d009e 0x2074084867f122a) (w 0x5766ba82fe822b 0xe6436682b70369 0x30406182f7143e 0x27d40ae80f305d6)) (q (w 0x45449786930ad2 0x2454110867d125a 0x2ccc6e640c38cfe 0x424110804f022b) (w 0x2a1a0aec677103a 0x2f5c48e81b707ee 0x6763498a1f1a3a 0x269c5d4862d1af5)))) (q (q (q (w 0x27d46da819d194a 0x57449786930ad2 0x30c00280030272 0x19f449684cb1142) (w 0x237440e867f122a 0x57449640c38cee 0x19dc33f89150cfa 0xd3438588b08273)) (q (w 0x1594324419d865a 0x14ac316886b0506 0x32944c189a70a4a 0x1a4c4fa8839033a) (w 0x30c42c8139125e 0x19fc48a867d125a 0x19dc450881d0212 0xa0c6798d888187))) (q (q (w 0x29e4175802b0796 0xbfc59982f70b56 0x18141108257194a 0x14f45f886cc8273) (w 0x255415d826d06c6 0x24bc0e787051a76 0x13c45888391b6a 0x4e4196834d06b2)) (q (w 0x19f449680c30c0a 0x42433f89150442 0x13e33b88a1103a 0xfcc1fb8ad11239) (w 0x34ec62288590a7a 0xd144148839033a 0x4241a6835906ae 0x8840ae892f022a))))) (q (q (q (q (w 0x10c2061c677103a 0xf4c1f987ad149a 0x147453f8c450e32 0x20a441c8db5174e) (w 0x4e41a683591162 0x13fc06188dd0c0a 0x2074084804f1212 0x24b426588a1005e)) (q (w 0x19dc33f89150cfa 0x299417f402f8dce 0x3204017404f81da 0x29611080a4805f) (w 0xc1a061cd710f35 0xac66a411586c6 0x228a0aec5ab0b52 0x19f4485419d8cfa))) (q (q (w 0x151616a8bd8836b 0x257a302c1c51015 0x19fc48146498212 0x18162a486048dcf) (w 0x316c382c67f110d 0xbe33b802f111a 0x51a385c67f1229 0x1a4c1a743dd87ba)) (q (w 0x20a60fe8be0869f 0x2ea450c82b5195d 0x25de6e28d7c92ab 0x1c2a4cec7af0e15) (w 0x3a44e54a0b993a 0x218c44982e71416 0x19dc450881d0cee 0x7fc6b349cb9902)))) (q (q (q (w 0x293663e870a9417 0x50448e82690e1d 0x9ac13680510be6 0x3cc06089068283) (w 0xb9c5f684790d5a 0x40c4f2885884d3 0x88448a49e581ee 0xd146ca81410cfe)) (q (w 0x19dc4f28a1f047a 0x279633f8a0c8283 0x36d40e782690282 0x4ec6868a4d1072) (w 0x9a20a0c677125a 0x9a61a68cf51b3a 0x4ec13481411161 0x1c2a0a0c677125a))) (q (q (w 0x128c6db42699b32 0x14ac4358269141b 0x19f449681410a4a 0x320433b88a11212) (w 0x1c3417f41419396 0x22c44978dc51b56 0x232a4e5c6e10da6 0x22c41e3871f01d2)) (q (w 0x218c4bb892f0db6 0x24ba38fc9cb125a 0x1b8436988b1006e 0x2dcc13440378e3e) (w 0xdc49686db125e 0x22c2134c6770996 0xdc49682691842 0x320433b84cb1142)))))) (q (q (q (q (q (w 0xf4201bc02f0282 0x2946e6807b00e2 0x50611089ab0bfe 0x14ac3d742698e16) (w 0x373401183ed0cca 0x8842ff80a51982 0x19dc496867f122a 0xd146ca8ae28047)) (q (w 0x19fc48a81390c3e 0x24b448480230c16 0x190c50c40238cee 0x16742f6815c814b) (w 0x1c7e46e83f7123a 0x8a09cc1390e15 0xb2c59e40238cfa 0xf942d748638c7e))) (q (q (w 0x16746e649778c42 0x29364a889569397 0x218c53cca1f1651 0x218e33f89150d26) (w 0x24b2543c5771b95 0x2b2633b867d04d2 0x330441c83d314fd 0x424385822118fe)) (q (w 0x1b6c4978ac9103a 0xdc011867d125a 0x14d2011c677005e 0x2ccc0ae402f8a0a) (w 0x8842ff803797d6 0x4e41a6867f122a 0x24b401188b1069a 0x8e64086770cfa)))) (q (q (q (w 0x237a09cc2211b99 0x2b0c3824ac98cfa 0x2cf633b888d15a3 0x1a5c14189370235) (w 0x8c59e4bd78cca 0x149429588c48047 0x2f6e341802297b3 0x24ca5f0c67d1259)) (q (w 0x5942dd45558aaa 0x16ee57583cc82cb 0xc22499c2a704a9 0xdac4b04beb8462) (w 0x27dc57749618a92 0x21aa0bbc4b502ee 0x12bc43549f78946 0x1654670855d15df))) (q (q (w 0xe4c18b4c458b36 0x32be2558662994b 0x25a64b48a37114d 0xf1251bc5491aa9) (w 0x34fa19fc1f9067e 0x31521fec3ff07fa 0x32dc45343ff87e6 0x22ee45d84d098ab)) (q (w 0x124420f843911b9 0x28942c3805107e6 0x1c644a487a50292 0x13fc3c8878b132e) (w 0x107e09d84cb0afa 0x1e2e292852b10d5 0x16543b6852510d5 0x1e4646e89811602))))) (q (q (q (q (w 0x242446e89811601 0x1db42ae886a996f 0x335631382829983 0x2a3a1b2c3651a85) (w 0x358a679c6450732 0xb4c1a8834106fa 0x7bc3c842d383da 0x37323c8c909103a)) (q (w 0x330268ec7af0cca 0x23744c08791196e 0x1e46484881d03de 0x320a65bc62d134d) (w 0xd1e1a38a2f1b2a 0xd1c62b8d950901 0x14a443585ff0c3e 0x155c6aa43478a62))) (q (q (w 0x320e08d82828903 0x1eaa660c4f70b31 0x26ca3d5c56f0aee 0xaa44ec49b389f2) (w 0x1224246839c9a77 0x17ec487439d8c8e 0x30cc1bf4d3f8bde 0x194e3298c389a87)) (q (w 0x193232bc65713fd 0x33344c185350a0a 0x193a326c693134e 0x195c326464f86fe) (w 0x19363c6868b134e 0x1a4c36484891751 0x1bfc26388d88caf 0x434268879b0bde)))) (q (q (q (w 0x7b444a884906f2 0x238459683c70a8e 0x13e44db897f10da 0x131e342868d0d16) (w 0x2e822f7cab31019 0x131c4db81551586 0x2f6c2f786850d1a 0x164427e44c78d06)) (q (w 0x20145968b1b0d1a 0x26de33f8d3e8bdf 0x214455b823910e5 0x2e840f6867f113a) (w 0x1a844db83f70e0a 0x16944e1489d8d16 0x227255bc2ff05f2 0x2adc48c489d9586))) (q (q (w 0x1a2c44e88910cfe 0x22741a68ad0913b 0x17be20e84cb0bde 0xd345d085911755) (w 0xefc31a837c913b 0x2b0c44e48ed91da 0x132c34684fd156f 0x1c12402c805083a)) (q (w 0x1a340aa8ac31742 0x2f6c26385ef100a 0xd4432744c78d06 0x1acc47d864d0bdf) (w 0x131e34186a1098e 0x18c429e89931931 0xfdc34986c91752 0x131e2638a6c8c9b)))))))))) (q (q (q (q (q (q (w 0x332a327c1db14a9 0x8e452441db83b6 0x132c30e48058212 0x15f447dc13b0c3b) (w 0x292606083129327 0x9dc0798a5584a6 0x29bc5d58189054a 0xb9c1e38ba118a2)) (q (w 0x264c2634ad1869a 0x30e606184d09327 0x34523f7cae90fdd 0x155c61c40c38186) (w 0x2d8c6d84ccb8206 0x23ee57888fa96c7 0x184a69fc89d0d19 0x223e3508a4b111e))) (q (q (w 0x2cb458d85910d19 0x223e068867f111e 0x21fa525c0670185 0x21ee444887b12b6) (w 0x21ec4adcab70d19 0x23ec5cf89a5111e 0x21ee341813b0996 0x21ec433895b10e1)) (q (w 0x1804568487b8d06 0x1a3444284fd0bea 0x2d1c4ec45f58d16 0x14bc0ff8afd0cd2) (w 0xf1c41283531662 0x2d8a412c0d101ba 0x30c1c181f501ee 0x2106444887f1082)))) (q (q (q (w 0x169448d86131581 0x1d0c5688a6f044e 0x21041a682e7078e 0x4ec3f789a51996) (w 0x209434684f30d16 0x1d4c1138c8a8b4b 0xf1c3a1889d14de 0x1a34433834d05ce)) (q (w 0x1a0c43d85f50b4a 0x4ec5ed84cb1326 0xde445d44c7898e 0x29446bb45a58aae) (w 0x34fc44845f5861e 0x2a0c3824753921a 0x131c5ed8ac30ea6 0x2e4a263c6831326))) (q (q (w 0x2ea41cc8a1f196e 0x131e2638a6c8ea7 0x131c561867f1221 0x1fbe31c85ca898f) (w 0x10d601f83f10869 0x2252412c62706fd 0xdf2420c89b09e6 0x219e35583bd0c4e)) (q (w 0x269a43dc683110d 0x21fe6698825904a 0x2232442c6390cc1 0x141443548878d06) (w 0x269c4c1846b1113 0x2a3c32b86451706 0x223e619837f1752 0x187c2f38cf11ab9))))) (q (q (q (q (w 0x4342d248918b3a 0xfb41a88cfc8b4b 0x169c2d4802d0456 0xb62ce861f0bce) (w 0x2cb2115c51d1071 0xa0a47dc1f901da 0xf14154863518ae 0x13424adc34d077e)) (q (w 0x264e08684991336 0x7b410088590ff2 0x14742a3895b036e 0x216247dc8fb1072) (w 0x8a42d545a58b4a 0x33f41f6495b87d2 0x187c2d485a70452 0x173c2f089150b3a))) (q (q (w 0x127c331499b883a 0x1a5418c83e517f6 0x315c33285a90b4e 0x2a3a4ecc61f1652) (w 0x8844e54ab78c8a 0x23744ec870a9397 0x2b042fe870a9583 0x2b0633b84c711ba)) (q (w 0x221a568c79110b1 0x131c5608afd869a 0x322c4504ac18cee 0xbdc484822711f6) (w 0xc6433483bd1256 0x19fc48a8c571652 0x23ec60b892e91f7 0x1a0c446867f122a)))) (q (q (q (w 0x2bf4263881d1582 0xc3a47dc677098e 0xdfc55b4afd9916 0x221a55bcb8306a2) (w 0x227c6da4b1b898e 0x27662fe89d8913f 0x2ac2184c74b0611 0x79c1e08291059e)) (q (w 0x24242a488590716 0x269c2658db5113e 0x12d446642918a7a 0x196c31d8b828e97) (w 0x233633b8b1a913f 0x252c6da88911239 0x19c09d841d1872 0x14944fb48918212))) (q (q (w 0x261459d85950b32 0x14f42ab85471212 0x140433f89151122 0xd3409d84cb083a) (w 0x23ec56084c7119a 0x176c4cd891c8a03 0x261662b83189123 0xd341138c8b077a)) (q (w 0x2284385899b8e86 0x140626388cd0a02 0x21da01bc221006d 0x131c491850117b6) (w 0xa444a545018cee 0x2454447891d0186 0x19c09d81090cfe 0x2bb2148c887069a)))))) (q (q (w 0xf1c5b887b3054a 0x21da152c987069a 0xa9445082911ac2 0x4ec263892f110e) (w 0x19dc2808ac111f6 0xa9633b88b08523 0x1fba148c4c70522 0xf9451444c78812)) (w 0x1ece24f88848a03 0x21ac34b85290d59 0x278431d86390506 0xfdf))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8412530502476195242009),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,702641815212294172),(14,515044718053547161499015979150),(17,761166616981053492),(18,125355601207437),(20,76471679358095995268432018),(22,76473081517821627897118888),(23,1008928926910218396),(27,8560320684479680520361),(35,1035941177416278159),(39,815247201072816281),(55,8560262138234951311495),(57,7969898751338826875015),(60,5030552625516973389041000359534712),(62,1031448023216103557),(73,4462669916623847844076646281920645),(74,68009641365164960433545370),(76,106390158035979087915786269),(82,1148557008704356559),(83,4503234736435614099234905578946695),(84,68009715161149554038136982),(95,8043748802220925706372),(97,31133049917322044880617480),(103,968373436022988947),(109,10330415389651731947542),(114,163423802254450953630540414980),(115,13208413748962577801223),(124,869294239522209808),(136,163424406791147737239764647940),(137,212945636025492529259076435972),(138,170437120548886),(141,1044962122311000230),(156,1139536614974202025),(158,71282447736864191190079032852291461141),(160,1139536611954204825),(172,64987179116064012466552977),(174,8560320698774136848533),(177,2150128559605231334346751075393563),(178,38690312196115996344827942),(179,886471458323293278057397870624),(181,968373436358566035),(182,76471568700152851159310493),(187,8302007721201071554713),(190,792301272474824569175759085589),(191,792320313167227023218662678549),(193,163281637924902),(194,240186059803931909357631078412),(199,8301958157414907936913),(201,310374907631947240924395466014091417723028),(205,1148557009240957109),(206,138550679609398),(208,4624854909797813294788254985568404),(214,106390194929471082820001809),(215,549700692219197856098387468438),(218,138553498271829),(228,711654512695975969),(237,10330613552982870097937),(248,106115020087441),(253,1139534414273028249),(260,7674633752568625479820),(262,49187358565167906820731697376048496644),(263,106390195055573523063545888),(265,1697913688528707625),(266,125354795245596),(267,13208332683068834390054),(269,8560081978854747472005),(270,9335097462319832473769),(277,9150287688079015387221),(283,125356540076086),(296,316951037252296291031613628441),(300,106390195055573523063382045),(302,16913301588),(308,76473708490930306793013333),(314,307041168527758110209454997532),(317,8215069155850231684807248299835396),(319,10330424396850718212115),(320,89464347903039054343864345),(321,12483674284),(322,16912449637),(323,6004316231099598000573751083728900),(325,1004420922860011550),(328,139094060081216),(329,9408979014206577254596),(336,14093889002891697856559),(337,1648378493358686257),(338,136352327442496),(348,71937838568131166416920721),(351,70125667467949770584162437),(355,869298644079050780),(358,106115355779217),(361,1139516819939516569),(364,14647012062339038109700),(369,1148524020469325969),(370,316951037916410611678642102313),(378,121509458256004),(388,4058752127205888016406),(389,93695846661227923003334678),(390,15643410979490822930463),(396,12953534641),(397,14093889002891697954875),(403,1013429776953188487),(413,1148557006153965749),(415,869291496783978649),(419,76473708707131677283164280),(423,1148557008301441183),(431,9298023808193663434908),(434,14905446628856175190060),(442,14093889002891697938463),(446,106115691282591),(447,140200686117036),(461,1697914241036107814),(462,5152323844489406599036548953661590),(475,1860056469454905366),(483,1139516820879220884),(485,108311694327940),(486,109411205955716),(487,116008275722372),(488,124804368744580),(491,99135754586074471910154310),(494,316932297389238543614226907144),(495,125353989939216),(496,67704494910301063121977368),(497,11953940565911115702276),(499,15436906723),(502,112163609419908),(503,125357748953253),(504,125358017388676),(506,2150158273491421285300415744196626),(508,10921089541962830520358),(510,2150190460839210870385628521054212),(511,1044962118283944007),(512,12027664488512367419398),(513,12027736546106405347334),(514,8560262142083443769477),(523,1035945575865450695),(524,963883583378350214),(525,1035941177416278150),(527,3802614655007665157252464693288553142278103060),(528,13023977846617617973310),(532,99135754491495030840434713),(538,4706083591576771468636294841688196),(541,13023869716791220813832),(542,15053020595190753755202),(544,112709740839044),(546,14093889002892302229583),(547,113809252466820),(549,7140220307840622786016731407319048),(550,120406322233476),(551,14093889002892771729467),(552,14093884498192089227295),(554,12987084341976450572320),(556,15089828501747556081668),(557,31434358953966020570939400),(558,126034501605920164077404172),(561,8744770122915042140320),(569,1139534412930850964),(570,2251609936497483573855380341899308),(571,3088665),(572,103366241173637),(573,980480551227314684194674253890),(576,4685864843626015825940),(577,9335083936124767641753),(583,71939277553794800009076881),(589,14942227534160608165904),(592,711652310518341665),(610,119861130453138),(611,1044962121036144806),(619,16711868617),(620,8191327264457543311495),(621,8523395679932774531204),(630,140204511314095),(640,9335097462319832735945),(645,7674633752569565028492),(650,123314344747336099095494722),(652,106390194929466135487815712),(657,4259616578594857141790073091914923799635935276),(667,138553499295900),(669,3088737),(672,140204511191199),(673,106390194929469434357874719),(674,52292277418492987725455495),(678,106390194929463386641268767),(681,1540281106178498585),(682,172881056593832657425963186654783232688134),(703,9408979013654204031144),(705,4685968444011913281567),(719,15302574166),(721,7895918079571503816727),(722,9150296699128104280119),(733,896316943107244164),(737,14905541226988472623148),(756,16711999717),(759,140204712665277),(762,69520355926840925008314536),(763,16711999657),(770,38689205310397429798084630),(776,11437373174605322436639),(777,1139540463197888669),(778,5756032705080064180249),(779,119989097627488584571437060),(780,38690090808144070837764128),(781,1639378441399468076),(782,136904231288919),(785,1044961022799421613),(791,1135037413527748780),(794,139100369068205),(804,4685909891719199383577),(805,1144045712428351662),(806,5172640904018868178906460694437929),(807,10330613552982870114321),(809,140203370487985),(811,140204712779966),(839,136904567357641),(840,54408155911284314405404804),(847,1144052860663316671),(860,96718788372538105765634065),(864,1612345848116158543),(865,77078208505924642261098677),(872,4686036011201939824671),(882,1751936540138848260),(883,125359358738517),(884,1769950938648330244),(885,7674638256168252850309),(886,31133418915280303409061913),(887,1751958533056086060),(888,1823994134176776196),(889,1842008532686258180),(890,824258248282652820),(891,1878051627853185044),(892,1148524019664019609),(893,1544791853705510950),(894,314467903397401868480129982505),(895,3547447),(896,1860034478551121945),(898,125356405858356),(899,7969808679346279424133),(900,106390195064580722116526109),(901,136354743648341),(902,869298644213735593),(905,3449113),(907,3514649),(908,3547417),(910,3416349),(911,5030604618696133688205455240388679),(912,3514655),(913,115758115495227372037423126),(916,1148538315999994054),(918,3350821),(920,981886983952621719),(921,3481897),(923,3547433),(924,16711868569),(925,1783483730447679532),(926,14942340130748496445506),(927,1819512527466643500),(929,1139516820879220900),(930,31434358953969869062979592),(932,210560637919270),(933,1139536614907257008),(935,207262103035942),(936,1026918033095172228),(937,9408979014206577090719),(939,11843246591219194896409),(942,3547457),(943,1040455222470844551),(944,3318085),(946,3187015),(947,983009019136208714960300400665),(948,8302034751047723458720),(949,3318087),(950,8302007724501753921695),(952,77077322904563873509220500),(953,3449161),(954,3481929),(955,3514697),(956,1148557008301383839),(957,8449622213886123122823),(958,14610298737421724516418),(959,1026900988382969956),(960,80273342496852),(961,981897982156210240),(962,1134987379439861884),(963,262470492148165809933201719312),(964,1143994578694602878),(965,9335169517714511872120),(966,16711950489),(967,59848580340445931772117127),(968,76473708391824173130383384),(969,2810153),(970,3449175),(972,3514711),(974,38688024583643434395533329),(975,9335043396581295685780),(976,963850593599782998),(980,3514721),(981,9408843892471176093750),(983,139105000005852),(984,4381495704812335673011357753720976),(985,1044962121036144816),(986,1121524412534521910),(987,3481959),(992,139101174423712),(993,1035908187637710950),(995,1013431976446255264),(996,684627416702812184),(998,36573843402994766131363872),(999,140203236270257),(1002,1008886589873487968),(1003,810728206269186100),(1004,657604719426961424),(1005,1013429776952918153),(1006,136904834711624),(1014,572010484359241759),(1015,626472622097802628220513919096),(1019,28412966809700321191993352),(1026,3800452665381587591193),(1029,38689205319407381590048790),(1037,5172583969358076896419974768468118),(1042,1148557006153965756),(1043,54709649410832983379918876),(1044,1013431976714281105),(1045,8412530547011919970441),(1046,139102986404013),(1056,9187455929888497270838),(1059,711649014467035166),(1067,9408852908465047462033),(1071,7969961813278951940243),(1072,8265145769249180598430),(1073,5172640921552757116788868410966101),(1074,8560104494653659848837),(1075,9335178507319365730463),(1077,1117012568181407864),(1082,1148544913673478303),(1085,125356405981269),(1086,8449622214435878797445),(1087,1148557008704118972),(1091,136351522422869),(1092,9150589484786702188664),(1093,9335079442971306139816),(1096,626472620216009515332878802985),(1097,9150409303414520447096),(1102,76472970819352132979171496),(1103,76473265998790206305050800),(1107,1396163717603188767),(1111,45943830283361617287807000),(1115,65289927183388373549236359),(1117,423386197889835030),(1118,210560637919254),(1119,1148541615004549255),(1120,67),(1121,1148518522240204950),(1122,981897982156111924),(1123,8523409190730717511876),(1125,1116972980930379896),(1127,15301812308),(1131,972864940955279495),(1133,1139511323186667673),(1142,9334921799391356649631),(1155,9335183005420965167254),(1161,8560329705973257527431),(1165,869295345343234198),(1170,10920940888539839766533),(1172,100617462005910),(1173,9335065917328211706009),(1177,1035927981732978822),(1178,1540287703718486089),(1179,1040433780048076967),(1180,99517413433477),(1181,104465887043734),(1182,846776247090651269),(1183,6383316631413488566420),(1184,8449622206189340754073),(1185,2629913),(1186,12618009843414641926169),(1187,9408812373322977894598),(1188,3383639),(1189,31133308234815862091358230),(1190,3383607),(1191,16711983320),(1192,154485544902678),(1193,2287643980713353723924),(1194,1148557009979424988),(1195,10330568524683647590420),(1196,13909313446075121041416),(1197,8560320698774204096645),(1198,3468379716618840883220),(1199,4685909891719199383574),(1200,436896996973273119),(1201,140204712960220),(1202,3383679),(1203,56826191963905616159858828),(1204,391851654850732063),(1205,4722938491705206751254),(1206,576530577130709023),(1207,1013428127551529110),(1208,130300450209876),(1209,1531332181376016404),(1210,140200686035104),(1211,1044961021390299300),(1212,7969862721992052097160),(1213,1121515614495211592),(1214,977347095474798616),(1215,977365239832772680),(1216,977347096280104984),(1217,140204712886460),(1218,1139536612759666865),(1219,1148557007965921461),(1220,38690312137562603045568544),(1221,13023977846616543993911),(1222,316951037510550711912844738592),(1223,316951037916365554791446085664),(1224,977365238222061640),(1225,1967626492090101596012872405868561),(1226,1148518522240098454),(1227,3416405),(1228,8596867351469420511256),(1229,1139536612759625909),(1230,9335178537558082519125),(1231,316941969976585257893065359392),(1232,8523368657784919367830),(1233,9187491976835109216406),(1234,2040039),(1235,140204713017532),(1236,96718788372538105765691417),(1237,1031423831812808851),(1238,14093889002891697987639),(1239,968384434159108228),(1240,176475777458214),(1241,16711753881),(1242,1139516820879122592),(1243,136904834859093),(1244,869299742986715220),(1245,106115489931424),(1246,972865490711117959),(1247,1013430875927609497),(1248,139103590645948),(1249,139104060145843),(1250,262470492037476332793191841836),(1251,1540278906014588947),(1252,118760678555720),(1253,1139537714687156393),(1254,103366241001619),(1255,106115624304809),(1256,725163659089313856),(1257,77076068480927015890034836),(1258,1139548159443738805),(1259,139102919237789),(1260,1139536613296578748),(1261,689132662241525788),(1262,105015844151461),(1263,139102986543292),(1264,139101979771037),(1265,1139511323186667668),(1266,614073574520278516832366403656),(1267,140200551833772),(1268,1044941227764777096),(1269,8302007728899599098006),(1270,3383655),(1271,1139541563179573456),(1272,8412530547011919970436),(1273,9335065933273479381197),(1274,1139548159779184797),(1276,227055460081686),(1277,62870636653085369849487496),(1278,905329639316308104),(1279,1139516820409262233),(1280,38690311993429820635922464),(1281,1396185707835744294),(1282,2596405940442917354560615908376584),(1283,1017933926403367090),(1284,9335115471767049961629),(1285,1013416031312748701),(1286,76472860120867794385805481),(1287,96718788507646093647151135),(1288,9335083949869669654692),(1289,106390194929467234999345183),(1290,89464348038150891455676424),(1291,824256600089026713),(1292,140204713033950),(1293,4722938491703528972326),(1294,15302311990),(1295,139100905971886),(1296,3449129),(1297,100617461989524),(1298,1540300898059345990),(1299,1062977070912282788),(1301,96718788507646094117044256),(1302,62871706505693199774892168),(1303,139100905914525),(1304,1589841045729558590),(1305,1867897),(1306,1126024165750956215),(1307,3579060199203442728980),(1308,1031423832416788613),(1309,1139511323186667653),(1310,1139534965237235890),(1311,10200981528),(1312,123708011634845),(1313,8781695134059420057773),(1314,1121526065091354820),(1315,140204578291884),(1316,824256599484965011),(1317,31133049917330841174982676),(1318,26296424220598897903583252),(1319,1787965337157812228),(1320,106115489980583),(1321,52896666541324006669254792),(1322,569507732995346904683079950470),(1323,1017933926738911410),(1324,11806713414681264373792),(1325,103366375415972),(1326,1031427681043259565),(1327,131403921899695),(1328,99135754459968184181399577),(1329,106115557138606),(1330,103915996954781),(1331,138553766936661),(1332,139653278580821),(1333,1139538264443338916),(1334,16711680064),(1335,103366375415941),(1336,99517749108884),(1337,71333560125763489279221905),(1338,1445725303736819750),(1339,104465887043719),(1340,1139548160047620270),(1341,93695551328666361425813529),(1342,255034388472318876668064350216),(1343,3579051193653321211926),(1344,3800421130838347161622),(1345,140204712665269),(1346,154487222747158),(1347,9408956492908697215096),(1348,130857722839121),(1349,10330424401798990340103),(1350,12618036868861838041110),(1351,140204713033918),(1352,117659824472149),(1353,1396220891536605206),(1354,6715326459403781218327),(1355,10330505466592283009046),(1356,15301845076),(1357,62870636594528677679235088),(1358,1148544911525994671),(1359,62870636653085369849487502),(1360,7674624745369370738828),(1361,8486358058453056209064),(1362,53199193175658590463164552),(1363,96718788228420167501348881),(1364,3210048754887929675798),(1365,58035486812987758201766036),(1366,869299193835159697),(1367,136904768757913),(1368,77075957791451526288629917),(1369,2040009),(1370,3210048754887929675807),(1371,1148557008704118973),(1372,1148539963052540076),(1373,113260906135695),(1374,1337586683192967176),(1375,89464347903039054343880729),(1377,2040037),(1378,16711950551),(1379,227054990180374),(1380,138551887568968),(1381,62870636662092569238446216),(1382,1144019871287582878),(1383,963857191877664901),(1384,76473708216170591912443928),(1385,8302007728900404797638),(1386,1013430327178879174),(1387,972895730300788883),(1388,9150553435095270719608),(1389,1035925232349929606),(1390,9408965501208202059959),(1391,112163609419925),(1392,711616575517696023),(1393,1062977070509400240),(1394,106115020202144),(1395,136904567431369),(1396,1139534413736370321),(1397,109413689344135),(1398,74960337616136971368841336),(1399,9150598490336890830968),(1400,16711950537),(1401,8781695141208258961583),(1402,8486452634044358377606),(1403,995397782700515474),(1404,972869339471618183),(1405,7969808689242353901701),(1406,869295345343234214),(1407,106115154485408),(1408,9335065929974206242976),(1409,59847953106111429574983815),(1410,106115489857695),(1411,8302007728900270194847),(1412,1013428677844263072),(1413,69520245214845787398537369),(1414,77078245421935184387170482),(1415,100617259638807),(1416,972865490711134341),(1417,1139510222534189209),(1418,869299193432563872),(1419,77078356052838589796892830),(1420,824258248953725061),(1422,1040435979809603759),(1423,1031424932129906845),(1424,1148524020133937318),(1425,103366240837765),(1426,16912449657),(1427,2064505),(1428,139105000005820),(1429,8302003195060381991048),(1430,1139516820744831124),(1431,9408911461310067622054),(1433,124807187701924),(1434,140204511650014),(1435,124806717800596),(1436,1148555356685082799),(1438,12080291892),(1439,8302021240249378193558),(1440,1062963874087960751),(1441,1062963874222170272),(1442,127008962560166),(1443,869295345343258784),(1444,824256598411124871),(1445,1040432131183132807),(1446,1130533264211607716),(1447,31133049917342388060471318),(1448,67102393539577835217404049),(1449,9150553421901131186296),(1450,628942455813065196065067876502),(1451,1031423832416747653),(1452,1031423832416821381),(1453,1148557005482770607),(1454,100617462079638),(1455,140203236565190),(1456,8191178623676855869590),(1458,1148518522441531542),(1459,8301827554674377588872),(1460,1026930674324283476),(1461,4686035992508765560854),(1462,9371810781190369230996),(1463,1139531664621674661),(1464,1148524020133961878),(1465,1148557005885464757),(1466,1148548759615291564),(1467,316949223900460345140441382944),(1468,6494006103054195196039),(1469,1013416030843011231),(1470,125354526810136),(1471,85772108734599),(1472,31435871731111196889497625),(1473,139101174472878),(1474,1135011022027219100),(1475,16913301625),(1476,3579051193653321211912),(1477,1071984270167023814),(1478,140202632208556),(1479,1148518522240098457),(1480,1148518522441425049),(1481,1148539962448511135),(1482,1148524019664150688),(1483,1148555358832525471),(1484,453139858071396603970599354503),(1485,532369531816794499237045960839),(1486,7047444454062500708488),(1487,1121519466880499864),(1488,9335079428127093751968),(1489,564567155771003225575670390932),(1490,27808430103891370167140360),(1491,10330613566177009647636),(1492,140204712902846),(1493,9335079442970970595496),(1494,1026924081684324520),(1495,711638565750562871),(1496,14093889002891899527230),(1497,6678428501746964791380),(1498,1130522268155822230),(1499,10330320812410021150725),(1500,13208364209916567019561),(1501,106390194929469983308652561),(1502,13208337187766832390185),(1503,96718788228421267012976657),(1504,38690312137563702892675104),(1505,316951037030890325051649302557),(1506,38690312137562053155471392),(1507,1396149973036507155),(1508,140202632265903),(1509,9150589481488032718968),(1510,106390195064580722116960288),(1511,10330559504839942021139),(1512,77078171589914098054824056),(1513,139102986404027),(1514,14942159953224739758086),(1515,9335183032362355490985),(1516,9335065932723052249140),(1517,92915846799445),(1518,1130525566757953671),(1519,1396185707835744278),(1520,138555109081173),(1521,7969961827575153287318),(1522,1720445434922934319),(1523,9408884439714182586569),(1524,9335043399330074755220),(1525,170435509936150),(1526,103366375415956),(1527,1148557008100057247),(1528,1139542110049312935),(1529,1148539963723669685),(1530,154489974628456),(1531,8781713156154645151889),(1532,1071983720276877513),(1534,115465402857555555510771744),(1535,140202833731774),(1536,10330505466592283009044),(1537,1148557009173799084),(1538,1026940575633997924),(1539,1148555359436914878),(1540,9335169515514481582200),(1541,1139536613296603300),(1542,1148544911861424294),(1543,7932955736241568268447),(1544,1396146123605008409),(1545,140204712927439),(1546,140204712566957),(1547,140204712960188),(1548,1148548761964232863),(1549,14905446628855839596585),(1550,1044962122311065775),(1551,981902380337037398),(1552,1139516820879220905),(1553,140201625632927),(1554,119688342092277903713206338),(1555,136354743689336),(1556,1148557008100057269),(1557,14130782456952109105184),(1558,16643981413),(1559,2031844),(1560,1139540462862303419),(1562,8302030215556687446044),(1563,140202632290476),(1565,140204712517791),(1566,42041865961417371983056056910611447928),(1567,869299194304913553),(1568,972895731106570390),(1569,2596462895357311828762590961721369),(1570,74961702841850854146039928),(1571,8191327264458147487945),(1572,136904567431383),(1573,999917878962176135),(1574,1117012568382709880),(1575,15302459464),(1576,8412562074958963245224),(1577,125357748035656),(1578,3468379734762796081174),(1579,139103590383803),(1580,1148557008100040863),(1581,16711983273),(1582,138553766740053),(1583,1144001173281038420),(1584,16912261204),(1585,10330505461644010897425),(1586,96718751587136349269319728),(1587,1139548157161939118),(1588,1139516820744904864),(1589,2941239),(1590,122408425186410819356295234),(1591,1071986467646464175),(1592,9408852908469007302810),(1593,9408911464059450671280),(1594,16711876777),(1595,999919528296767623),(1596,140203236565158),(1597,1040449724912705683),(1598,1139536614907093149),(1599,1148557008569802909),(1600,2039977),(1601,8560329705972452130982),(1602,1148547662922514639),(1603,96718788372538105765789725),(1604,534855084371945943980223701127),(1605,106115691372716),(1606,999919528296767638),(1607,8301940157310452310151),(1608,1013430876934242449),(1609,9371954918370355814558),(1610,13208364209366676987945),(1611,140204712640623),(1612,108202919607636518030991401),(1613,129757876101316),(1614,1031424932129874068),(1615,119860593524820),(1616,9408654726441876037777),(1617,815235655193903188),(1618,6752310067929776644246),(1619,9335174023513095176360),(1620,981897982155882520),(1621,1396163717401862163),(1622,1860034479021023257),(1623,1062977069167222960),(1624,106389936675054052161626144),(1625,792726454291046533),(1626,1540300898059345942),(1627,1148557008569860269),(1628,1400671166997651487),(1629,15237587135461220425759),(1630,31133566520765789206003734),(1631,4686017978110256078873),(1632,9187491980683265704089),(1633,96718788228421268288036893),(1634,140204711993439),(1635,1040457422434017446),(1636,8301827550826086908040),(1638,140204712763580),(1639,1148557008301646014),(1640,9335097462319832539309),(1641,140204712976574),(1642,139104127238318),(1643,1130525566690705558),(1644,106393626131956834530500640),(1645,74961702855362755492569208),(1646,1031430430090764457),(1647,1148557006153957565),(1648,1013430876934627488),(1649,96718751587136349269131295),(1650,871548175516229443590220685337),(1651,7969754636150751002757),(1652,10921089541962360733732),(1653,112163609419941),(1654,1139538264174731440),(1655,1013431976445812881),(1657,1148557008703971487),(1658,9334921796642577686697),(1659,89464348038143194538647559),(1660,1396172513025007638),(1661,1139538264443027620),(1662,139101979844796),(1663,8302025743848065728657),(1664,121509458256037),(1665,71335183677961896854094021),(1666,12618036865012607426579),(1667,1013430876330262687),(1668,13208364209916567281737),(1669,10330568524683177787400),(1670,139102986346669),(1671,1540282755445891091),(1672,8523368650087532626056),(1673,98966516703367),(1674,1540287703248609302),(1675,45640750174646680762785830),(1676,869287647956467848),(1677,1144031963700273247),(1678,1139536614571450532),(1679,1013429776952729733),(1680,1540300897387995167),(1681,138553498476640),(1682,136354475253856),(1683,138552827387990),(1684,999917878961578119),(1685,8523409192380991725769),(1686,11437553330685045162015),(1687,9408965508355497320620),(1688,10330568530181138620424),(1689,129757941997617),(1690,1121515609998917656),(1691,115457138711697588155506750),(1692,3468379729263694389268),(1693,1139531664823124145),(1694,9335178528760983527605),(1696,8194885800189954724829349793832992),(1697,1148557008569901247),(1698,77077323039688356548247576),(1699,999917878961954963),(1700,9335115473968086614172),(1701,1697904892972556313),(1702,1044931881915957381),(1704,8302025743298779947161),(1705,549710667369995835210221011076),(1706,3468379734761185419284),(1707,119687567288493311217205314),(1708,1035947774888738918),(1709,1013420428889497711),(1711,1148557008301367455),(1712,1148557006153883817),(1714,4722911475603322888230),(1716,71335183677961894102401192),(1717,972865490711109768),(1718,1396172513494884393),(1719,140202632143007),(1721,89464348038150891925479432),(1722,9408979010356071800991),(1723,8486358058452854882472),(1725,1148522920823586975),(1727,631425892784853725417055871134),(1728,104465887043750),(1729,1860043277261791305),(1731,13909417045358889328681),(1733,1540287703248461831),(1734,140202632265839),(1735,725166961448943632),(1736,9408979012007419617439),(1737,5608458752490387791896),(1738,12483698857),(1739,6678405983748827086872),(1740,1031427681043259561),(1741,105015642783903),(1744,1148557006959190185),(1745,824258248953741447),(1747,8264965591174996852832),(1748,15089819494548301324294),(1751,1062963875161702575),(1753,9150409306713055330424),(1754,9150287705672744869909),(1756,9371648634557662142485),(1758,55314223014629288371585052),(1759,631424380188683624285903814776),(1760,1144014922813980820),(1761,4686035992508765560857),(1763,824244503850426503),(1764,74959636504734939191738488)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755933,get4 s2755933 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755933 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa0a442c63b0505 0x19fc43d488f8722 0x23361688aca90f7 0x28bc1ad863f1805) (w 0x23ee320865886b7 0x34b24fbcce902ad 0x1b2a514c5571972 0x300c4f3863d1112)) (q (w 0x269c35686270c4a 0xa3433148898d26 0x29146b485a9085e 0x1a2468185fb0b3a) (w 0x10be2fd859d148a 0x21ea522c1cf1065 0x1aba43dc8871586 0x1972560c6950a52))) (q (q (w 0x8c41ff4acb854e 0x2c6e1c88d7a87ff 0xa0a598c3f70df9 0x199434b8b3b983a) (w 0x133c083855496c7 0x6ca1fac3f509a6 0x179c51345559b36 0x2fee08e815e944f)) (q (w 0x34e23c9c79304bd 0x14c0a34c3383ba 0xd7618f835c80a7 0x11ba61cc24b1949) (w 0xf9429884ad0122 0x14bc67f44ad8c56 0x71c4c088390ff2 0x23740db81c3037a)))) (q (q (q (w 0x14340bc4cb99212 0x33428784c49997 0x3361768a350656 0x28e2262c4e71a55) (w 0x17f44bb450f85ce 0x131e2f884c692ef 0x316242bc1f310ad 0x17646b945758aea)) (q (w 0x9663708258946b 0x392088c8c10221 0x299455840e59182 0x5de27a81769473) (w 0x29a558c2e71afd 0x190c1ce40a78012 0xf261e483fc873b 0x27321fec6d9131d))) (q (q (w 0x174c684498f86b2 0x15160f2854498b3 0x942053c449014d 0x40c30242518db6) (w 0x33a66798a1e8c0b 0x279a678c0671a15 0x35dc2bf8b73196e 0x29a25adc2e716b6)) (q (w 0x21ec5ad8b739586 0xfcc2184cb7934a 0x1eac5cb4cff87a6 0x1a4c3038c151a7a) (w 0x1eae1488a371086 0x1c3c5d4894d0229 0x24146198ba70a7a 0x2a4a08ac1090522))))) (q (q (q (q (w 0x14f43878ba9129a 0x4241488c33174e 0x201466283089087 0x29e2549c2390212) (w 0x201429e8a190c7e 0x210c33f89030d26 0x243a08ac1150472 0x236457388058cfe)) (q (w 0x201c3d588409087 0x2a4c42147ab912a 0x45634585cf022a 0x1eac08a867f1331) (w 0x21ca08ac68d0d16 0x20fc3a987ab8cfe 0xa446198a370a7a 0x1d4c57888708ea7))) (q (q (w 0x45443688691006 0x21ec4d28cb716e6 0xe461c88c66822b 0x13e627c8ac318a5) (w 0x1ed208ac1150d1a 0x319a3a9c68b0cfe 0x15062a08a1f175a 0xe423dacac31009)) (q (w 0x2b0c34988510732 0x19341b18aa9021a 0x8e433f85db07ee 0xdac55a464d8f6a) (w 0x2dcc32687528f6b 0x200e56188728c9b 0x454326883f8cfe 0x45643d89a5196e)))) (q (q (q (w 0x19365618ab318a5 0x21061ac852f1755 0x3cc13b800914a9 0xb9c53782f918a2) (w 0x21a615582829087 0x21c633f8ac31029 0x2e7a3b6c1ef0ed9 0x21ce09d841d0996)) (q (w 0x287a44ac9b70d15 0x30c07b88d996ba 0x2b0c4208843112a 0x21cc3a9813b134a) (w 0x254467840c380ce 0xa44061836d0212 0x20d436d8bc28187 0x20141fb867f1206))) (q (q (w 0x132c34684fd11b6 0x269420e8ac30522 0x21c23a9cac3046e 0x1d4e3a980c30f1a) (w 0x26dc33f8b311205 0x1d4c56182910d16 0x1d4c3c68b7c8ea7 0x193441f8ac30186)) (q (w 0x3352061c87b022a 0x45635686b10d2e 0x30a326c52f145e 0x1d4e44380c39902) (w 0x336a41ac669062d 0x1994357483f8aba 0xd1e1a3896290e3 0x2d8c6cd80cd0505)))))) (q (q (q (q (q (w 0x167461c8cd1143e 0x33fc4c440cd85ce 0xac456548738992 0x33446cd8283106a) (w 0x144c35786650d2e 0xd645608c4d10e6 0xa4436d87530186 0x1fe241ac5fd0c3e)) (q (w 0x1eb425c871903b6 0x20e428e809910e6 0x24542fe841f106a 0x1b6c2a388a10cfe) (w 0xa44240885903ba 0x179c06641db8186 0x24d448a841f923a 0x52438789490cfe))) (q (q (w 0x132c0ed88dd00ce 0x7742a388a10ea6 0x30c148848110b2 0x13fc0ee895d01ee) (w 0x24242a384cb103a 0x76e14880c3125e 0x259435e83631275 0x26440587a301ee)) (q (w 0x236c41c851d03ae 0x24bc36d85470ea6 0x279227fc2910186 0x21dc3a986a1083a) (w 0x8ac4c448358186 0x32746cc871f06b2 0x1b6c33f89150442 0x13fc40e81dd125e)))) (q (q (q (w 0x20d43a982910186 0x242427f81db10ee 0x30f20edc0c31142 0x73c42c88390d42) (w 0x3342115c81d0386 0x315c59482830cca 0x17f432c82ab143e 0x19fc48a874b0c3e)) (q (w 0x76c3a980c3096a 0x8ac600887689ff 0x3dc20f471f903a 0x107e26584d1126a) (w 0x176c68283f50849 0x3321fac06707ee 0x289c11485e71b66 0x107c2a883f5123a))) (q (q (w 0x1c5442c89490eea 0x21dc38f84810e1e 0xa4446489230996 0x76c450892f0ea6) (w 0x245430f84ff11ba 0x336061881d0cfe 0x366468e8a0d0f15 0x89c48343f58442)) (q (w 0x107e1738b2905ee 0x334287889311b2 0x1d4c33f891507ea 0x3360ed80c31142) (w 0x6be6cd8b51035d 0x1d4c265822b1499 0x4244af890906da 0x334148881d125e))))) (q (q (q (q (w 0x127400341db8186 0x12b4435422b8952 0x247435c84c70ff2 0x1f8c11882390eba) (w 0xd6456089ad1436 0x1d4c241887706da 0x245430f80cd03b6 0x24bc36d85470cfe)) (q (w 0x2621fac2910186 0x1b6c1fa88391316 0x30c49782910a8e 0x1e442d243f5819a) (w 0x4ec20e892f07ea 0xfd606680c303b6 0xd642e58cd10fdd 0x247441c85e70b3a))) (q (q (w 0x133c49a809907e6 0x1f8411887950f52 0x26b450d89150fbe 0x3341b687530cfe) (w 0xa4436d83f511ba 0x30c49789090a8e 0x196431d8a1e8903 0x8a41f684af19fa)) (q (w 0x179c2ce8a270b4e 0x31ac2de44838c3e 0x13fe11c8305099f 0x21dc48e83f70bb6) (w 0x19fc48a81410906 0x3341b6875303b6 0xfd446e892f0522 0x300a066c4810186)))) (q (q (q (w 0x66e60a88890336 0x30540edca87172d 0xfd634985cf1a7a 0x66c45089610521) (w 0x12060618753019a 0x21640868c550521 0x66c45088dd07ea 0x15460618753019a)) (q (w 0xa4c4cb851312e5 0x184448a874712c6 0x2cd448e82390baa 0xfd442c85510a7a) (w 0x66c45086930522 0x30c46e8753019a 0x287c5438d6e8527 0x1a4c2fe8b291a7a))) (q (q (w 0x21642a8c70b07eb 0x1d4c06684810b4b 0x2b4238fc0c311ba 0x21623bac10d0212) (w 0x19fc453891507ea 0x1dd4268879b0dfe 0x66c45082910e3e 0x30c46e8753019a)) (q (w 0x228408685a487eb 0x33446e87530336 0x2c6c36645a58186 0x152418488590c62) (w 0x1d4c0cd88a1182a 0x1a4c29e8b35123a 0x2372184c0c3019a 0x250448a45518aa2))))))) (q (q (q (q (q (q (w 0x144c26483d30cfe 0x255c40e89810b26 0x1d341f989970e2e 0x32e430887b50e8e) (w 0x242425a855110b2 0x247411c85a50612 0xa4c1fa853d166a 0x2284349829111ba)) (q (w 0x30c3a980cd0336 0x2244674891c8527 0xe4466943098bb6 0x24d21c8c69319e6) (w 0x24741fb82390df6 0x66c45083090722 0xc260618753019a 0x242448e84830e15))) (q (q (w 0x216408684811296 0x3340cd88a10612 0xc2620e80c30ea6 0x245442c8d751651) (w 0xfdc11c867f0f6a 0xc2429e8b35123a 0x228434982910526 0x30c3a980cd0336)) (q (w 0x1d4c2a880cc8527 0x218c48443098186 0xfd418488590a92 0x21dc3a980cd11ba) (w 0x76a184c0c30526 0x76e6d08c150d26 0x21646aa82691039 0xa4c43b829103b6)))) (q (q (q (w 0xfd60618753019a 0x2cd448e83f712d1 0x76c42c83f50a7a 0x228414988770612) (w 0x1d4c14880c30336 0x93a061c0cd0d26 0x17c426387b3054e 0x2d4245878a819b)) (q (w 0x20c1018cef1922 0x12d415d82c30ff2 0x75c0ee87fe83b7 0xc06680068527) (w 0x1840ec83dc8613 0xfd64d9861c87bb 0x25243d180990429 0x3dc5618a6909a2))) (q (q (w 0x346c14883a316da 0x2db408e88db0996 0x120606882910746 0x12043ea850f0dcd) (w 0xe8c5b681170242 0x30c068829110f6 0x2cc440244818c3a 0x2694148823718a6)) (q (w 0x2dcc56187ab1586 0x154656186e68917 0x15420bfc17f0761 0xfd61fa84810916) (w 0xaf4160831b04e9 0x77436d89a9075a 0x8c460d825e8637 0x4fc08383170de2))))) (q (q (q (q (w 0x7943fc425f81ee 0x144c38c81950c9e 0x97c268880b0f36 0x232449180d1004a) (w 0x1206108887703ba 0x151c40585130d61 0x97c14881dd0db6 0xd8c39a80d501be)) (q (w 0xdb445082e706ce 0x4f43ad87e10636 0x1a842a380dd0db6 0xa4430f80e1111a) (w 0x120449188c90186 0xd9c450885905ce 0xc6c1b1836d06e2 0x1f841ac82ff0422))) (q (q (w 0x4f4446875b0e6a 0x37c07080dd01aa 0x344350881d1b6a 0x151c43b89230186) (w 0xeba09ec2910db6 0x1bc41b883751836 0x1d744b280390222 0x1eb43d189891016)) (q (w 0x2640eb851d065a 0x20e417c80e301ae 0x34418088db05ce 0x151c46489230186) (w 0xe609d82910db6 0x1e4a06bc3f50e15 0x19741188a250576 0x11c41ce84c70806)))) (q (q (q (w 0x14043de886b0eca 0x16842d8859d0bca 0x31342fe841d0c3e 0x16cc3a486be8223) (w 0x44448e82390dfa 0xdb44b5810f01ee 0x25b442c81e30a8e 0xa441d186db1142)) (q (w 0x286a088c61f1582 0x140443584c70462 0xdb436d85470b3a 0x187c56085fd0522) (w 0x247411c845a84bf 0x5c009811104be 0x30c0bd835901ca 0x25ac08782f30276))) (q (q (w 0x1b6c450854706da 0x5fa00bc2910072 0x267c3ae83311836 0x75c28e86f10f5a) (w 0x1b6c2a380e30132 0x14c423481948133 0x179c2ce85a707da 0x5c46e8b31123a)) (q (w 0x78c1ac80d10c3e 0x444b688591072 0x232405d809901ca 0x43c179813b1246) (w 0x22841b6896b0186 0xa4401c86db0a8e 0x24bc09e887b01ae 0x461fa88771212)))))) (q (q (q (q (q (w 0x2eb200bc6311929 0x19fc4284039868a 0xd8c45d810d0133 0x18fc58b86c90a7a) (w 0x1a4c11b8c671876 0xe42bf82910746 0x2ee008887b1586 0xab463c40d78e16)) (q (w 0x141436640e399a6 0x34f432d85350552 0x31fc3d7861f0bfa 0x1a4c5948a1f0c7e) (w 0x1ed461d885881cb 0x8e407288dd07ee 0x228450f80e3123a 0xa44349819b1652))) (q (q (w 0x143c5388dbe81c7 0x38c06b410f85ce 0x4443d80bb10ee 0x1a5c14b81928023) (w 0xd644eb86b10f3e 0x85205dc52f13ea 0x1e3405d8b7d01ba 0x21ec00880c301a2)) (q (w 0x35e0f485968177 0x2d3a071c4a50b2d 0x2b0c05d41118472 0x1f1a09ec70b0177) (w 0x3114295878b107e 0x5f40cc417f83de 0x1d344a687210eaa 0x21dc0ed88a7037a)))) (q (q (q (w 0xde4086855711ba 0x64e1028ba082fb 0x36d40708c7d1119 0x2ec00880c3103a) (w 0x162c5b040e1827a 0xbe44838a1f0f5e 0xb9c287889314e2 0x133c501419983de)) (q (w 0x24bc0cc88a10472 0x24742ed83f71abe 0x34443d848302fe 0x107409e88770186) (w 0x442be87910522 0x5fe070813b0176 0x18f432f82a90d99 0x1e2c50f85650946))) (q (q (w 0x66630f8963134e 0x224c1558a1f083d 0x1f425a88a10cb2 0x25fc0be85fd0e96) (w 0x20e430f857d11ba 0x5f60cc892f18fa 0xaec3c584a30cbd 0xcb448383a90f5e)) (q (w 0x143c53882f91126 0x28a20cdc61f05ce 0x18c40cd88a10472 0x1e5c3ae87b70b72) (w 0x176c1fb89350f36 0x5f420e8483123a 0x664497855706e2 0x34463e8839037a))))) (q (q (q (q (w 0x4f443b80110186 0x2ec0bf885901c2 0x3204008c29110f6 0x2282070c8870177) (w 0x20746da864913c6 0x9a405d80c301a2 0x223448480110522 0x36d209ec0bb0d06)) (q (w 0x19fc48a8141068e 0x1a0c446813d125e 0x4f605d80110186 0x4f406180d108e5) (w 0x9a4008413d81c2 0x384061813d1b6a 0x2ee33b80118176 0x30e60a89e719a5))) (q (q (w 0x28943a783ff0d7d 0x1f2c4b289490a8e 0x10ac22f83ec81c3 0x287c31f8658827b) (w 0x1a4c0728b29096a 0x5cc28840e58c3e 0x5fe0f7817682fb 0x278a0ccc4770285)) (q (w 0xa0a0cdc7ff1b2e 0x211a0edca1f17a6 0x156c6a241e3801a 0x22343408914842b) (w 0x97e3408880846f 0x2572134c0bb11ce 0x10bc653429181fa 0x23ba134c2690c3e)))) (q (q (q (w 0x522134c2690176 0x19c2f1831b97ea 0xe7633c8880868f 0x9a613483af8176) (w 0x239a197c32f1835 0x347c05843f58d02 0x327a0b7c16f0346 0xf120d1c5250a56)) (q (w 0x8ba1ffc3bf1a76 0x8be1368d4d052e 0x225a201c2a90505 0x17dc477442b8176) (w 0x20ba134c2690176 0xebc134442f8a5e 0x22c0f4816e84d3 0xcc419b873e82df))) (q (q (w 0x116e08489f8875f 0xd3e479834f1095 0xc6222fc54708b5 0x2adc43f44738682) (w 0x12062828c9e88ef 0x23ba245c1dd0c31 0x7fc1ff44cf8cf2 0x14160db81468a03)) (q (w 0x1f2a029c10700a5 0xd4c2804107876e 0x14d60ec8c628a03 0x2a522a8c35b13c1) (w 0x110c2bc457f8212 0x1c2423d45a5887e 0x2c223dc4550b0e 0x1ec6e440b18136)))))))) (q (q (q (q (q (q (q (w 0x133e26788808b67 0x27f22bccc730af1 0x360c3d145b9810a 0x196c30f822e8bcb) (w 0x22c2117c5f3126e 0x22d22fbc92f0db6 0x17de2fb86e30dae 0xf5a30ecd830f95)) (q (w 0x19d442843d7892a 0x196e33a88ac8c9f 0xdf4334821905ed 0xd3416f89cf10ce) (w 0x1bf64a688a68df7 0x197a38fc5ef1049 0xf0a390c627051e 0xd441a0831906fa))) (q (q (w 0xc441188d1686a3 0x2fac2e44747861e 0x1d4e1fb8a808e93 0x36ba3b2c4890cbd) (w 0xd061a08b830632 0x22323bac55b1669 0x8e410b47918d02 0x1d0c23c822c8f27)) (q (w 0x35ba3cac34d05ce 0x2e0c08a47978aee 0x13545878216822b 0x13561fb894913da) (w 0x20523cdc1cd18c5 0x2a140a3479f8cea 0x1ece11c8b808f57 0x1ed611c83f71701)))) (q (q (q (w 0x2754110866905ed 0x12742c947bd869a 0xfe615d83f88f8f 0xf3a3efc64b0cbd) (w 0x333424047ef8016 0x17bc5d486571306 0xd4458244818e3e 0x203c186884b03da)) (q (w 0x1e4c11c87b30f6e 0x21bc2f088e907ee 0x2ec473848111e6 0x5541e3825e861b) (w 0x225c5cf868d0f82 0x23bc26589a5061a 0x2ec46888e70cea 0x212c2a08880861b))) (q (q (w 0x21bc3a9810d0d02 0x239c36d88f30d26 0x2d6c12f43518176 0x239c4748351112e) (w 0x22a436d88f311a2 0x269405d88e5061a 0x2ec473867511de 0x19d464088ee861b)) (q (w 0xc3618680bb11ce 0x2921a8c2050f81 0x28cc47740a58aca 0x23a22a0c0bb0903) (w 0x203c3da871f934a 0x239c3c680bb0bc2 0x1e3440747b790de 0x209668681da900b))))) (q (q (q (q (w 0x20d631c863b0346 0x2ec2a087b711a1 0x227412f47b7861a 0x150418688e70d1a) (w 0x155c3fb48638176 0x219e05d83f48fef 0x287c5ae80f70f55 0x2694474884307ee)) (q (w 0x2204420882f039e 0x19c43188a910ce 0x1edc44b878d101e 0xc3405d88d110de) (w 0x156c4aa430d8a82 0x68c3548625193e 0xc323d5c6931826 0xe72186c5411902))) (q (q (w 0x23cc3498b29069a 0xc3437186d71152 0x176c3da45418176 0x1ede561830c8f6b) (w 0x2ec472854111de 0x218e56188ee8a83 0x22041a689851255 0xfdc3d9880f0cf2)) (q (w 0x150443788d10bc6 0xb23d9c0bb061a 0x30420f402d8906 0x107e1a683c70052) (w 0x225c1a886791102 0x184c01688e90f66 0x23bc2a0830d0c3e 0x319c1ae402d8176)))) (q (q (q (w 0x197c390831f0552 0x128c2b2863d0d9a 0x258c4d3852f0346 0x1b6447989710d26) (w 0x1a84477802d1152 0x150418685a10176 0x1a54354402d8f6e 0x198c25181a3193e)) (q (w 0x187c2ff82df19da 0xb42a0830d0176 0x68c2518c8486bb 0x23cc4b889630bfe) (w 0x1a841ae88a90db2 0x150418685a10176 0x2ec1868863005a 0xc363ee868a805b))) (q (q (w 0x1074519835d91de 0x27622a0c0bb005a 0x1b5c4798d4319be 0x1804345472191ca) (w 0xb42a0872111de 0x1b8c1ae46018176 0xb420e86011152 0x327a1aec0bb11ca)) (q (w 0x11cc3a546018c4a 0xb42a0847393b2 0x18f40d1472186ba 0x258c25a85fd0cb2) (w 0x1a8436c88f312e2 0x2b9c47747b38b42 0x1c8445485410f66 0xb61ae802d0176)))))) (q (q (q (q (q (w 0x223a1aec20502ed 0x35022a0cc230f2e 0x147c2c44721875e 0xaf41d84797892a) (w 0xda639083690f67 0x28c21b7c36f0f65 0xa0a390c58506c6 0x7b41e042d185a2)) (q (w 0x16c5db47b38716 0x1f764b28bfc8f6f 0x219e19b82c10765 0x32c2439c5471b05) (w 0x185a29fc53f0a2e 0x34cc3e6410b8216 0x2ca4289832d0b12 0x185e30f869312c6))) (q (q (w 0x185c29dc53b0d0d 0x1c0c4e386e88c2f 0x13343a4406980d2 0x5403446e987e6) (w 0xfdc6c58423084e 0x42406d40699182 0x108e22d87ca81b7 0x298222dc0070fdd)) (q (w 0x11643b1470387ee 0x1d265ea83ae88b3 0x330a3e6c12d062d 0x4341db43338666) (w 0x1fbe6a58686876f 0xd1a43dc36d1959 0x2dbc0ed487f839e 0x119c35741db943e)))) (q (q (q (w 0x1f3612687cc88cf 0x2712444c2451b01 0x77c3f3488f86ce 0xedc3aa489183ae) (w 0x22561b986bc9127 0x30742e28a430505 0x1b2433286990d36 0x229e1c286370f9e)) (q (w 0x22ee491867711d5 0x2b0c488867f11d5 0x18e45c548bb9176 0x1714026824e91b3) (w 0xcf418c49118b8e 0x2b945828b7b1297 0x460088be092af 0x23ba4aec2ad1629))) (q (q (w 0x257e2928695133a 0x1a224b0c67f11ed 0x1a5429286a90caa 0x1956292859312be) (w 0x1a2634a87af1465 0x1a2432a495f8a4a 0x21ec3aa46558a4a 0x7640e187e88d13)) (q (w 0x21140e087ea90f7 0x2ec44147eb90f6 0x2342422c6791102 0x2e82031c7f100c6) (w 0x26141e04883936a 0x227434688ee92d3 0x239c12f8c211466 0x132c422886284bf))))) (q (q (q (q (w 0x7fc12f841f04be 0x351c01441ff8f82 0x222c44e858d11c6 0x7fc4cd88831082) (w 0x107e56284ce84bf 0x23ba267c55f0f8d 0x107c47147c1958a 0x246a12fc1ff04be)) (q (w 0xb9c67a80290256 0x238c505841f0053 0x232a0ffc1ff04be 0x19dc443425f8cee) (w 0x2b140ff8a0b0052 0x107e242865e8053 0x23f23e3c6771039 0x2ec64088418cee))) (q (q (w 0x2582014c02903fe 0x2a440ff80bb1336 0xffa422c1ff0176 0x6dc0e081cd186a) (w 0xe045c183830d42 0x4561c081148383 0xa5c48a87430f21 0x139c62343838c5a)) (q (w 0x266c44343ff8abe 0xffc46e83d9122a 0x2e941c186ab0cce 0x36d408a85130f16) (w 0x7fc0e08ac50c9a 0xe045c18c8b108a 0x18d41de406180c2 0x22341a6899b0f2a)))) (q (q (q (w 0x18401481ff0d06 0x2ba44228ac50ff2 0x2114562802910ee 0x351c20283ce8053) (w 0x127420383ff09b2 0x2072030c55f09ce 0x19dc4228ac50052 0x157c3b4402983fe)) (q (w 0x2fc463411589ce 0x340038d590796 0xa20e0c4e70016 0x2ec64f402986a2) (w 0x21c0b041ff983e 0x2c24003408781ea 0x1ec40918119010e 0x14bc29584eb040a))) (q (q (w 0x2c20d40878a4a 0x19e45ec435188fa 0x19e457743838f16 0x15646708d510e72) (w 0xf6610284eb0b2a 0x15641ec84af1189 0x21c6a8859519c2 0x12c4043c4eb040a)) (q (w 0x15646708d51118a 0xf6410284eb0b2a 0xe0e252838287b3 0x16642af86790f15) (w 0x136639c84eb040a 0xf6439c8383010d 0x13642af8bd8810f 0x8141ec80870b32))))))) (q (q (q (q (q (q (w 0xd344c2408789d6 0x21e043892b0326 0x53420d8b3f0019 0x1a441178d1301ea) (w 0x9f413b8c6909d6 0xf0c15a89ff12ba 0x3d610280870592 0x3d429584af1aa1)) (q (w 0x232c33c87d681eb 0x3d40ad89bd0232 0x21c634873909d6 0x32cc67340f5840a) (w 0x814164895d01ea 0x195207ac08709d6 0x2e0c4dd414d8ab2 0x2c24043820501ea))) (q (q (w 0x2312043c4eb040a 0x25040c98c050d02 0x2c05f83cb06ba 0x2c0408a8007001a) (w 0x814275814d010e 0x3d62b18134810f 0x21c01484dd09c2 0x64e273814d017e)) (q (w 0xfc2117c6770739 0x34a421984390bfa 0xb26193800b0abe 0x139c0a680bf0326) (w 0x64c16483ce8327 0x64e273814d017e 0xd34562822f046d 0xf42198cfd07ca)))) (q (q (q (w 0x8de20684e70952 0x8dc3128bb50d51 0x1104273852b081a 0x3400381938326) (w 0xb260018134846f 0x14242bd43278326 0x13221aec4e309c2 0x1c6406f8149002a)) (q (w 0x563d289970f5a 0xe0e099812b0795 0x4e0a380130285 0xe765af804d18f1) (w 0x16f21ecc5f317ad 0x39c0a38033006a 0xd614f83048067 0x1372073c66f09b9))) (q (q (w 0x226214fc3cd079e 0x19dc454440d8856 0x20ac0a88a9a8857 0x6b415482b30922) (w 0xe7c3f68ca30d1a 0x32ec3a381210f46 0x23944798d1b16aa 0xb43c68b5b0072)) (q (w 0x65c1d188e90996 0x299201cc8e705ce 0xbe44158025173a 0x20bc4ed81f705f6) (w 0x1e8c0d682590fe2 0xbcc2a4874709aa 0x10ce37088e705ce 0x23c4219878d11c9))))) (q (q (q (q (w 0xbe201cc8e90072 0xbcc196833913b6 0x10ce39c88e28673 0xc4c4f3814f14e1) (w 0x2dd2257c2e7061e 0x17046518a7113ce 0x1366173824d0496 0xe43a383851151)) (q (w 0x23a430485fb11ce 0x1524257868b09b2 0x23941738b8f1096 0x1a144be84330f1a) (w 0x3702257c68d0276 0xe226cc15102aa 0x2bfc4548ac31902 0x4ec342897d0866))) (q (q (w 0xe634684af09b2 0x964289882511e1 0x360c0eb87a30b0a 0x47450b86f513b6) (w 0xe4454884b0db6 0xb9c17988e915fe 0x151c09d868512fa 0x10cc3c688e511e6)) (q (w 0x269434684af09b2 0x291c1908b0c8073 0xf0c1df828f0506 0xc6212cc385153a) (w 0x35dc1e1843385da 0xfd656183f4895f 0x318201cc0391102 0x4da284c8e70f56)))) (q (q (q (w 0x14245cf457b8182 0x1426265841d0072 0x132c20e857d173d 0x76455345958072) (w 0x2394422825c8b33 0x97601c84cb0b2a 0x4b409389390f01 0xb9c18783131b36)) (q (w 0x299425d850a8b7b 0x1fc45118a5b0316 0x2afc13182c30422 0x7a401c880f00ce) (w 0x1eec39b85bd0462 0x17842de8231042e 0x3dc06886f48317 0xeb22dec1470292))) (q (q (w 0x1d6c62c86b70d6a 0x1c3c38b89ed09aa 0x20bc19681cf0b7a 0x2204173818b1086) (w 0x22a43fb884b0d02 0x269447483f704ba 0x203c473825700ce 0x239428488f30072)) (q (w 0x3204437418b8b2a 0x13a463a418b8316 0x135605d88e484bb 0x2862284c61f144d) (w 0xdb435d45958ac2 0x170631585ac8b7b 0x1aea304c67f0efd 0x664343437386e6)))))) (q (q (q (q (q (w 0x19360fa8b068333 0x1956275811f13d5 0x35606a80df0de1 0x29a06fc70d1b31) (w 0x312a053c56703de 0x156462545678abe 0x9ae121826a8d23 0x119e332846508cd)) (q (w 0x1e8235ac1211b45 0x2a9a35bc1170242 0x104446c470d83be 0x1e462b68c8c8ed3) (w 0x1e5648d82ed0505 0x1eae242848909c5 0x2b4a3d8c0671429 0x31c0c647d78822))) (q (q (w 0x141c0bc47ed8182 0x1fde5d683188a0f 0x32321f1c45307c5 0xb7c13648438ab2) (w 0x220e20588c6908b 0x32ba443c5631aa5 0x101c003488b8c52 0x13dc4a740bf817e)) (q (w 0x110c2968092911b 0x2ae15b80aa8127 0x220215bc2031921 0xa7a221cac30e0a) (w 0x4a626d812f0252 0x192a097c1c3141d 0xef232cc659059e 0x2e5419f44338866)))) (q (q (q (w 0x1964331433f83f2 0x1c1645e86bc8cb3 0x22761678b831309 0x106a45ec6211935) (w 0x1392394c72918ee 0x123405548c58262 0x17402a8a4e8157 0x14ee29d8588891b)) (q (w 0x1afe2a783710d7d 0x324a463cd430cad 0x15c450c48d9887e 0x179c3b449418c7a) (w 0x152c24985808ed3 0x257633b89da8b03 0x14ea302c51b0c09 0xdb424544998932))) (q (q (w 0x41c343453b8dae 0x309423d41078dae 0x2556349895488f7 0x1ae22a6c4930a99) (w 0x17b410e496b86da 0x11a41f6421d8b3a 0x45c3c04027804e 0xa3c20144698242)) (q (w 0x178c343428f863e 0x1bbc3df861a8807 0x1efe20789128c37 0xc5a261c4c3140d) (w 0x25ce1258af3056a 0xc7e173831f05f1 0x31418f80cb1275 0x2fb4060893a818b))))) (q (q (q (q (w 0x31433883250652 0xa0a062c2e70b3a 0x3142ce824b0c46 0xc7c1738a48863f) (w 0x16a414c82fc8653 0x19f4477497d844e 0xca44be8c8292ff 0xb9c2ce80c5063e)) (q (w 0x256c0ae8b56818b 0x19f43c2431f8452 0x25fa4c2c7810653 0x2c9449649898ce6) (w 0x1ab417a85a69317 0x25cc50f861f16c6 0x1efc12685c90096 0xbd62ce8cd105ce))) (q (q (w 0xbd43c080bb0f41 0x19cc46542f5818a 0x25ce33b892e8f43 0x19dc42c499991e6) (w 0x10642e4499b9096 0x287c1258af30c8e 0x8a44ad815d05fa 0xb9c2ce82f50006)) (q (w 0x5743df83ca85eb 0x89c4be85ab0056 0x106606282e70b3a 0x16741268aeb0b91) (w 0xbd4062898505ce 0x936173859d063e 0x19c2f189590805 0xc7e20a891285eb)))) (q (q (q (w 0xf2c1f58639000d 0x1e0430f8328882b 0x10542d585a70452 0x92c20c828314ae) (w 0x31417385c90b8a 0x92e2ce824d063e 0xfac0038a571675 0x10641e682290b56)) (q (w 0x167418f80c505ce 0x316126824b0822 0x1702125c4bf1479 0x936114800707d6) (w 0xbf2062c5e70189 0x297218fc22706ae 0x208a194cc8b14c6 0x4845a543eb8386))) (q (q (w 0x29c44618b6c882b 0x2ec408441985ce 0x89c50845c1901e 0x23bc05d88fc8b93) (w 0xf341e58d108c73 0x28cc3a584828c8f 0x1efe0e78a2b0576 0x7a468389e1193d)) (q (w 0x257c417842f06b2 0x32fc344884b0f7e 0x7a613480bb005a 0x2ec1a689c1119d) (w 0x131c20484348d13 0x3342f889d90612 0x3342418a32819b 0x14ac0d185250946))))))))) (q (q (q (q (q (q (q (q (w 0xd341808c690d12 0x212a066c0bb04d2 0x3340fa830992da 0x336016847711e6) (w 0x180435444098176 0x29436381a30ab6 0x22a40f488f30d26 0x2ec13488350812)) (q (w 0x7d41a688ec83d3 0x1edc0298a4e8813 0x326c6808508886b 0x17f42d444778c3e) (w 0x158441444838c3e 0x7bc27b8bfa8b53 0x1a2633b80108c03 0x1db235bc1250d6d))) (q (q (w 0x139c26744f589ea 0x1a4625f8690899f 0x1afa3b6c4e71105 0xe0419446bf8db6) (w 0x140629785008653 0x1c0a049c0050125 0x48445b47038bb6 0x183e307861a8f7f)) (q (w 0x3920d7c1e5035d 0x176c3d840e58bfa 0x1ec636c85bc8c37 0x122a1eec2c307b9) (w 0x1b8c5bb448b8dc6 0xd61bb80349107 0x1a22019c5d10065 0x24dc42243778d0a)))) (q (q (q (w 0x1674311822119ba 0x22de1f288bc908b 0x19742e382a71221 0x1dd634c87748b8f) (w 0x35e293855d01ad 0x1da426283e50381 0x21ba0e0c5b10eda 0xd7a2aec8e90bb2)) (q (w 0x8ac094435f84ee 0x1314273864d0ac6 0x8ae05d88e68253 0x4146d445b191ee) (w 0x22f60a481470edb 0x9fa28cc4950a31 0x17402a86f31b52 0xd640ca4055917a))) (q (q (w 0x24044427f8a5e 0x10ac45848bd800a 0x6d605d81b49187 0xfa42d548ed840a) (w 0x2d3459445ab8bd6 0x313a488c61f0bd7 0x30ac2de4913929e 0x171a2dec1cf06da)) (q (w 0x17141148221027a 0x179c64d8a270b3a 0x171e0e98bbe827b 0x221a49bc0bb1591) (w 0x7bc588815f0082 0x195608f865509d6 0x23a2104c4bb0411 0x256647c88878176))))) (q (q (q (q (w 0x2f7426e84a90835 0x257e333843f0b26 0xf8e21383e30849 0x23c2142c285122d) (w 0x23fc43c892717b6 0x299a12ec87904ba 0x109e47884f7129e 0x9645a382531641)) (q (w 0x194466042598242 0x1ed456288fe90f3 0x249e12e8427103e 0x249e4938af111bd) (w 0x247c47885e914cd 0x2c7c5bf45e9924e 0x216c12986f51b36 0x40c49d8b5d0626))) (q (q (w 0x314173881f01ee 0x1fec15c885a8deb 0xaec16182311a62 0x99c13188b314be) (w 0x20ec10882c714ca 0x34406e8a2305f2 0x2524387872f028a 0x247c2ed86f51a2a)) (q (w 0x110c1738285018a 0x19c2f488a304ae 0x109c40f825d11be 0x1a0c47884e911fe) (w 0xa1206ec68d11e2 0x1ba206ec0dd15ce 0x28cc12ec5ed0b3a 0x97448f4285910e)))) (q (q (q (w 0x34544378285170e 0x42433984d109a6 0x86e03f821a84bb 0x1c3c38c87ad0fb9) (w 0x88e1118272850b 0x299a15ccb8514a1 0x962163c6891586 0x1a341738b7102a2)) (q (w 0xfc05741518d16 0x96602282dd011e 0xb9c07780e90b75 0x48c2778072884f) (w 0x23fc39c892c80e7 0x110e59288f1058e 0x1bc45ea80fb0331 0x1c643db875d06d2))) (q (q (w 0x13460e786870fa6 0x1d0418d80590589 0xebc37786f117aa 0x1d7437f8a2b006a) (w 0xcc419b810501f6 0x1a1c29d81070fa6 0x41437184d103ba 0xb1a01ac8c1020e)) (q (w 0x3dc28241078cfa 0x134652f8d76858b 0xafa168c2dd05a1 0x153c5e042bf80fe) (w 0x14161b881cb09a7 0x14ce21f84490a65 0x1d543ad87a90fb9 0x17b61b68c868bd3)))))) (q (q (q (q (q (w 0x2a8202ac0550879 0x179c45346e9811e 0x9e013829c8ddf 0x5240a380ff1b51) (w 0x2f3c21e877d091a 0x1bd62498586853b 0x150c28c854d0539 0x150e59e8880853b)) (q (w 0x40c68780130791 0x4e2a481c5128a 0x2ca081c1c50539 0x1fc11140b38122) (w 0x12541ea842880ff 0xa7638087ca8447 0xf0a023c487008d 0x1fda1e4c3bf1296))) (q (q (w 0x24ac6348429913a 0x238a243c205069a 0xd34214454d8cee 0x27045d5442985be) (w 0x24040db87208e83 0x23d41e281ed1a36 0x10a41de833b090e 0x1c861a687410a26)) (q (w 0x1a3469a8ac312c1 0x4ec39086d711fa 0xcec24388f51202 0x1c861a68429077a) (w 0x1c8639081410b3d 0x11542c3828908e9 0x1afc1508bb106ea 0x1d744b287a919c6)))) (q (q (q (w 0x1b643e987cb0fa2 0xa261b881cb07fa 0x150a150c3410d55 0x298c2a1434192ea) (w 0x161e1a6854288eb 0x5961b6823902c9 0xb435fc6dd11e1 0x1a442b3800a8dbb)) (q (w 0x1ea4225847a8acf 0x1b5c34387d10eee 0x16742f386228897 0x1fde36b8bc08c47) (w 0x36438c82d9152d 0x112c20183470fa6 0x112e03381d10dae 0x23c23fdc37914f5))) (q (q (w 0x2ec62e48818a3a 0x12ec05a48a391ee 0x2f42459c2a9114f 0x54426c49278ae2) (w 0x41a0a8cc8115fe 0x13e44bd41078176 0x1dac20044d99226 0x13664d984d88803)) (q (w 0x3204561800110d9 0x203446a84fd0996 0x23fc16388f089f3 0xd3421483c48ed7) (w 0x1816369860490db 0x234246ac68311a1 0x6d447248ff926e 0x9561568254836b))))) (q (q (q (q (w 0x202a46acab311a9 0x2acc47f480b8a8e 0x272456284f891ff 0x23fc559868511a6) (w 0x13e626c88d50a86 0x4041bc854f0e09 0x23562b988c48e0b 0x1fc15f821b0c5d)) (q (w 0xa416f860b15c6 0xae43ca407f896a 0x86e645893b062a 0x2e141b083211aed) (w 0xafe21985f48573 0x17c426882e70571 0xa41dc8ae30cbe 0x102c2024321896a))) (q (q (w 0x192c33043618be2 0x133a202c4b500c2 0x192c21f84490a72 0x14e60148b868867) (w 0xed414c84330cbd 0x12d40148c8b0702 0xb3c1dc84ae876b 0xc8413b84328773)) (q (w 0xf0c25a80290cbe 0xc8652083b50772 0x2b74366866909a1 0x288a1dac3850ac2) (w 0xae4114887d003e 0xafc19082990a72 0xd841da8a410052 0xae6273807f096a)))) (q (q (q (w 0xc6420285fd0a71 0xed415c837b0702 0x12d4273836100fe 0xae616d888a80ff) (w 0xafe40783771021 0xc8601486730ed5 0x19dc479407f80fe 0xee633b882e86ef)) (q (w 0x2e1a1e1caff0a85 0xf418a44058bfa 0xf342184315807e 0xe0e099812b0706) (w 0x2c00683cb0861 0x1841c18843017e 0x12d4014840509ce 0x1f7a202c07f0642))) (q (q (w 0x322c1c083190c52 0x86a1bdc43f06f6 0x182c50582b90706 0xae627384b50052) (w 0x17c432f83b50c95 0x9dc16d888b0c52 0x12d40148a410436 0x110210dc2b9087e)) (q (w 0x86e10d81330256 0xc8215ccbf30a85 0x1fe03f84050436 0xa403f867311bd) (w 0x86e33b88d080ff 0x1d0216dcc670a85 0x207a190cc21069a 0x148441743818886))))))) (q (q (q (q (q (q (w 0x19dc47243838a36 0x222c2f8837a876b 0x189c6a483850956 0x27641de8189045a) (w 0x21b4214832108f2 0x30841a68743078e 0x1fc2a182e7164e 0xb42a6407f8436)) (q (w 0x86e33c807e8313 0x1eba116c4d511e9 0x87610e83d908ee 0x203a190c4c30019) (w 0x374485437b8072 0x24646e18850878f 0x62c46843d991ee 0x101668784348317))) (q (q (w 0x10c641780bb1061 0x150a219c3951639 0x141c0c640018002 0x62e0c588e2886b) (w 0x12be2968527000d 0x327a261c67d1531 0x2eca26ac5290a62 0x240229cc82f01e2)) (q (w 0x2abc40745f5820e 0x1ce4116462991ca 0x19fc40747958f1a 0x207e05d884a8fbf) (w 0x2f02421c11f17c5 0x21f62a78379037e 0x16c2445c5b1122d 0xe640d848df89e2)))) (q (q (q (w 0x4242d14399813e 0x4240ee880a8b47 0x240c33f88e491ff 0x242e26183c69207) (w 0x22ae45480bb1155 0x167a451c67f1145 0x19fc43749139586 0x116e190845a922f)) (q (w 0x51a210c4210b09 0xbc4190406380c6 0xb452c874a85e3 0x18560e786148643) (w 0x5f625f856d02f9 0x200a1a5c34b0a85 0xd2417b456d922e 0x121450c4803844e))) (q (q (w 0x21ba242c571128e 0x11e42a149178cee 0x15b448b887688f3 0x210e20388428adb) (w 0x322221ec76d0879 0x1bac044476d880e 0x153c1444877816a 0xde44a8879a926f)) (q (w 0x18fc63786c88f37 0x3b60768542928b 0x1ca249dc93b0a85 0x150a394c4490ad6) (w 0xa3c05742eb85d6 0x29bc2a141b18362 0x8b42048268928f 0xb4343494b8996))))) (q (q (q (q (w 0x25e41fc83ba929f 0x1af407b830306c6 0x10242a38cb509f6 0x132c34281ed1296) (w 0x3484425822f069a 0x8b2181c677005a 0xeee0848cb503d2 0x132c20e83030b82)) (q (w 0x25944a487d30e6e 0xba181c94f0f96 0x2ea431584d50346 0x350c4c389a70cae) (w 0x28cc1a6830311e6 0x245a181c677045e 0xfe613483031ac2 0x348442586fb04d1))) (q (q (w 0xc0c48b83f911e6 0x253c3e589490cee 0xfe61a6822e8607 0x234427dc9d91465) (w 0x245e243822e8c57 0x252e05d81b9101e 0xd8c35d830b0fdd 0x30fc37f896511e6)) (q (w 0x1fc43e987cb05c6 0x170408481cd0d0e 0x212c01684cb122e 0x68a171c0bb1296) (w 0x234440789bf09ea 0xb8c4ac830303d2 0x2ec265894b1096 0x270451942e387f2)))) (q (q (q (w 0x132c218842f06a6 0x21b4117430b8176 0x1bec18488f2922f 0xb433c85431ac2) (w 0x8e414e494b8176 0x36c2a186fb10de 0x1f4c38c830b05c6 0x1f2c22f822d03ea)) (q (w 0x25b442584cb0d0e 0x2ec47480bb005a 0x1ec42db829c81b7 0x1f2c4b280db1156) (w 0xb426586870fde 0x8ba06dc0bb11d2 0x1d2c6ca8c57068a 0x8be2658251045a))) (q (q (w 0x16c4117894b1155 0x23a406d855d0ba2 0x13ea06dc0bb0996 0x8be06d8269069a) (w 0xc1c3a687990775 0x132c11788ab06da 0x245a06dc0db0212 0x8be1d180bb13a2)) (q (w 0x382128c3f909f5 0x1a1c6c389590be2 0xa761b6802d0996 0x1fc442588930b8d) (w 0xdb42cd82b703de 0x1d5419088ce856f 0x212c0de82e3876e 0x20bc15b81a309ea)))))) (q (q (q (q (q (w 0x8b44c884b503f6 0x944455836d053a 0x107401684cb10de 0x7ee05d80db101e) (w 0x5dc42581b705c5 0x2ec06d880f02fe 0x28920bbc36d03f6 0x25944748d370b6e)) (q (w 0x1f2c070874f1292 0xdb40bb822d0d0e 0x182c05d802d0996 0xb4c184417783f6) (w 0xb40fd81770856 0x5de05d80db101e 0x2784048850b145d 0x12ec68380d7193e))) (q (q (w 0x35e0bd842f03e6 0x150a0bfc3550a85 0x8642a141fb844a 0x89617b85428433) (w 0x150a128c2fb0a85 0xbe42a1429d9272 0xb4e19e8542856f 0x150a171c3490a85)) (q (w 0xbfc2a142f785fa 0xbee4b3854285f3 0x150a17ec93d0a85 0x3ac2a140f181e2) (w 0x3a6074854281d7 0x150a077c0ef0a85 0xb9c2a1421f843e 0xba6174854285cf)))) (q (q (q (w 0x150a17fc3430a85 0x8842a14307868a 0x89e11385428443 0x150a114c2290a85) (w 0xd5c2a1430986b2 0xc8652d85428617 0x150a19eca3b0a85 0x288c2a1434394ca)) (q (w 0xd265728542868b 0x150a1a6cb710a85 0x2e442a143559646 0xd6631a854286af) (w 0x150a1ddca710a85 0x2db42a143f9943e 0x117e5768542885f 0x150a27acb650a85))) (q (q (w 0x2bec2a145c796ba 0x17c65ab85428ba3 0x150a31acaad0a85 0x2cdc2a147b19666) (w 0x5ae0b585429127 0x150a455cb190a85 0x2cb42a14917975a 0x20ae41585429273)) (q (w 0x150a3a1c7430a85 0x30542a1493d9852 0x15d62ba8542929f 0x150a4b0cc510a85) (w 0x1b0c2a1496797da 0x25d64c385428d87 0x150a4bccbe90a85 0x3e42a1497b97e2))))) (q (q (q (q (w 0x25f6541854281f3 0x150a0f8c1f10a85 0x2d542a1498594ee 0x26465d18542930f) (w 0x150a0d0c1a10a85 0x2c7c2a1433b8676 0x267e4ea8542933b 0x150a067c0cf0a85)) (q (w 0x328c2a149a996b2 0x219643285429367 0x150a4d5c9ab0a85 0x31f42a149b59942) (w 0x217e42f8542936f 0x150a383c7070a85 0x143c2a149bb9546 0x241e48385428a1f))) (q (q (w 0x150a495c92b0a85 0x1dc42a148db91b6 0x24a649485428ee3 0x150a4dfcdc10a85) (w 0x365c2a149c59562 0x272651c8542938f 0x150a4eacaab0a85 0x36642a149cd939a)) (q (w 0x2786634854293af 0x150a4e9c9d30a85 0x35842a14827904e 0x13e027854293c7) (w 0x150a4f2cb130a85 0x36442a141418282 0xde01b854293d7 0x150a4c7c98f0a85)))) (q (q (q (w 0xe442a1410f821e 0x256e4ad85428723 0x150a09cc1390a85 0x30c2a147bd8f7a) (w 0x39607285428187 0x9a20cdc19b0a85 0x22242a1426985e6 0x22264e5854285e7)) (q (w 0x150a37dc6fb0a85 0x20942a141db83b6 0xce619c8542904b 0x150a4abc9570a85) (w 0x27c42a146b58d6a 0x31606285429397 0x150a194c3290a85 0x21142a144098812))) (q (q (w 0x106620c8542908b 0x150a06fc0df0a85 0xc7c2a1424d849a 0x17262e48542863f) (w 0x150a09ec13d0a85 0x109c2a1427f84fe 0x21b64368542884f 0x150a243c4870a85)) (q (w 0x1c842a143c98792 0x14e629c85428e43 0x150a214c4290a85 0x5442a147418e82) (w 0x188e311854282a3 0x150a41ac8350a85 0x1c7c47745439006 0x212c4b689b88e3f)))))))) (q (q (q (q (q (q (q (w 0x23f2401c8e3005a 0x16742d540118022 0x16de2db83e28b57 0x24024b6c2111221) (w 0x1c0f149b9982e 0x2ec42641e38016 0x2ec47c49f19096 0xba433849f58e3e)) (q (w 0x274c17949f98d36 0xba417f82f685e7 0xa9c15780b485ff 0x23720fec34303fa) (w 0x149c41449fd9802 0x1c4c2024a038ab6 0x10163aa87591292 0x101464388670b85))) (q (q (w 0x1b6c0eb873d0efa 0x101628f85170a8e 0x14c5278bd50521 0x1edc1b385c30e76) (w 0xa14643886706de 0x1b6c0eb84050bd2 0x115429142858a8e 0x139c25a864c8523)) (q (w 0x22242eb895886cf 0x28cc34386790ed6 0x252412e44058ce6 0x10143e987cb0dfe) (w 0x97643788e30dba 0x36c202c67311e1 0x238c12e851791a2 0x238c2a3842284bb)))) (q (q (q (w 0x147e06d88d08847 0x108c33984030ed6 0x97647186dd04ba 0x1ed447481e90809) (w 0x145c12e88e511c6 0x1e3447741e991c6 0x8e42ec8d6484bb 0xdb41b5834e8847)) (q (w 0x5dc479434f86c6 0xd8c18188d119a6 0x1c7a1a7c34f1152 0x260a066c8e9019a) (w 0x238a052c0a50346 0x130419340cd819a 0x139c04387d712de 0x139c2548360864f))) (q (q (w 0x12a62c382b686c3 0x2b5c4d080c90cf2 0x327c1b081930982 0x4a420584c5064e) (w 0x334474830109ce 0x1b7c47840c98e3e 0x252c4774129805a 0x2ca451943279902)) (q (w 0x4e4201886e86c3 0xd84332867511ce 0x1d3a09cc5870c56 0x23921b0c5b90462) (w 0x203c38286bb1ab6 0x212c479836306c2 0xb7c37d89e3139e 0xd862c387cb12ca))))) (q (q (q (q (w 0xd9c06487fb1095 0x5dc0f4800111ca 0x161c4ec88e70bbe 0x23a464b8c948193) (w 0x324479833b19a6 0x27b42c389d911ce 0x144c62f85848193 0x23940db81ed12fa)) (q (w 0x203c243886d0e82 0x21bc37f87a90192 0xd843e987cb0fa2 0xd02064c5870272) (w 0x15ac36341398402 0x152465e41778d32 0x1a041e441e9821a 0x203c473838b03da))) (q (q (w 0x10740c588970f6a 0x21bc4d288e91586 0x21e21b0c4f911c6 0x1b1c472862913a2) (w 0x434546853d0a92 0x203c3cc83611096 0x225c5de87b50f72 0xe8c471818b07ee)) (q (w 0x21bc27c85db083a 0xd864d288e91586 0x11943348adf05ed 0x270459489d91222) (w 0x175c34343678b0e 0x119622a877c8717 0x3262163c0bb058d 0x84c4f683631b1a)))) (q (q (q (w 0xee441c44878f96 0x117c2c38be0898b 0x26ec49d830f0492 0xb9c062832901be) (w 0x65206fc70b1142 0x12ec43b4435886a 0x2c243c5859a8a2f 0x16e63908d268a47)) (q (w 0x17a647e888d0b3d 0x18a636d89b112d5 0x223a0a8c1510d19 0x1b6c643836f10ce) (w 0x244c47e462b83ae 0xc2407682b68dbf 0x1c864a68d6c8df7 0xada3a7c54d0dbd))) (q (q (w 0x16e436f477d85d6 0x1ede0fa89568b73 0x112a3fdc54d11f9 0x168c44c444b8bc6) (w 0x8b4691457f8afe 0x1b264f386c88b47 0x4a437c8fb07f1 0x7ec17b40138aa6)) (q (w 0xdd62a783748aa7 0x21e622883711855 0x65604580f10329 0x55a444c0c50279) (w 0x25e2035c06b0246 0x1a4420d488f8452 0xd4220dc4e915aa 0x199c26e859312be)))))) (q (q (q (q (q (w 0x2694224841a86a3 0x11263ab85ec8837 0x116a2c9c3090d61 0xf9c4fc8a570a56) (w 0x271431b8b1712aa 0x304c2ca893d0aea 0x89c2f5445b8ac2 0xf042c3837d0c5a)) (q (w 0x277a2cac587113a 0x135c4cc45eb8a56 0x2c003829e89af 0x15844a089f3001a) (w 0x139c0a684b509ae 0x1a46559863889af 0x3223abc0bb0a99 0x1a443ab81890cf2))) (q (q (w 0x1d5c2f4418989ae 0x8bc12e44d78176 0x170426b88e30afa 0x199c2c684dc845f) (w 0x2df22c6c6ab0d62 0x8bc043880f08e6 0x139c0a68236845f 0x1600282c8846f)) (q (w 0x140c984c107fd 0x8dc24e896f0c9a 0x8bc09d83010c4a 0x1a0c477419389ce) (w 0x163435282a08593 0x101c24e8115099e 0x212a08ac19309ce 0x19e416442a18cee)))) (q (q (q (w 0x14ac35885870d1a 0x139c0c98115046e 0x62406d854c822b 0x18e206dc115045e) (w 0x107408a80db09f2 0x4563da88d081b7 0x1c7c12e87b50b81 0x15b40c4c0bb11a2)) (q (w 0x18e20c9c0db0e9e 0xb220c9c1931902 0x64e33c8193158a 0x8be29584630d61) (w 0x10241df83591005 0x21c10284d71256 0x15b211bc1930b0e 0x238c06687b5064e))) (q (q (w 0x36c4688237101e 0x173c01b8b68819b 0xde466788f2806f 0xdc2b6425d86c6) (w 0x24e201bc8d10bc6 0x51c0a281b701a2 0x203c468856d00ce 0x6dc1038062864f)) (q (w 0x18e407832713c2 0x212c51981f512d1 0x18c4a8836304ba 0x33456288ef046e) (w 0x18e06d81930b0e 0xd9c2ca822907d9 0x158c11780db1466 0x404425858703ea))))) (q (q (q (q (w 0x23bc11b880f00c6 0x18e0c980cd158a 0x199c2af87d706a1 0xa7c07a8bb4819b) (w 0x159c003800d079a 0x1ac433380cd0c4a 0x161c06d8301133e 0x3360a68193046e)) (q (w 0x157c07ac6770f15 0x8be0668063158a 0x1c00681351aa5 0xbac25441358016) (w 0xa7e33b870a84bb 0x130412e80c109bd 0xada12ec22f0326 0x3cc223841301ce))) (q (q (w 0x14bc0c9858704ba 0x334295822f026a 0xc0406d8237029a 0xd5412a8d1881cf) (w 0x187c30689cf043e 0x104421486610cbe 0xc00284e30f56 0x8bc09a84a301ce)) (q (w 0x8dc2c380db0602 0x14ac0a68193158a 0x2c2407a4005819a 0x18c562800503ea) (w 0x1e6c3fc4005819a 0x20e442c88dd125e 0x1ef414f40cd903a 0x64c56289e10b22)))) (q (q (q (w 0x1c2a073c00500c6 0x64c4db40f5958a 0x64c2c389c0826b 0x8a45a980cc829b) (w 0x1a8c27285ad01ee 0x33659486650cce 0x104448e896d0c35 0x132446383d3019a)) (q (w 0x534289858b0f16 0x1c4438a89970e66 0x4d441c81cd0292 0x207403380050b0e) (w 0x1fe407a856d11ba 0x8dc03180e7158a 0x25a066c0db0326 0x184c236829b111e))) (q (q (w 0x3446da827f0a5e 0x18c56280f5019a 0x270204bc193046e 0x161c07a80970b22) (w 0x160c9800500c6 0x10fc00e80a30505 0x89c01385c8803b 0x199434b82cd003a)) (q (w 0x51200ec5870d56 0xdf442c810112a2 0x7431683bf06c6 0x12942cb852f1b6a) (w 0x19c03185870abe 0x15b446e8237103a 0x2b140738005040e 0x2702002c0db0326))))))) (q (q (q (q (q (w 0x2b142c380050f16 0x18c562870b0326 0x29f2002c0630cee 0x26e42b6837900ce) (w 0x36c469858718b6 0xc042bf89a511f2 0x170428084310372 0x18e420489f1046e)) (q (w 0x18c05d81930eae 0x19fc2d8401d800a 0x160318005003a 0x32042d886750c71) (w 0x9e33a85b0803b 0x167c4d287b513e9 0x742b686390b82 0x18c0c485e880c7))) (q (q (w 0x9c00e856d083a 0x73c06b8430803b 0x14d40a389f10fe2 0x1c6408480671a62) (w 0x2ec45484030fa6 0x2562013c02d000a 0x108c25d865f106a 0x1a8415d83a512e2)) (q (w 0x1405d88a9005a 0x74c4db843080c7 0x8442848958812f 0x178c00e8267146a) (w 0xb420187d30e6e 0x33433c8062819b 0x25a031c01d0b42 0x7403187f10cf2)))) (q (q (q (w 0x18e00280bb1152 0x179c4ac83f71931 0x12ec32f86630c62 0xaec16189710fe2) (w 0x178c00e85a10d42 0x22a420187cb13da 0x25e01680050176 0x25642b483f7090d)) (q (w 0xdac1a7837713e2 0x22a420185e306da 0x33601680050176 0xebc19b82330419) (w 0x1cac39283b703c2 0x1bc452788f304d2 0x19402f8057014a 0x108c031832d12b2))) (q (q (w 0x33465583b10756 0x1bfc39b8027012e 0x100c3e987cb0eba 0x16842be88c10bc6) (w 0x22a4475802d003a 0x2562013c0050176 0x15e20e85d7043a 0x352c2e086790281)) (q (w 0x107410e895907ee 0x9c2b680570d0e 0x1aba013c02d003a 0x274c18740578d2a) (w 0x19dc407406385ce 0x29626582be812f 0x33609982491949 0xca206bc47f0ec9))))) (q (q (q (q (w 0x1f7c40a40db947e 0x207206dc0db01cf 0x25c40e40f58ce6 0x4264eb856c8203) (w 0x7c32f82990319 0x22f404480ab02f2 0x23c54f80b70076 0x204c3ff8a030976)) (q (w 0x65c0db84a1037a 0x414372403b85a2 0x220441d40b781f6 0x19dc44b41058706) (w 0x13ac5b588fc826b 0x5361968a00828b 0x186a0bccc810ad9 0x11ea0c4c067157a))) (q (q (w 0x50c3cb805d05b2 0x64e38b87a90292 0x1af20dcc6db0bd9 0x19dc48441cd8e46) (w 0x7d6139856c83c3 0x161c22187391a49 0x3bc481822905f2 0x83633e8442840f)) (q (w 0x81c2dc421d8b0e 0x87e33988ee840f 0x81449c89890885 0x16e40778207158a) (w 0x15b4422877e840f 0x175c2f185dd0f86 0x1e84221422f8b9e 0x81404384eb10be)))) (q (q (q (w 0x16e41da8233958a 0x1ce44844255840e 0x16e4103823304aa 0x8ce1da8908840f) (w 0xbc4cf42558e72 0xbe2718bb511b2 0x161c4ba846b134d 0x95612a85b884bb)) (q (w 0x161c134c6730885 0xa6616f856c84ff 0x2d0a14dc2210ad9 0x11d43ed859b08d6) (w 0xb3616783c4853f 0x178432c8b451229 0x60c13342cf8b9e 0x89448e82110472))) (q (q (w 0xba41678917168a 0x166c14182bb08d6 0x1f6c1668349078a 0x228442c892f06f2) (w 0x14457c8ac511ba 0x2c14f856d0082 0x158c2ac85610abe 0x57c3df80711a52)) (w 0x81427580730246 0x83 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8412152194057900466201),(2,139103321989175),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,702641815212294172),(8,136353804124245),(9,6937277362911205783907758458003481),(10,13023815693936053395461),(11,13208945173718607781929),(14,9335079445721493610551),(17,761166616981053492),(18,125355601207437),(19,76472860089295311148228663),(20,139103321989303),(22,16979599447),(23,345768926170834783145283227513005672677428),(25,886449697400281292996817920007),(26,2576165633193640785307732891901977),(27,7379544372741266898996),(28,136901479833684),(29,347121248732208419942761022256729773301784),(32,68010010322553435967127604),(35,126457260597391),(39,783716505653289012),(41,10330568516987066195975),(42,381133865048022566926482104952647709884441),(43,1139540462862557372),(48,8560302678328783478967),(49,77075773269963194611433524),(52,465560778405296640293640415946263891214352),(53,7932820611758059298951),(55,8560262138234951311495),(57,968384431541919879),(60,5030552625516973389041000359534712),(62,1031448023216103557),(63,869295341517209652),(67,1139534415212847257),(73,68009641239055924328562821),(74,68009641365164960433545370),(75,10201538584),(76,125354929463326),(82,83571004596248),(83,8301967165713808564359),(84,68009715161149554038136982),(85,131402243891334),(88,62870046294216368882516103),(89,62871706577752443885592718),(91,14351864157159685283844),(93,16979255381),(95,981902929958609095),(97,1148557008704036916),(98,127008962437172),(100,626458415521857793945267265588),(102,7932924208295196221575),(103,968358592548855860),(106,14942245541958624911366),(107,129757339050160),(109,869299743725125656),(110,138555177050236),(111,9150454321264422469684),(112,7647042894575097187513856241942583),(113,8302034753246746378385),(114,1148557008569966644),(115,15302066200),(116,84122639949876),(117,86321663205428),(118,86321931657268),(119,84122639835188),(120,86321663090740),(122,136349643415576),(124,869240911060779024),(128,16644243480),(129,58491711206170011045814550334584119321),(130,138548934877277),(131,712789),(132,1031427681042202664),(133,14647106643980540108804),(135,631424381885793075820741197876),(136,31133049917342388060495894),(137,212945636025492529259076435972),(138,60450091401869993663864857),(141,1044962122311000230),(148,581030878223433793),(151,96718788507646093647142937),(154,12214804534),(156,1148524018120400948),(158,8781713155606768435252),(160,1139536611148767284),(162,41210631948805436834354716523089879062),(166,57126467915266988645335072),(168,1121502422369509428),(172,64987179116064012466552977),(174,8560320698774136848533),(177,2150128559605231334346751075393563),(178,316951037510582242057031966761),(179,886471458323293278057397870624),(181,968361341596360756),(182,76471568700152851159310493),(183,557121078272726585324201902213),(187,140203706245335),(188,2039848),(190,9224362949183750496415),(191,103915459944500),(194,240186059803931909357631078412),(196,255037713018322819097787834388),(197,9187505487083564621908),(199,8301958157414907936913),(201,4783684090760326793038664329484627715110936596),(202,66497856775238581174181940),(204,38690090808125926412566548),(205,76471310283577087125323800),(206,138550679609398),(208,4624854908890749959165362425724980),(209,1139534415615606868),(214,106390194929471082820001809),(215,67102135271649454511538321),(216,4503162921708420250694875018789000),(218,15033172055),(220,96718751479049958212427805),(224,1040457423105220809),(228,711654512695975969),(230,316951036920097241479032029206),(237,1139531663682084916),(240,136354475016277),(241,981897982155931678),(244,255046177048793809618980880415),(248,106113543577652),(250,1044931881580167208),(253,95118829854772),(254,557135888794662531743066685492),(255,1139530566855147724),(259,7121132336868596826164),(260,8301823051074750234764),(262,16912687189),(263,106390195055573523063545888),(265,1697913688528707625),(266,9408852910117267636248),(267,13208332683068834390054),(268,95119098552372),(269,106115153993800),(270,869298642199683124),(271,16644022356),(272,125905424130100),(273,812120101421570639296444309529),(274,103366039732276),(275,125905692565556),(276,125905155432500),(277,139103522553943),(278,139103255052384),(279,477888985900894673508411973684),(281,16644833376),(283,1139534413736124471),(293,1139534965237276850),(294,76473007717344430653481012),(296,97867541938228),(298,8265010623869044310068),(300,6383325638612743233671),(302,1148557006959288372),(303,1116972980930379861),(308,16912687225),(309,6752301057431852613767),(314,307041168527758110209454997532),(317,8215069155850231684807248299835396),(319,869298642199978036),(320,89464347903039054343864345),(321,12483674284),(322,172881056634404904272801227475779668123673),(323,6004316231099598000573751083728900),(324,7646782893920575426404942403346463),(325,1004420922860011550),(327,12819341489),(328,285878490699169169980744263827647242681624896502857760),(329,702645111263600673),(332,12953460776),(333,125905154768936),(334,95118292983860),(336,10604191774),(337,1648378493358686257),(338,136352327442496),(347,103366039601204),(348,1148539963723669556),(351,117657945710616),(354,1261096416483418120),(355,8322211925),(356,16643981365),(360,12483698833),(361,106115557187636),(364,14647012062339038109700),(365,1139548157161881652),(369,106115557072948),(370,316951037916410611678642102313),(371,12282388532),(372,12550823988),(373,12013690932),(376,1017926779175133331),(377,77077544220446314779017268),(378,38690090668535231570845721),(379,846774597487591476),(380,103365100077108),(381,56825417196149820548546612),(382,846769649215381556),(383,842263300809064500),(385,626467482465473369121038606391),(387,139100906020916),(388,139100905775156),(389,139100905906228),(390,16710795336),(394,104465886683271),(396,12953534641),(397,38690090808125926412550152),(399,9335083923479846879284),(400,103366375276596),(404,1031430430359216180),(407,122105418783588687511167017),(409,96718788228421267818274845),(412,53802844239533690669473844),(413,1148557006153965620),(414,1139511321575858228),(415,1148524019664003225),(416,140200685862964),(417,103915527053364),(418,100616321007668),(419,38690090668519286236192788),(421,106115556941876),(422,1148524020133707828),(426,103363288014900),(427,1148518520964980788),(428,139100100599860),(429,1148557005885464733),(430,628941247772833425907936116886),(431,1135012671898640540),(432,77078245493983432576139348),(434,14905446628856175190060),(435,1139536612759470132),(436,8194885800189954724826600075165725),(439,96718788507646093580116000),(441,14093889002892771680311),(442,14093889002891899265055),(443,17046683769),(445,136901479268376),(446,106115691282591),(447,140200686117036),(448,16912449560),(449,85770296369245),(453,1693423836756500553),(456,1148557008703840308),(460,77077212143019243320066193),(461,1697914241036107814),(462,140203236565127),(471,14905446628856040898589),(474,15033376864),(476,10469974044),(477,97868145918004),(481,106115154313268),(483,138555176222816),(484,106115624075316),(485,108311694327940),(486,109411205955716),(487,116008275722372),(488,124804368744580),(491,99135754586083817758990406),(492,628942456624609314526714142745),(494,38688024583643434395549713),(495,125353989939216),(496,67704494910301063121977368),(497,6653432566578965862610439078215684),(499,15436906723),(501,5829873724570430832665),(503,125357748953253),(504,125358017388676),(506,16710795317),(508,139100905914420),(510,38387859308204417270284320),(511,1013428127752904905),(512,14942250052158476574726),(513,1693423836756254761),(514,16912425044),(518,139102583701558),(522,1040432131183157383),(523,1035945575865450695),(524,864791743836618804),(525,1121520016971981000),(527,1062963875161890992),(528,316951037510550711913650044960),(531,896316941429547060),(532,139101174374452),(533,12885893184),(535,9371810781188288839732),(536,139102583488540),(537,1148544910854865071),(538,465521675725584822268471689356),(541,13023869716791220813832),(542,17614096571487847502513097820594167829),(544,112709740839044),(545,16912687228),(546,14093889002892302229583),(547,113809252466820),(548,21270224038764377532685299455109603353),(549,21103948867120188807617410311779491865),(550,120406322233476),(551,14093889002892771729467),(552,14093884498192089227295),(554,12987084341976450572320),(556,11990775497364351410180),(557,77078356079878331449212980),(558,126034501605920164077404172),(559,74960337616120477553459252),(562,65803925516478511267096555111519371296),(563,1139535514053419196),(564,824242854582845524),(570,106115557081140),(571,1139537714687484104),(572,103366039478324),(576,16644866132),(577,1139536614974365860),(578,9408979007059281985743),(579,933483866832999959601661534249),(581,36573843402994766265679897),(582,14647043593583743614985),(583,71939277553794800009076881),(588,316949223900460359984586424337),(589,14942227534160608165904),(592,711652310518341665),(598,9335083938325132976273),(599,1013431426018943109),(609,1867901),(610,16644276252),(611,127007486189734),(616,8818579599613347905704),(617,38690312137562601367535647),(618,1139532215585316948),(620,16711360584),(621,8523395679932774531204),(630,140204511314095),(634,1148518521837371444),(636,2039880),(637,1139521219596877945),(639,3837386676580274069545),(642,4722938493354809761823),(643,995397782834733202),(644,139103724937380),(645,7674633752569565028492),(647,1031424930250530868),(650,123314344747336099095494722),(651,4564037390036274887210054280396934),(652,106390194929466135286456352),(655,626436047737679108764867158041),(657,626472621581226255008058835064),(665,138553499295951),(667,138553499295900),(668,671110017394835484),(669,314473343821889584590508974105),(671,871546361242029281760380190749),(672,140201625485471),(673,1031430429486719028),(674,6383334645262242160775),(678,14362288214),(680,1148557006959206557),(681,6936777507566152359988),(682,67102135271650004401569934),(686,1035920281392980052),(694,1376296),(698,1148557007630098484),(700,42373970163505269163197417732135321758),(701,7895918115861831000198),(704,106390195064580722184020041),(705,4685968444011913281567),(707,139101174472756),(713,1139540462862049332),(716,96718788228420167501291537),(721,123159664599136),(722,1008928926440464542),(724,9408852908468738433169),(725,1040457421494190213),(729,9150346253019401756792),(731,446504301385705541823836447525691807825924),(732,963876433397727284),(733,896316943107244164),(734,316951037510406578031393218585),(736,139102583455768),(737,14905541226988472623148),(739,100617059221556),(744,7969795168547397214260),(754,1589827299619561545),(757,139103322087612),(759,140204712665277),(760,1031422181135917108),(762,139652339056725),(763,1144050657679908961),(768,9187491959239500570760),(770,38388006895679902000078873),(772,1026900988382969941),(775,4575283477618826264620),(776,11437373174605322436639),(778,702640711069343769),(779,42374274389747311275926969380128694304),(780,38690090808144070837764128),(782,1697913690676453449),(785,127008962355252),(788,314466088827968227580324397073),(789,3568292112821534100119627774984186879459794973),(791,1135037413527748780),(794,869299192425750580),(796,139104865665144),(803,69823435981488475943780484),(804,4685909891719199383577),(805,1144045712428351662),(807,125354929758238),(809,140203370487985),(810,8302003220352303620249),(811,140204712779966),(813,125357211459648),(836,16643711061),(839,136904567357641),(847,1144052860663316671),(858,824251650810110004),(859,824242854582845526),(860,96718788372538105765634065),(863,1134978032718323796),(864,1612345848116158543),(865,77078208505924642261098548),(868,1148555359906357420),(872,4686036011201939824671),(878,581030878894547028),(879,14362280022),(883,125359358738517),(884,7674624745370176069774),(885,7674638256168252850309),(886,31133418915280303409061913),(887,1148544913941995703),(888,1823994134176776196),(889,1842008532686258180),(890,106390194929471083222999072),(891,1878051627853185044),(892,1148524019664019609),(893,1139508572796952628),(894,1860034479222349855),(895,3547447),(896,1860034478551121945),(897,99135717629532080812924953),(898,4722938493352326455321),(899,7969714099905276977204),(900,106390195064580722116526109),(901,136354743648341),(902,96718788372538105631416337),(905,3449113),(907,3514649),(908,3547417),(910,3416349),(911,8053899348),(912,1860043275114045481),(916,9408875425917187055816),(918,3350821),(920,981886983952621719),(921,3481897),(923,3547433),(924,16711868569),(925,1783483730447679532),(926,14942340130748496445506),(927,1819512527466643500),(928,1139531664621633588),(929,1139516820879081524),(930,31434358953969869062979592),(931,470472529852196690280275697737),(932,2150098845719558013830939430526982),(933,1139536614907257008),(935,1753174),(936,1026918033095172228),(937,3800421132487614603286),(942,3547457),(943,1040455222470844551),(944,3318085),(946,1062972121566273712),(947,983009019136208714960300400665),(948,127008962699471),(949,16913186940),(950,65289927291497307480203399),(952,77077322904563871630131252),(953,3449161),(954,140203236532443),(955,3514697),(956,1148557008301383839),(957,8449622213886123122823),(958,103364026327092),(960,80273342496852),(961,981897982156210240),(962,1134987379439861884),(963,262470492148165809933201719312),(964,1143994578694602878),(966,16711950489),(967,59848580340445931772117127),(968,986407080079646870),(969,108202661339699891323461673),(970,139104932274272),(971,106390194929461736971173917),(972,3514711),(974,38688024583643434395533329),(975,125354527105048),(980,3514721),(983,139105000005852),(984,124807187562548),(985,9408708775685859303577),(986,3800421132487614603289),(987,123708011438132),(992,123709487513684),(995,136349643087896),(996,684627416702812184),(998,8523251546600273862791),(999,140203236270257),(1002,1008886589873487968),(1004,657604719426961424),(1006,124834577959568931614744608),(1013,864777999537676313),(1014,6936696433976968110220),(1015,38690090808156166002499609),(1019,38387859321731161084379168),(1021,16644751446),(1026,136904297840664),(1029,38690312137562603045257238),(1037,5172583969358076896419974768468118),(1039,139098824826910),(1042,139102986289204),(1043,47153752236140336288874524),(1044,1013431976714281105),(1045,8412517030714137452596),(1046,139102986404013),(1055,9150598493085333971064),(1056,136353803845717),(1057,7969961827575354613913),(1059,711649014467035166),(1067,1148541614802854033),(1071,7969961801733610037300),(1072,8265145769249180598430),(1073,15368912980),(1074,8560050449807722979380),(1075,96718788228411921164140573),(1076,131404123218092),(1077,1117012568181407864),(1078,139101174235188),(1079,76473265998777562860855348),(1080,1139540463332327612),(1081,15237582618668124790857),(1082,1148544913673478303),(1083,4219236426774196490002951008534662),(1084,316951038063907982183596556319),(1085,711647910324084761),(1086,38690312137562600897765405),(1087,316949222756618084186019012628),(1089,36573843402994766265581600),(1090,131407143190700),(1091,139103656788055),(1092,1071986469190279220),(1093,125358687879268),(1094,136904567431321),(1096,702640713217089569),(1097,124805576818740),(1098,14093889002891697938487),(1102,139103590424753),(1103,76473265998790206305050800),(1105,15302574165),(1107,8301827554674377605256),(1109,824251650474549300),(1111,45943830283361617287807000),(1113,68009124797776953577947272),(1115,127008962617545),(1117,107),(1119,1148541615004549255),(1120,67),(1121,16644571200),(1122,8191322758108935544991),(1123,1148557008570015937),(1125,1116972980930379896),(1126,7674633752569565028488),(1127,15301812308),(1130,7933045821429597528223),(1131,972864940955279495),(1132,1144037465621373086),(1133,1139511321576022068),(1135,9335174022963137814628),(1142,7121168376110976262229),(1151,316951037030912844148962156569),(1153,15302656096),(1155,9335183005420361007156),(1157,138555177074784),(1161,16711860310),(1165,869295345343234198),(1170,10920940888539839766533),(1171,9408956492909435781240),(1172,100616455241780),(1177,1035927981732978822),(1178,1540287703718486089),(1179,933445177480538992479193014303),(1181,104465886789684),(1182,1148557008100057140),(1183,6383316631413488566420),(1184,140204712845519),(1185,2629913),(1186,1148555359772344495),(1187,103366375022644),(1188,3383639),(1190,3383607),(1191,140204712501300),(1193,2287643980713353723924),(1194,140204712902876),(1196,139103657705574),(1197,8560320698774203703348),(1198,689132664724553756),(1200,8412562074958359232564),(1201,140204712960220),(1202,3383679),(1203,103366375145524),(1205,792320315454780923692930375697),(1208,130300450209876),(1209,139654620758101),(1211,125907840344228),(1213,1139542110049198132),(1214,140204712665140),(1215,16644022392),(1216,977347096280104984),(1218,104465886666804),(1219,628942455813065188917571141684),(1220,2031741),(1221,16913465468),(1222,316951037510550711912844738592),(1223,139098758209588),(1224,564567155770944674382266662964),(1225,1967626492090101596012872405868561),(1226,1148518522240098454),(1227,3416405),(1228,17047683198),(1229,16644292638),(1230,1031424931592904756),(1233,9187491976835109216406),(1234,2040039),(1235,140204713017532),(1236,1031422181739896884),(1237,1031417233669251124),(1238,14093889002891697987639),(1239,968384434159108228),(1241,689132665597231156),(1242,9408636702147627589684),(1243,1139536614906896436),(1246,972865490711117959),(1247,1144014920733589556),(1248,139103590645948),(1249,139104060145843),(1250,77078356052838589326934068),(1251,5608481308422950846488),(1252,9408623198495705374772),(1253,8412517030714137411636),(1254,103364630306868),(1256,725163659089313856),(1257,77076068480920418014887988),(1258,58035486799474759088373812),(1259,1031427681043161140),(1260,1139536613296578748),(1261,689132662241525788),(1262,105015844151461),(1266,1139500876215558196),(1267,140200551833772),(1268,1044941227764777096),(1269,9408979012007419437108),(1270,3383655),(1271,1139541563179573456),(1272,139102583504926),(1274,1139537163924209766),(1275,6003989429740413057247955105660964),(1277,62870636653085369849487496),(1278,693321382779867144933582512148),(1279,1139516820409262233),(1280,38690311993429820635922464),(1282,2596405940442917354560615908376584),(1284,9335115471767049961629),(1289,106390194929467234999345183),(1292,140204713033950),(1293,4722938491703528972326),(1294,15302311990),(1296,3449129),(1299,129757876101284),(1301,96718788507646094117044256),(1302,62871706505693199774892168),(1305,1867897),(1314,8264843959344669401113),(1315,140204578291884),(1317,31133049917330841174982676),(1319,1787965337157812228),(1321,52896666541324006669254792),(1323,1017933926738911410),(1332,139653278580821),(1333,1139538264443338916),(1334,16711680064),(1337,71333560125763489279221905),(1338,1445725303736819750),(1343,3579051193653321211926),(1348,130857722839121),(1349,10330424401798990340103),(1351,140204713033918),(1355,10330505466592283009046),(1360,7674624745369370738828),(1362,53199193175658590463164552),(1369,2040009),(1372,1148539963052540076),(1373,113260906135695),(1375,89464347903039054343880729),(1376,1139540462795194525),(1377,2040037),(1378,16711950551),(1379,227054990180374),(1382,1144019871287582878),(1383,963857191877664901),(1388,9150553435095270719608),(1389,1035925232349929606),(1391,112163609419925),(1392,711616575517696023),(1395,136904567431369),(1400,16711950537),(1402,8486452634044358377606),(1403,995397782700515474),(1404,972869339471618183),(1406,869295345343234214),(1409,59847953106111429574983815),(1413,69520245214845787398537369),(1419,77078356052838589796892830),(1421,140200551743647),(1427,2064505),(1428,139105000005820),(1429,8302003195060381991048),(1431,9408911461310067622054),(1432,314467903397401870129397424169),(1436,1148555356685082799),(1440,1062963874087960751),(1442,127008962560166),(1444,824256598411124871),(1445,1040432131183132807),(1446,1130533264211607716),(1449,9150553421901131186296),(1459,8301827554674377588872),(1461,4686035992508765560854),(1468,6494006103054195196039),(1470,125354526810136),(1471,85772108734599),(1476,3579051193653321211912),(1478,140202632208556),(1481,1148539962448511135),(1484,453139858071396603970599354503),(1485,532369531816794499237045960839),(1487,1121519466880499864),(1491,10330613566177009647636),(1492,140204712902846),(1495,711638565750562871),(1498,1130522268155822230),(1500,13208364209916567019561),(1501,106390194929469983308652561),(1504,38690312137563702892675104),(1506,38690312137562053155471392),(1507,1396149973036507155),(1508,140202632265903),(1509,9150589481488032718968),(1510,106390195064580722116960288),(1517,92915846799445),(1519,1396185707835744278),(1520,138555109081173),(1522,1720445434922934319),(1523,9408884439714182586569),(1527,1148557008100057247),(1531,8781713156154645151889),(1532,1071983720276877513),(1534,115465402857555555510771744),(1535,140202833731774),(1538,1026940575633997924),(1539,1148555359436914878),(1540,9335169515514481582200),(1541,1139536613296603300),(1542,1148544911861424294),(1543,7932955736241568268447),(1544,1396146123605008409),(1545,140204712927439),(1547,140204712960188),(1548,1148548761964232863),(1549,14905446628855839596585),(1554,119688342092277903713206338),(1555,136354743689336),(1558,16643981413),(1559,2031844),(1560,1139540462862303419),(1562,8302030215556687446044),(1563,140202632290476),(1564,8523220018653901873302),(1568,972895731106570390),(1569,2596462895357311828762590961721369),(1572,136904567431383),(1574,1117012568382709880),(1579,139103590383803),(1586,96718751587136349269319728),(1590,122408425186410819356295234),(1592,9408852908469007302810),(1594,16711876777),(1596,140203236565158),(1597,1040449724912705683),(1600,2039977),(1607,8301940157310452310151),(1613,129757876101316),(1620,981897982155882520),(1631,4686017978110256078873),(1635,1040457422434017446),(1636,8301827550826086908040),(1637,1004404982089474194),(1638,140204712763580),(1641,140204712976574),(1643,1130525566690705558),(1644,106393626131956834530500640),(1650,871548175516229443590220685337),(1653,112163609419941),(1654,1139538264174731440),(1659,89464348038143194538647559),(1660,1396172513025007638),(1661,1139538264443027620),(1677,1144031963700273247),(1679,1013429776952729733),(1687,9408965508355497320620),(1690,1121515609998917656),(1700,9335115473968086614172),(1701,1697904892972556313),(1707,119687567288493311217205314),(1717,972865490711109768),(1718,1396172513494884393),(1719,140202632143007),(1723,8486358058452854882472),(1729,1860043277261791305),(1731,13909417045358889328681),(1735,725166961448943632),(1737,5608458752490387791896),(1741,105015642783903),(1747,8264965591174996852832),(1748,15089819494548301324294),(1753,9150409306713055330424),(1754,9150287705672744869909),(1756,9371648634557662142485),(1758,55314223014629288371585052),(1761,4686035992508765560857),(1763,824244503850426503)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755933 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x954020808704d1 0x942020c5b9040e 0xd02028c0e905d6 0x554017408782aa) (w 0x161c4b38427024a 0x60e194893a805f 0x23cc3f886d70931 0x144c10081b711a2)) (q (w 0x10401b886d0e82 0xde33984430b0e 0x110c01b858709f5 0x110c4be86770ce6) (w 0x50451940378ce6 0xde01b86730886 0x37e28e887d01bd 0x8842ff85b304e5))) (q (q (w 0x23bc16f870b1356 0x30b20a0c0371902 0x11845a04207806e 0x187c62b8d490742) (w 0x7b40178207122a 0x21b44ff83bd0e82 0x1b4c22185870852 0x504020857d0b72)) (q (w 0x2162017c037125e 0x27fc0f6883901be 0x24bc020842910da 0xbe01b88ef005e) (w 0xf141df82e913b9 0x1cc42f88ca8083 0x3a43be407389de 0x5064bf844281bf)))) (q (q (q (w 0x1fe2017c037005e 0x4942e342078e0e 0x46409188ca84ab 0x99e174832a8233) (w 0xbe2dc8739005d 0x23bc33e897d0885 0xdc2dc802f0e72 0x26d44fd89c8805f)) (q (w 0x41c4774037919a 0xa7e1138c2684e7 0xef2166c669056d 0xb3e1bf82831672) (w 0xb344be8443053e 0xa7e15b82e905f2 0x197c2d2847f0979 0x19fc60243278d8e))) (q (q (w 0x18f4328851108de 0xa540ba83270d8a 0xef41b08537052e 0x4e41f787b3067e) (w 0xb3c6408ac312fa 0xa7c34586070ca6 0xadc33782e905d6 0x1dc4166802f0996)) (q (w 0x25f4134413985f2 0x152442541398272 0x1b44484417591ca 0xada14bc84f1136) (w 0xa7e17c80418082 0x216441c852110f9 0x19cc167c6d31142 0x7b40fc88f3052e))))) (q (q (q (q (w 0xb9c0178139053e 0x4633b8010852f 0xa5e01784cb052e 0x242442c810d1015) (w 0x2ca42898a331142 0xb1c01688f30d5a 0xb3417382970886 0x4e414f81ed036e)) (q (w 0x24ba14bc2b7005e 0x7a2193c909059e 0x27d440f840d0472 0x269426588df0f2a) (w 0x2f020f4c56d0d0a 0x444490433f8da6 0x436452885d021a 0x44668d8105067d))) (q (q (w 0x43408888ed13a1 0xef41b181e90886 0xba42b6868d0632 0x3204561815109f2) (w 0x7b414b89a5056e 0xe8c14f81b703f2 0x43609c802f0996 0x225a09cc689005d)) (q (w 0x546477884b0da2 0x1020f4c673125d 0x10617c810d040a 0x110c0a8834111e5) (w 0x1e3410280410b0e 0x132c3c68011005e 0x15e2086c7b7005e 0x13b42d286990c5e)))) (q (q (q (w 0x5465618bc90c7e 0x87a0fcc21d0081 0x132c23a837f02a2 0x161c22182e3005e) (w 0x1be40fc810d0082 0x54602082d30632 0x213c41981bb0fe5 0x6fc08841bb8392)) (q (w 0x132c41788f301f2 0x7c431a88e506c6 0x161c221834b005e 0x2b40a8810d0082) (w 0xf22056c1f90402 0x7b402082e306fa 0x72613f8040837f 0x161c221834b064e))) (q (q (w 0x6fc0a8810d0082 0x4445d7889683e3 0x2172088c4cb0cfa 0x44445287fd1326) (w 0x6d42658d1b0706 0x6fc0dd81f109f2 0xd2c0178151015a 0x43402085870886)) (q (w 0x2b61bd88ee8083 0x724020813b03f2 0x43610283c28083 0x43444b823704d1) (w 0x1e34139410d8cee 0x502086c10d005e 0xbc265807f0c72 0x41c017411189b2)))))) (q (q (q (q (q (w 0x1b7406482688283 0x23bc472889702a3 0xbc26c81110282 0x23ba088c41d021a) (w 0x25c44d341418cea 0x50433984430b0e 0x17940d6414191de 0x7b4100884b0fe2)) (q (w 0x151c339844310da 0x23bc36e814111e6 0x434472811111a2 0x5543464111805e) (w 0x506088804110da 0x7541e48363067d 0x21f442580f903da 0x50422181050da6))) (q (q (w 0x23944ed80ed0a8e 0xe444b802f021a 0x1a3207cc0410222 0x44407c88f3010e) (w 0x21e01781070082 0x9c41108247121d 0x1c404382df13d2 0x17742f1822f0ada)) (q (w 0x173c02080e901de 0x1c6038856c81f3 0x9a2082c2e70829 0x1c7c46880f90606) (w 0x23a40828897005e 0x4e402089b3010e 0x1d7c0a888e481f3 0x23a4082889701f2)))) (q (q (q (w 0xbc09c89b30e3e 0x23a2020c0870082 0x132c4fa84430cfa 0x21c02089a50d0a) (w 0x106341802f805e 0x10602083f5005d 0xba043c26f0ad9 0x31ec32340f98cf2)) (q (w 0x118432f410589de 0xc3c11e8342821b 0x1dc057411185ce 0x45c15788470116) (w 0x444585830f0242 0x5fc1a189e709ea 0xb9c15b835705ce 0x209c07683570fd2))) (q (q (w 0x294a09cc6b30602 0x1f244e4808b0042 0x271c09383450776 0xb9c4c2893b061e) (w 0x20ac0574141872e 0x1f940a0829282a3 0x72c0ef81390942 0x134209cc1b703ae)) (q (w 0x20641738c1917b6 0xd7c6bb4141872e 0x203a0d6c2e708f2 0x204c09888110282) (w 0x5061cb893b0272 0x32a4059c4b10165 0xabc366855b0aca 0xc5c56d82530562))))) (q (q (q (q (w 0x94c18941bb85ce 0x1ffc17381bb072a 0xc841468b988377 0xb9c4f3817f011e) (w 0x12ec516800a837f 0xa0c133817117fe 0x9241a18259148e 0x6fc18b803f008a)) (q (w 0x5c63ff82e70376 0x2bc44f3838f0075 0x203c33b881d130a 0x50440081c70fca) (w 0x10d201dc1391026 0x9e40bf808f0fda 0x2ae42c781fc8377 0xb9c346830f056e))) (q (q (w 0x1a320dfc10113ce 0x107415f881d1302 0x2263e480890256 0x8417b82090685) (w 0xb9c0df80890116 0x32a2044c1bb1026 0x28e34c8a470146 0x2b3c04985611a5e)) (q (w 0x28c10a8d2e8127 0x24c3e480c7031e 0x271c0dd80890156 0x204c0db81710076) (w 0x1f940de87ff0272 0xee0a08801038e 0xa0c3e480c704cd 0x8f40dd82fd059a)))) (q (q (q (w 0x274c031893b0222 0x9aa031c7ff138e 0xc3c4f382d50432 0xec031824300da) (w 0x20040de81c70fca 0xee0db82e70282 0x20c4031c1251655 0x20bc41b88330046)) (q (w 0x8c031884c80db 0x6f442788551096 0x9dc10c804f00da 0x3322011c081036e) (w 0x1f5422382e11576 0x3bc45540638102 0xc3c08b806300db 0xb9c01189e709ea))) (q (q (w 0xec35a83570272 0x1f640e388468047 0x45c074841880c7 0xe8c03680630113) (w 0xec01186b506ae 0x18e27b899a8047 0x171c494825315f2 0x18c383406d86ae)) (q (w 0x1b40908117108e 0x74c0de884f0fd2 0xec1ab8139036e 0x19ec42840638046) (w 0x45c1c088470a1e 0x208c03688db0242 0x232a036c357109e 0x1c1c3f84093840e))))))) (q (q (q (q (q (q (w 0x1a34049867708d2 0x1c2a051c1170242 0xe0433988ef021e 0x53c27b84c511b6) (w 0x18c03681c70146 0xec0db81390046 0xc3c5528d768147 0x6ec03b89e71616)) (q (w 0x1fcc3ea80ed0116 0x48408b80a31066 0x1b40e3835705ce 0x4e401d802300c6) (w 0x13dc262406d836e 0x2be40ab80ed1066 0x171c4948253007e 0xec011806300da))) (q (q (w 0x24ea011c1b70272 0x70c411803b872e 0x78a031c023039e 0x1b342ad85650166) (w 0x2b6c1ca82af0562 0xc4c173881b04a6 0x18c40d887b036e 0x1b601181c305ce)) (q (w 0x2c252809d1541 0x27604785270a5a 0x2740c88ccb1051 0x279c1c7817f011e) (w 0x24ec00482e71036 0xb9c40d887b00da 0x260318023036e 0x90c14e80eb108d)))) (q (q (q (w 0x265418984f513a6 0xb9c03180091276 0x213a004c0230386 0x70c0ee80090076) (w 0x14f43a340098046 0x26a404f81508077 0x4b41738adb04a6 0xc3c6d3808b01e2)) (q (w 0xbf2031c39705ce 0x369c1cb80630222 0x18e41987f3109e 0x8f44e482190641) (w 0xe5c1738111061e 0xb9c2688c1880db 0x24031806d072e 0x7640ee81c3039e))) (q (q (w 0x38a036c1b70046 0x63c63881e30aca 0x211c2bd80c70196 0x28e4c2809d959e) (w 0x23c05789dd0641 0xf44f3838f02fe 0x27604e80a30086 0x27461a867d1095)) (q (w 0x16a45ff84ae813b 0x211c07881bb13ce 0x21ec04e812b0266 0x73c004806300da) (w 0x4ec0ec81dd0386 0x2e4a036c1b70046 0x7ec1a2409d8ad2 0x9f457b83988147))))) (q (q (q (q (w 0x28c33e85388157 0x20ec2b480ab013a 0x49c42b800f0ef2 0x1b430a8823025a) (w 0x70c0e7800900c6 0x6dc01181d903ba 0x1b22011c8750013 0x634166873104f2)) (q (w 0x10cc0278343004a 0x18e06282e701da 0x5fc3988095117d 0x19944f3838f0d8e) (w 0x12402585cd165e 0x18dc3ba8063026e 0x1260118009036e 0x17cc2dd88651155))) (q (q (w 0x12412282e7181a 0x24fc17c40498012 0x12e1ca89e70686 0x63c3f58d931001) (w 0x1b342ad8565001a 0x12c0d083430c8a 0x30408b80c705e6 0x6dc1d182e70092)) (q (w 0x1260118009018a 0x12e0e781bd1001 0x18e02583eb0ffd 0x244d281bd0989) (w 0x244d2899b0092 0x1a6c36740498046 0x63425785070c86 0x1b32036c08b032a)))) (q (q (q (w 0x1b603683430c8a 0x25640e8673115d 0x244d286b30386 0x124092804b0afa) (w 0x279c036404b8046 0x211c43d80f10376 0x4cc031804b1002 0x12409285610256)) (q (w 0x8e00481b70046 0x128442781c31025 0x12e09281310093 0x8c4d281dd0465) (w 0x1e7c40e406d8012 0x2406289a500da 0x301c1c7850680db 0x14cc0128861031a))) (q (q (w 0xd0c02782cd1322 0x236c076843305e6 0xb9c0368357022e 0x12c00480c5036e) (w 0x75c007404b8046 0x72c411406d8faa 0x6f4419409d83ae 0x4ec1ab809d07c2)) (q (w 0x12c01186b30602 0xa4c52288128147 0x8c02580a30157 0x18c43a80aa8047) (w 0x70c4cd404b8012 0x2540048875134a 0x244d286b30afa 0x1f2204ac04b02f6)))))) (q (q (q (q (q (w 0x1f9404782fb0aa6 0x5ec40989c703be 0xd0c02489c9036e 0x1f5407885528147) (w 0x7743f9808f05f6 0x27241a180a303b2 0x1241cb87cd1872 0x6dc173804b012a)) (q (w 0x1062025c0090046 0x8c20c409581da 0x6f442340a38746 0x2be07780e9001e) (w 0xd5c20a80950146 0xb9c00480230096 0x6f44cd40238746 0x1fa2025c4f7098a))) (q (q (w 0x208c42381d300ee 0x3c03b87e68147 0x45c05181bd038e 0x6dc0ad89bd02c2) (w 0x371c57c8312801f 0xb9c025800f015e 0x19dc3f8400f836e 0xb9c5a4404b8ff2)) (q (w 0xe6a051c00f023a 0x1574468868707ee 0x238c477812911d2 0x2c0c3c782310022) (w 0x13140e9804b0136 0x195420b80a30c02 0xb9c0538b4b191e 0x46007811d036e)))) (q (q (q (w 0x11343c6867710d5 0x3a44d98441088e 0x474008841901de 0x9a2007c3a3001e) (w 0x1062008c00f11b6 0x3c07683a3023a 0xe8c076842e8147 0x24a053c00f0046)) (q (w 0x24e0db8859038e 0xa82057c67708d1 0x2bc03b804b038e 0x45c0a9878d0126) (w 0x24e05180a70242 0x4442c8145125d 0x55c0b080f709ee 0x3b422180a30126))) (q (q (w 0x8c0db800f11b6 0x236c5b583c6801f 0x72c4198909121a 0x460078023037a) (w 0x211c287809906f5 0x3dc09d801110b2 0x1b7c08b8121023a 0x72c4234011824a)) (q (w 0x8b413440938faa 0x3c00881250396 0x24c28780110c9e 0x3c08e8121022e) (w 0x1fcc0e988328023 0x842e3804f1122 0x6dc077815700ee 0x26fa03bc011001e))))) (q (q (q (q (w 0x832049c0110046 0x2e6a04cc8e5045a 0xfe419082dd052a 0x24246cd86730886) (w 0x26406684f11276 0x24c074806d11ae 0x25441981d30fe6 0xe8c0db82e7109e)) (q (w 0x24e03b8011001e 0x20e427881071061 0x224403688d712ba 0x3b407489db013a) (w 0x26fc0eb8077001e 0x1b601180110126 0x72c41980ed137d 0x3c008806d037a))) (q (q (w 0x70c04b800f8046 0x4cc2e381da8023 0xc24190884713e2 0x216c61a898f067a) (w 0x46008867302f6 0x1e040968b490161 0xa740bf808f05f6 0x5bc0c6406d85ce)) (q (w 0xd0a03bc08b06aa 0x1e0404580770a16 0x24ec09681270a72 0x1b60bd806d1b36) (w 0x1b2049c03f0161 0x6dc02584bb0cee 0xafc0ec80110d0a 0x2674519406d801e)))) (q (q (q (w 0x1b4098893b1b36 0x7743f940118022 0x77c409406d8fca 0xb745cd409583b2) (w 0x27617387c90133 0x2740ee80990fa9 0x24ec6cd829d011e 0x6dc173813102d6)) (q (w 0x4404a806d0092 0x7742d14099801e 0x440078099057e 0xc844ee8b788023) (w 0x3ac1a1808f0faa 0x171c6cd838d01e2 0xb9c49d89bf0626 0x2de43a883208133))) (q (q (w 0xd0c4ce808f0a8a 0x171c6cd80f1138e 0x77449d89bf0626 0x8c0db82e70132) (w 0x254036804902f6 0x294c187408f801e 0x22c6cd83430042 0x861dd82b704a2)) (q (w 0x5ec17389c70f92 0x369c07880208133 0x4b4093809903ba 0x12404a806d011e) (w 0x8600781b705ce 0x12604f808b0411 0x1246d98af10a2d 0x27c096823d054e)))))))) (q (q (q (q (q (q (q (w 0x1261738393061e 0x35da036c0f100ed 0x320433881ff0d3e 0x110422383d1134a) (w 0x1b46d9844d079e 0x4b409882e70686 0x2122024c049024e 0x15b44b08ae71496)) (q (w 0xadc06889a510a6 0x19fc1ec406d85ce 0x2b34163806d13ae 0x211c0998985109a) (w 0x70c42c884b139a 0x8400880230746 0xb1a036c34301ee 0x271c099881116d6))) (q (q (w 0x200441080ad056e 0xb9c07b817b00da 0x4401080490686 0x1de00781b70046) (w 0x22e42c81c31039 0xf44c289dd114d 0x1b4423827d0086 0x70c4a38321139a)) (q (w 0x6dc01180210092 0x21da036c00f0022 0x12ec57880b5007a 0x6dc15982a91902) (w 0x2b9c28b408f801e 0xb9c42380c11396 0x12dc20d8d1e812b 0xabc04a86eb159e)))) (q (q (q (w 0x26141878111054e 0x70c0368343011e 0x84024808b05ce 0x3c00881b70046) (w 0x37456184c280db 0x1da047c17b0336 0x10c01e89851166 0x1b4045808f0006)) (q (w 0x3c00880210092 0x203201ec1b70046 0x1cbc57889ed042e 0x1754161823104c2) (w 0x84440a856d061e 0xd142f888ab1b36 0x20444e387c90776 0x2004098812d024e))) (q (q (w 0x1f944d281c7102e 0x5ec00782e7103a 0x10e01e80210022 0x1fd4578867f0315) (w 0x49c3ec80f10be2 0x21ec3fc8131025a 0xb9c01e804303b2 0x1fc201ec0210022)) (q (w 0x24ec6cd899d07be 0x10e01e81d910f6 0xdec6cd899d16f9 0x1f9449d81c71002) (w 0x440078043103a 0x2b0c3a84043807a 0x90c19084bb016a 0x271c1a1803f008a))))) (q (q (q (q (w 0x26fc18985c701e2 0x8c0db82e7103a 0x84008817b001e 0x24a024c043007a) (w 0x2b0c1298987004a 0xd0c19084bb1902 0xb9c4d283130b8e 0x8401181b70746)) (q (w 0x2c2012c043007a 0x6bc18a883f0122 0x12ec04d86e91b36 0xa744e688ca80db) (w 0x24ec1c98d9b0686 0x70c012885900da 0x8401e80430092 0x2072008c1b70022))) (q (q (w 0x26fa010c839039e 0x18c096802316fe 0xee2011c00f0022 0x28ca012c1cf0022) (w 0xe041fc8321044e 0x171c49d8d9b0ce6 0x18c01282bf0262 0x2bd2012c00f0022)) (q (w 0x4c44d184e918ea 0x3204129403d934a 0x269417383130b8e 0x23400f81b08087) (w 0x27540d481a5034e 0x17040d6835f1b36 0x49c3e484791902 0x74c3f2803d0086)))) (q (q (q (w 0x6dc1d182e70ffe 0x269401180ab00c6 0x3c00880250042 0x23400f8b66807b) (w 0xd7c6cd89d5051e 0xe8c1738479035a 0xc4c2e38252803f 0x269400f404385ce)) (q (w 0x32044d280431b7a 0x31d4021401f8862 0x185400f813109d2 0x844d2803d039e) (w 0x18c0558023004a 0x3e00781b70022 0x2822008c6730701 0xa24343401f8c82))) (q (q (w 0x17f44f740238a9e 0xdc42694025896a 0x10e3b3873a807b 0x15b2024c6090f01) (w 0x13bc42140638c16 0x1de34e817c80db 0x1db2045c6d70e09 0xe24276408d89de)) (q (w 0x24e10782c6811f 0x2bf204ac6db12d5 0x1b6c47f409985ce 0x27619a83388137) (w 0x21e204fc6db0a09 0x17640b240a38daa 0x2ae353886e814f 0x15b2057c2d70ad9)))))) (q (q (q (q (q (w 0x180c2b640b18432 0x2d62ff856c8167 0x15b2060c5f30ad9 0xb2c2b640c78bf2) (w 0x206040856c8197 0x15b2042c0850ad9 0x1d42b6407b80f6 0x38e11e856c80eb)) (q (w 0x15b2075c23f0ad9 0x91c2b640f18482 0x446121856c821f 0x93a08bc26d0ad9) (w 0x95c129412784ae 0x169c2fd825e8253 0xf2c1e880490c3e 0x1e0433e87850f02))) (q (q (w 0x13bc04284368093 0x1a42488036825b 0xde0bd8d8f0102 0x1712034c2ad024d) (w 0x1e241e88637079a 0x44402440818182 0x139421684de8223 0x16bc1f28bcb024f)) (q (w 0x4de2d783e916a6 0xa0a09cc54f1885 0x10e2057c0af0196 0x1220a0c08500c6) (w 0x516006800b000e 0x35ac0af81210091 0x48403880488243 0x103c08785ca8243)))) (q (q (q (w 0x197c00b806282a3 0x24cc04340178cc6 0xa6c1a2415383ea 0xb041b2830482af) (w 0xc3c147811682b7 0x58623e841e82bf 0x2620b2c76509c9 0x266171847501c6)) (q (w 0x1aa41fc84611289 0x5be3498625199a 0x5da0b8cc1707cd 0x5bc1fc87830c7e) (w 0x305c33c85ef1282 0x33320bec65b02f7 0x6360be817f8bde 0x15ac5d486790675))) (q (q (w 0x5f40c6800d031f 0x2712006c9410092 0x1c2b5824b186e 0x19e42ba894f02de) (w 0x340bd894107ce 0xed4371802d0a9a 0x1f3c08686b0831b 0x1c312865b0bde)) (q (w 0x340c6863702ee 0xb42a6817b1282 0x2a003c3b50dc6 0x1c4a0817f031e) (w 0x15340be802d0a9a 0x1e1da86e3005a 0x2e031863702a1 0xfc14180b103e9))))) (q (q (q (q (w 0x19dc35f400d81d6 0x11da003c3b5000e 0x187c44f89c113b2 0x59201fc89d0bce) (w 0x1c479406382c2 0x46a003c3b50dae 0x1a075c0c101e2 0x2c411240078cee)) (q (w 0x12141bf80010cde 0x3c62c38657118e 0x4363e589ed1771 0x46e29585250289) (w 0x5462b0894112aa 0x596016854d000e 0x169c5358ced19d5 0x1ebc1928665015e))) (q (q (w 0x5ee05a861f1382 0x59636c816506ed 0x22a40028029112d 0x5f64168b8c8053) (w 0x1c0b286770051 0xa6c0558cfa800f 0x187c4444165816a 0x2d414d85ae82ff)) (q (w 0x1f43bd8048831b 0x1e0038b2680fb 0xc82006c00d022d 0x171c27a83f90162) (w 0x174409040b1824a 0x3bc088411785ce 0x3be04484191252 0x5c2088c1b511e9)))) (q (q (q (w 0x271458b8671060e 0x5bc0a2856b097e 0x1a4c4a080b10aea 0x53c0a581168163) (w 0x3be0ab80ef0112 0x45e00380b50c2d 0x2c2090c16f0289 0x1ec02440b18cf2)) (q (w 0xbfc065800d03ea 0x14405a80ed009e 0x2c4593404f8536 0x279c01d822a8163) (w 0x253c077893d05ce 0x175c08b8a328077 0x1fc401b882e81df 0x212c07781df03ae))) (q (q (w 0x1f444a486fd0eee 0xec44b86870f96 0x4ec2eb80070cf2 0x23a40588b2711c6) (w 0x2c9a01bc67711a2 0xdc40781dd01de 0x10ac33b88d111d2 0x46c0bd4037876a)) (q (w 0x2c9c33c845b1282 0x19e401d40b1806e 0xee593889711c6 0xec47180270809) (w 0x1de45708ac68077 0x352c3e58897164e 0xfdc01d880f0716 0x234447480b111c6))))))) (q (q (q (q (q (q (w 0xde01b80070cee 0x132c12e80f10289 0x140c4078729164e 0x1a144728679005e) (w 0x2c9a01dc677006e 0x19dc01d80b18052 0x28ca01dc0370746 0x225a04cc0990212)) (q (w 0xfdc2eb80990fde 0x234447488e3101e 0xbc01d80070cee 0x5f201bc0370cf2) (w 0xd6c0a2856b0a52 0x7d201dc9410aa2 0x75c29f40998196 0x3c60728b2681df))) (q (q (w 0x136043804d02a5 0xdc33c80f11465 0x3c62b58144806f 0x5d40e284550025) (w 0x4e47288eb1096 0x21409683e90209 0x331c087840b018e 0x41623b8962818f)) (q (w 0x25040b781770289 0xa0c1748250821f 0x188c14d80eb02ba 0x20208bc0c10b3a) (w 0x3ac5f3828305e2 0x188c14d88b70b56 0x2c06086b30b3a 0x20660981208017)))) (q (q (q (w 0x28ca060c10f164d 0x3ae5938037020a 0x1bf44258391164d 0x3ac0058a32820b) (w 0x1862005c0370cf2 0xde0038883065e 0x3dc1f98cd70d95 0x35b467c848706c6)) (q (w 0x4a2075c7d30dfe 0xba452b4121855e 0x89c3168a72825b 0x1c9c143414b8612) (w 0x2de49280b7027e 0x24ea090c0450241 0x5bc0784125824a 0x1a2078cba91282))) (q (q (w 0x2052034cc79073a 0x18fc1fc414f805e 0x2e9a0abcc17021e 0x230437880d501f6) (w 0x3ee0a788ac81ab 0x212c41783630665 0x2fbc01d893d1752 0x5c638687f0829f)) (q (w 0x19dc44b814f164d 0x1c34387d30eba 0x23c433c816e829f 0x15ac0a286730cee) (w 0x4320a7c14f0ae2 0x1a1c5938a190c62 0x84a086c0070016 0x1a1c086828b06d6))))) (q (q (q (q (w 0x2c33b86b3000e 0x43633b88e9029e 0x115401b86c10935 0x72c50989350d72) (w 0x2ea4425817506c6 0x23944758bef127a 0x1d7433b88e311d2 0x1f2c4f689490fa6)) (q (w 0x43434387d10f52 0x225c59380070016 0xb4454440378cee 0x189c42587f11426) (w 0x1b144f383970d72 0x20920a7c363071e 0x19e431f800919b2 0x19dc478814f151e))) (q (q (w 0x1f443d487d30eba 0x14f4003800b0d0e 0x239444b80370ce6 0x26086867711c6) (w 0xcac66681730289 0xfe458d854105d2 0x35bc33c894f05b6 0x2437e884b0d26)) (q (w 0x238c00386870f96 0xde5938677021a 0xcb418382d102e1 0x3944738ccd002e) (w 0x2c00386250cf2 0x1f4c3ae867711ca 0x2c9c25587cb13da 0x15dc6c1814511a2)))) (q (q (q (w 0x212c01b853d0ade 0x1a1c3e580090dfa 0x1c474810d11c6 0xec41740098cee) (w 0x53c42588e30666 0x334c50c8363072e 0x1ea459386370186 0x1a1c3e987d10eba)) (q (w 0x24472800b000e 0x238a00bc677112e 0x2431b86770182 0x1f2c33c81050cf2) (w 0x2433b80070d0e 0x156c49e4009802e 0x2433c8b270102 0x68a00bc677112e))) (q (q (w 0x184442589eb0a82 0x19e44a7815111c6 0x1f4c37f800b0472 0x20201bc67711e2) (w 0xdc47487750cf2 0x1a1c004867711e2 0x263398017000e 0x177c47386790189)) (q (w 0x2c00485d911d2 0x334c59340178cee 0x239c00b8069006f 0x242ec88e90bbe) (w 0x492004c6770016 0x2445483850cf2 0x19c16240178cee 0x19e403f83c3069a)))))) (q (q (q (q (q (w 0x1f4c38c8017101e 0x22a447485d90d0e 0x1c00586770012 0x2407c88a8802f) (w 0x67c1a6403b8cee 0x4c33c82b90786 0x5c471803b101e 0x1f2c4a487d30e32)) (q (w 0x176434387d10f52 0x19dc00488a911d2 0xa2a009c0070016 0x1bfc35980eb1822) (w 0xec40782390fa6 0x1c33b85d90d0e 0x1c0440740178016 0x8e400b88e30076))) (q (q (w 0x1a1c3e58013112e 0x2c00388e90bb2 0x1a446740138cee 0xdc33b80130016) (w 0x1bbc519400b8026 0x2445480130016 0x19dc00480b10cee 0x2e4388a6a8013)) (q (w 0x28437485730aa9 0x4e0f28131094e 0x1d6c38987a90205 0x18cc4c640178eb2) (w 0x1aba01bc54b0926 0x1eec0b3403b8cd2 0x64c3ad40698f5a 0x1a2a03fc1d70372)))) (q (q (q (w 0xbb418840818166 0x239a050cd9b0506 0x2b040a240b19586 0x562059c61f116e) (w 0x2c416440c183ee 0x27f2058c6830d02 0xf02061c3b11286 0x21aa072c1e7070e)) (q (w 0x3ae62084df0a1a 0x1761ed805d1711 0x4c07cc7910289 0x58406b84dc8027) (w 0x27045948c090cce 0x35e1a9861f113a 0x23143378121062d 0x2b02023c1b3008e))) (q (q (w 0x101c0a041038c3e 0x2452082c4ef093e 0x4c402341038206 0x8d45f28264808f) (w 0xe601c8896821b 0x2a2090c27311f9 0x16437840a98726 0x1060208b9e80b3)) (q (w 0x239a01cc039101d 0x29aa0a0c4f30d1e 0x225a0a7c7af0cca 0xa411641598f6a) (w 0x2cc401c41618176 0x2c20b3c9a511d2 0xb6438d40b18cf2 0xa601488f082e3))))) (q (q (q (q (w 0x4fe09f845907c5 0x2d120b9c0091261 0x98c17a823107e6 0x142464d821107a6) (w 0x1cdc03385e30c3e 0x5d600384030fa6 0x33ea0bbc0091169 0xcc1f1417b816a)) (q (w 0x1d84378848d07f6 0x1c642eb873f0e76 0x1ddc3e589ed0fa6 0xce003838b0fa2) (w 0x1cf2023c563008d 0x1e5c3848c6d0dea 0xbbc48d417d83ae 0xc418d412b8256))) (q (q (w 0x1a1c3e987190286 0xa44724031800e 0x63e00489188053 0x2ca0c8cd9b181d) (w 0xdbc02140b38ed2 0x2fc46a40438386 0x29ac4bb866b028a 0x234c16388d0817f)) (q (w 0xa633b8028832b 0x52401880fd00b1 0x2447040598286 0x50e004883c81fb) (w 0x192a0a4c00911e5 0xf5a030c0610556 0x23ca0cdcd57099a 0x3e20cfc0090bea)))) (q (q (q (w 0x1b6277811f00da 0x225c45480950fe1 0x1a5c124839e81f3 0xec35783130622) (w 0x2345fc83f08343 0x136c1ae88d90912 0x102c27780030246 0x5f41d7862a8007)) (q (w 0x1c2f182e4811b 0xa0c058812c834b 0x51c00c813e825b 0x19c381834707ee) (w 0x1f443bb87d30e32 0xef200cc0070d0e 0x201c06d889d0b0e 0x2dc54b40db8162))) (q (q (w 0x1cdc38c88c1068e 0x1c2f186870fa6 0x170c24540b78162 0x23040be8867075e) (w 0x7741b787d10f52 0x178c34387d30eba 0x2c42c9413f800e 0x1c243cb808c828f)) (q (w 0x1d6c3d68069021a 0x1c5c38c89650e66 0x1a62ed870f0e2a 0x2c414d80b5029d) (w 0x2c41838c56811b 0x98c00d8424821b 0x6e3b7872f00be 0x3402480e90201))))))))) (q (q (q (q (q (q (q (q (w 0xfe4183802b0196 0x29ac0c687b11126 0x2c405a829b0c3e 0x2be403b820a801b) (w 0x54c0a2806f015e 0x25dc02681f5010e 0xa6c08280c7010a 0x13bc058804f016a)) (q (w 0x6ac59382ce80bf 0x57433584e102aa 0x894128828f0646 0x134057804505d2) (w 0x1c409181f5010e 0x17c05a829b022e 0x15f41d1804f0a6e 0x1ec0a940458162))) (q (q (w 0x1140f4404d8092 0x14dc02f8117009a 0x2d414d804f00a2 0x3d4058857d0746) (w 0x1163a7800d0702 0xe04022800912fd 0xc024400d801a 0x22dc63d895b00da)) (q (w 0xe05885fd0b3a 0x23cc46881a511d1 0x138c08f884a808b 0xfcc50d853d0a9e) (w 0xdb42ec823909fe 0x13e33b88f311d2 0x17e0eb817d06d1 0x26ba036cc310505)))) (q (q (q (w 0x46407584e1019e 0x25dc605866b07d2 0x1be05884ef0906 0x3043fc8a750129) (w 0x2c403782290232 0xc244e182f680ef 0x1ee058861f01da 0x1bda042c61f1385)) (q (w 0x17c39e87a507aa 0x75c5e2851d06d2 0x34453a808786da 0x2c404282f6812b) (w 0x75c01b8095029a 0xdb4491807b1072 0x1ee46e823911de 0x6041ea849508b9))) (q (q (w 0xcc439e860f0f4a 0x219c02f836f010e 0x2f1428e81b906d2 0x2eea02fc36d03ae) (w 0x21603282c30876 0x21e477867d0701 0xc2778007009d 0x13e09a857d0012)) (q (w 0x289c022c6770089 0x112057c0090c3e 0xfe403640458012 0x11dc0bf806d8c76) (w 0x187c0578227008a 0x4d4058804f164e 0x24bc0768076808b 0x55c001891d0472))))) (q (q (q (q (w 0x26ba027c0b10afa 0x12e4196843901be 0x65c1058a010106 0x6dc27783a30afa) (w 0x18a43fc40778162 0x13c03b885903d6 0xdb448e80730472 0x1bc49780030452)) (q (w 0x15f44bf838102ae 0xe02001c0b10bfa 0xe8c37085f702ae 0x114043404f8162) (w 0x7dc035406f801a 0x8e42ed80850ff2 0x1242898477123a 0x1bec4c782290076))) (q (q (w 0x237407689e50612 0x27da01dc0b10c3e 0x4643ac81eb1442 0x17c04a88590ff2) (w 0x27c04282110452 0x8e42ed807b006e 0x1a8446e89230b42 0x14740ab892f06da)) (q (w 0xec41c81d711de 0x188c036403b8162 0xec48e847702fe 0x13c001806f0c3e) (w 0x3446080451142 0xe08087fb0162 0x36058802f0855 0x25a01dc58713b1)))) (q (q (q (w 0x116001800d801a 0x13e40e802f1161 0xe0588003008a 0x1ec4038809907f1) (w 0x2d42848a6b009a 0x116058829b00a2 0x384443404d964e 0xdb400386871b0e)) (q (w 0x10c41968ac080a3 0x1d740ff81d718ca 0x96c3f184c707fa 0x22dc50d89ad0462) (w 0x17f402885d9110e 0x187c1b68547000e 0x17e26586730ed6 0x178c44385e700a1))) (q (q (w 0x1dac02f81951662 0x67c09a84cb0ce6 0x29400184cb009a 0x9cc00140518006) (w 0x13c006800380a2 0x16f2001c0b10006 0x1d544a683050b6a 0xc2429d83ad105e)) (q (w 0xdb40ee8007065a 0x24479867311e2 0x49c56f400d8162 0x14f44a9846701ee) (w 0x1abc06885130fee 0x19b4335800d05ee 0x29ac0c688e90cca 0xdb447889710a12)))))) (q (q (q (q (q (w 0x168447188f30ce6 0x2d414d81dd0012 0xc09a86770162 0x2432488f2801b) (w 0x512027c1350cee 0x2fe445b897b00ae 0x17644748769198e 0x20bc225803511a2)) (q (w 0x25c447888eb028e 0x2447985a10ce6 0x123c07c40518162 0x1f4c1f988d10eba) (w 0x1a1c27f80b70c62 0x23a42ec8239014e 0x212c00385a10ed2 0x144c3fb853d0116))) (q (q (w 0x341d188e300a2 0xdb40ee88c1009e 0x15e001800911e6 0x22dc31d812d0289) (w 0x23a42ce862317f2 0x112c01a88d10bb2 0x14402b84d5105e 0x23cc475867311e2)) (q (w 0x3400488c111c6 0x360588003009e 0xdcc11c8bfd0545 0x22ec5158c1b02b6) (w 0x3201ac7c503ba 0x1012006c1350cee 0x13e058829b06ce 0x2344072844b105d)))) (q (q (q (w 0x43406482270506 0x1c2c38367113a 0x23cc045884b11d6 0x1014058804f0012) (w 0xc46086771152 0xd54024400d801a 0x13e058834b139a 0x152006c00d0269)) (q (w 0xc240054051979a 0x144c28d892d0c3e 0x2c405a829b11de 0x13c03a815c8017) (w 0xa6417c87b103ea 0x2c405a829b0696 0x216409b8ade809f 0x19ac233813905ee))) (q (q (w 0x17dc497818d0cda 0x55c30f830914d6 0x25fc163892d11fa 0x2d4005804f1162) (w 0x2e05888ef0536 0x146c496861f0b25 0x13e05888ef0a26 0x1e7202ac00d12fd)) (q (w 0x15e24b83dd087a 0x1fe403c8c5705a1 0x16142c4854b00ae 0x24bc1b68bc51246) (w 0x23bc1d181570bee 0x187c5608c4d03ba 0x56a02bc0b10612 0x1c645158a8b01aa))))) (q (q (q (q (w 0x1eb400a875d0dfe 0x2cc48e823900ae 0xc240ee892311de 0x17dc497813910b2) (w 0x15e05883a302ae 0x25344b2875b0069 0x144636870f0e2e 0x7742c285810a32)) (q (w 0x22541118c24806b 0x56c60d8a4f04b6 0x28ac5e38a8b01aa 0x1bfc38c89650ee6) (w 0x1e8c3d380150eba 0x15c46e80350f5a 0x263c2fb892f06da 0xb1c49688fd02ae))) (q (q (w 0xe8c0ee804f00aa 0x2284005892311de 0x2c400680031182 0xd65f088ee8017) (w 0x140c06b404f801a 0x2c41a5863913b2 0x15f400588b1009e 0x2e00680030276)) (q (w 0x187c241866b026d 0xa6c33e892d009f 0x17f404d88fd11de 0x16c0b840518162) (w 0x112418e80bd02d2 0x114c0c28b8914fe 0x16242a5878708ae 0x2f1428e81390b0a)))) (q (q (q (w 0x1561b6879d03a2 0x1c641b48bc704f5 0x1eb400a875d0dfe 0x248c20e805100aa) (w 0x4e442c836d03a2 0x2f7a00ac8ef0a3a 0x28ac5f2873b05b2 0x1d343f083370662)) (q (w 0x1740c9807f0eb6 0x23bc491801511ba 0x55c47e401583a2 0x2c447782c7125a) (w 0x54497867d00a3 0x1442fb401591de 0x561d180150dc2 0x22c401a80b10075))) (q (q (w 0x20e446088a1002a 0xc09d800b1b6a 0x247201ac00d11de 0xfc108829b0312) (w 0x23745f080b106ce 0x5445881d1006a 0x20e409d88ef1b6a 0x230400188a10016)) (q (w 0x1d3a001cac3001a 0x134407400b858e 0x562ec82e4801b 0x22a40038149001a) (w 0x36058880f005e 0x5fa01ac88d101d 0xe0408682830c76 0x23a433980b10c46))))))) (q (q (q (q (q (q (w 0x239401a88ef001a 0x128c0b2400d8006 0x114409808d0236 0xbda01ac0b10006) (w 0x2c4074403b8162 0x11605882ea807f 0x89a026c0b105cd 0x2c411440558162)) (q (w 0x176058858680af 0xc2a02fc0b10611 0x2c4190406b8162 0x1be058835880db) (w 0x117a038c0b107f1 0x2c42e340738162 0x1de05885f080eb 0x24ea03cc0b102d5))) (q (q (w 0x2c43a1407b8162 0x20e058857480ff 0x9d2042c0b105b5 0x2c436140878162) (w 0x25605882b88117 0x204bc0b112f5 0x2c44db40018162 0x26e058850e8133)) (q (w 0x236a052c0b1120d 0x2c414340a78162 0x2ce05889c4815f 0xca205bc0b11049) (w 0x2c412640bd8162 0x31e058831e8183 0x4f2062c0b10189 0x2c431140c98162)))) (q (q (q (w 0x33e05885428197 0x2aa06ac0b10f6d 0x2c414d40ab8162 0xbe058802e81af) (w 0x3a06fc0b10305 0x2c412a400f8162 0x396058816e81c3 0x222074c0b10211)) (q (w 0x2c40b240898162 0x3b605880f081d7 0x3ea078c0b102ad 0x2c408740f58162) (w 0x3e6058814a81ef 0xe02058c0b10249 0x31c1414035806a 0x4341558045007e))) (q (q (w 0x7843a5802500fa 0x12ec291403f8e72 0x11627587390406 0x1fe416180650e89) (w 0x19dc46e85db008a 0x8e41b6803f03c2 0x34163874f0e72 0xa9401a83810006)) (q (w 0xb1c017874f0e72 0x31243e34035801a 0xc01a88130b82 0x25ca01ac00d0702) (w 0xb1c3a7873901e2 0x17040a88820807f 0xe04001803f1026 0x3433e8035001a))))) (q (q (q (q (w 0x24144d281e0806b 0xfe01a800d0006 0x11606588850191 0x312402286771239) (w 0xb1c30f874f021a 0xd4006867d0702 0xc1da400d807e 0xd45618908806b)) (q (w 0x128c07540358006 0xfe478808d0346 0x5ec08d84a30155 0x262c05a80d7011a) (w 0x2622032c0351892 0x19603280351892 0x21a200ac0070029 0x434012874b00de))) (q (q (w 0x27f4390870e80df 0x2646da802100de 0x312400a88ef125a 0x247a00ac36d0276) (w 0x2342010c1c100de 0x19dc47888e902ea 0x112010c0150042 0x2474496861f021a)) (q (w 0x5662480150042 0x36e40a1887f01f9 0x5cc0a4809900de 0x8609d80070012) (w 0x540108051125d 0x19433980159892 0x31244bf800d006a 0x3401a8065002a)))) (q (q (q (w 0x9c33b851e802b 0x2c9c00483770e9e 0x5400680350043 0x1ed40a088d0804f) (w 0x18e405d803f0e3e 0xfe2d0876b0e9e 0xfe01f8ac312fd 0xfa022c11511c5)) (q (w 0xd40068015004e 0x19cc0018028802b 0x145f04027802a 0x9c47780151162) (w 0x48200ac0351892 0xd400a80211586 0x8ec057400d801a 0x228200ac72d0de6))) (q (q (w 0x226c44b8c490cee 0x672001c003001a 0x3444b8003081a 0x360a488ee8007) (w 0x8647e80091201 0x57a013c1771161 0xa605a807101c6 0x3a406b804d11e2)) (q (w 0xa449640358006 0xc07480d7009a 0xa601a86770102 0x2d4339868b11dd) (w 0xa6014867d0052 0x212c0d085130079 0x1c403680550142 0x1adc04480e10092)))))) (q (q (q (q (q (w 0x132c00783a30136 0x239400388f30006 0x2b0405c80f2806b 0x302c05f81130056) (w 0xc4468805b0bfa 0x3441a3831b0332 0x132c02683010076 0xa42ec80071172)) (q (w 0x203c00180c511d2 0x100460d40319096 0x18c422785bf088a 0x234425c85fd0cba) (w 0xaec16180670fe2 0x644118826104c6 0x134108805519ee 0x176400384cb1176))) (q (q (w 0xc06288e90052 0x23442fe8bf6807b 0xa9c15887f1027e 0x1c42cc882f0322) (w 0xc4196805f00d6 0x27b44b2884b007a 0x1f2c49b875d0e6e 0xd440786870fa6)) (q (w 0x22ec007804d11ca 0x1c07888f31172 0x31447480290bb2 0x2ed404240318006) (w 0x22427580e10b76 0x132c026809b0d6e 0x113a01ac10d0006 0xcc3b182630b6e)))) (q (q (q (w 0xdbc43380150422 0x1cdc4b287770076 0x34406c80d30eba 0xd1c3e987cb0fa2) (w 0xffc46880670806 0x2704355811b0cce 0x22ec007804d0b42 0x1c07888f31172)) (q (w 0x31447480290bb2 0x203c04c882f0006 0x561d18031006a 0xdc4425813100e9) (w 0x5419680710c32 0x3c01480070bb2 0x25c400180c511d2 0x23c407888f30b42))) (q (q (w 0x1a84593401590c6 0x5656188ef002a 0x27c42c40318cee 0x147403680551b36) (w 0x2c4070883900e2 0x24240018015014e 0x514289801e8067 0x18c425680f90842)) (q (w 0xaec161865d0ff2 0x187c001800f0052 0x17f41d186b30bee 0x40c626854f06e2) (w 0x119200fc5a100be 0x18cc38987a90ece 0x4bc2c187590eb6 0xf61b88bc50a9e))))) (q (q (q (q (w 0x7c41c851d013d 0x22ec0078029007a 0x31448e88c9002a 0xe8c35985f70006) (w 0xfe2fe804e803f 0x124066816d0505 0xc42027c04d00f2 0x4c401f80551b36)) (q (w 0xc026801f10b2 0x7e019881d1212 0x1c6407f8da913f9 0x27c3f181cd0a2a) (w 0xeb42a78375063a 0x17dc46488dd002e 0xfe1b883a30d66 0xfc0218069010d))) (q (q (w 0xdc1b783ad0582 0x23241b88017007a 0x19c1d186b30bee 0x142c504401791ba) (w 0x3e425985310122 0x4c430f801303ca 0x1a44fe40138006 0x17dc4648db51072)) (q (w 0x237403383a30d66 0x4c3fc4037903a 0x4e01482bb0586 0x8c406880c70321) (w 0x3c0268a050186 0x247446e85db00ce 0xf60148003018a 0x31c01d8057009d)))) (q (q (q (w 0x1cd438b89fd01a2 0xd8c6078231157e 0xdc02f8013007a 0x140c2ed801710b2) (w 0xa4026801f11ba 0x31448e88bb001e 0x1acc48485f70006 0x24b4019881d0746)) (q (w 0x24ba009c031002a 0x5e018892d01e2 0x366c02340138026 0x1d2c2fe8060803f) (w 0xce00180c5004a 0x46c33384a300c5 0xde30f89c11652 0xc5a01ec3710d75))) (q (q (w 0xad432080c115b2 0x2dc3328695012e 0xc02687af1382 0x11c41ea8162807f) (w 0x144c08d84c9030e 0x18c401e83a7007e 0xb0c3fc84bb0cbe 0x22ec15d82bd0582)) (q (w 0x237441c861f1192 0x259438889970e3a 0x2646da89fd0e1e 0x541d18035103a) (w 0xc00786b30066 0x2b7c5a6403d8052 0x17ac594803b007f 0xea4140832d0422)))))))) (q (q (q (q (q (w 0x187c0268371007a 0x31448e88dd0bb6 0x1c5c3ad87150e66 0x207404c8db513fa) (w 0xcc00a83a3006a 0xa4001800f0d66 0x1ac0f9801e8077 0xaec16180370ff2)) (q (w 0xc0988029018a 0x2142f5803e803f 0x64413b806b018e 0x2afc14082310422) (w 0x1ccc01d8859003e 0x23744fe85db0e2a 0xcc6da810d103a 0x24b404c861f006a))) (q (q (w 0x1343598031123a 0xc00783a3018a 0x5c0148013002a 0x4c33e80148027) (w 0x176401140139586 0xb431c88eb001a 0x3143b582c712b2 0xc3a788c10052)) (q (w 0x2b200ac0130222 0x1f843d480930ce6 0x1d3c2a4800f08a2 0x4c08886e10006) (w 0x5c083800c802f 0x56009874f002a 0x1d3c00a810706f5 0x1a1a00ac0030026)))) (q (q (q (w 0x155c03788d10c3a 0xb431c800d0bb2 0x3143b582c712b2 0x5400180130e9e) (w 0x27405140158052 0x3c026880f001a 0x41c00180130e9e 0x56009874f002a)) (q (w 0x4c00bc1070e9d 0x5600a800306f6 0x1dac31c8cbf0e9d 0x210200fc0150026) (w 0x32fc47740238026 0x4c00a802311c6 0x5600a801f1b86 0x4c00a80170019))) (q (q (w 0x4c3a740159586 0x1f740778290802f 0x7e4b280070a8e 0x1ebc04280a90345) (w 0x1b2011c10d0006 0x8c052805500d6 0x219c00f88e503de 0x1f443ae87a906de)) (q (w 0x20bc34387d30f96 0x23ac00b800f014e 0x23a401485d9000e 0x54425811d018a) (w 0x203c0068b270006 0x1a244608003015a 0xa144174015802e 0x144c358832d00be))))) (q (q (q (q (w 0x1ea445c88eb19ca 0x23a42ec86870fa2 0xa40038003018a 0x1cfc3a48058803f) (w 0x219c22783b30096 0x43431882bb05a2 0x264012874b105e 0x1dac4b8801f11ca)) (q (w 0x22e400c88d111d6 0xdbc3e589650b42 0x1c64029800d0eba 0x23a42ec86870fa6) (w 0x4c4778007018a 0x54001800f002e 0x5c344821f0052 0xbc407400f9586))) (q (q (w 0xa92009c00f1152 0x4e009800f005e 0x202440e80db0021 0x3c00183010026) (w 0x15c03f84048023 0x4ac03d81330092 0x238c47780bd019e 0x3c001804d1152)) (q (w 0x1cc02e8be08027 0x23f405e807b0266 0x3c00186771162 0x1bb410d40138026) (w 0x23a4454884b11ca 0xa40078003018a 0x181448440158cee 0x5447788590016)))) (q (q (q (w 0x4600984cb0022 0x3c2be8161164d 0x132c00881210996 0x18845a640118026) (w 0x4a404a808f124e 0x2f41878029018a 0x12403b802b00ae 0x33c09580df0266)) (q (w 0x19dc4978003009a 0x340078021004e 0x4400686890022 0x3e00788c28023) (w 0x86c06a887311c9 0x244cc800f0022 0x23a42ec86870f96 0x1c0148003018a))) (q (w 0x4c13986770026 0x1e24080039586 0x30ba004c0031465 0x460bc800f8006) (w 0x1ce4001800101cd 0xc481800f0022 0x9c00f1226 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1026874047126118425),(1,229),(2,139103321989175),(3,2031700),(4,121),(5,14362312789),(6,16644030548),(7,248),(8,40),(9,1835094),(13,124523196671875395038265349),(14,9335079445721493610551),(23,1581209),(28,136894835245080),(32,1121519466880499905),(34,64684910510929089466277913),(65,140204712845471),(69,9408960999258379182263),(74,140202632290487),(89,9408979010356273111198),(110,138555177050236),(114,17114833101),(115,15302066200),(118,140204712845502),(122,125351036977176),(123,140204713033943),(131,712789),(133,14647106643980540108804),(162,14631420108),(164,8456708180),(172,55009925213604163585646617),(179,5050634457398905659618778132324376),(188,2039848),(197,9187505487083564621908),(199,125352782274660),(202,117661166960712),(205,539061769700786647720978899806464565067799),(293,1139534965237276850),(313,16643981399),(355,8322211925),(390,16710795336),(499,15436906723),(518,139102583701558),(609,1867901),(636,2039880),(883,125359358738517),(911,8053899348),(924,16711868569),(935,1753174),(937,3800421132487614603286),(955,3514697),(969,108202661339699891323461673),(972,3514711),(986,3800421132487614603289),(992,123709487513684),(1026,136904297840664),(1093,125358687879268),(1105,15302574165),(1153,15302656096),(1157,138555177074784),(1178,1540287703718486089),(1184,140204712845519),(1220,2031741),(1234,2040039),(1270,3383655),(1294,15302311990),(1332,139653278580821),(1334,16711680064),(1369,2040009),(1378,16711950551),(1400,16711950537),(1558,16643981413),(1690,1121515609998917656)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755933 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x262400982c7000d 0x130a00ac179000f 0x5640b340178006 0x1c7c55981950316) (w 0xc34284cb0016 0x4c00a8007002e 0x102005c00714da 0x1c27c841d0996)) (q (w 0x222a003c0130016 0x1c481400b8006 0x2b1448a40078006 0xc00388f70012) (w 0x24265800a8013 0x2433e88e68013 0x2e33a80098006 0x2c0048ac51859))) (q (q (w 0x22009c74f000e 0x2c13940158cfe 0x74206400b8026 0x2bc400340178006) (w 0x5c0ca40198016 0x1c00c867b01ba 0x2c00984cb0012 0x2bc400a818a8013)) (q (w 0x2400584cb000e 0x2452003c0030026 0x260038003031e 0x1b140a280b30495) (w 0x3dc076894101ca 0x1c534400b8106 0x1c186800c8027 0x42c0cd8934802b)))) (q (q (q (w 0x27b43bb87990036 0x1d4c3c983f70f72 0x23ac006868d1a6a 0x8e447385d31172) (w 0x1c00881490e3e 0x1ed400040178006 0x1c7c00b80030022 0x200bc0070292)) (q (w 0x225c01c818b0996 0x107400688e5002e 0x1c0088003002a 0x1c402800c802f) (w 0x2b140c54019802e 0x1f04022400d801a 0x10740a4871f112e 0x4400c8017002a))) (q (q (w 0x5420e800d000e 0x1e0038003002e 0x1a006c0030026 0x41c00340138cfe) (w 0x5e00180e6802b 0x5c000c0010dcd 0x4400384cb0e72 0x37200bc00f0006)) (q (w 0x26941f3800b0986 0xc007800d002e 0x2e00180071146 0xbc00540178746) (w 0x13e433f80088033 0x3d2004c007083a 0x4e00180170026 0x1a3427e84cb0001))))) (q (q (w 0x1c0098009001e 0x600c80110006 0x15f4002890b001d 0x6001800b0002) (w 0x3c001808b0129 0x1d3c0068a1d0016 0xa80030002 0x0)) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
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
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h58 h81 h92 h106 h120 h123 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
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
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2755933 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3919,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z820,Z1787,Z2687⟩,⟨⟨Z184,(R Z4039 u106 106),Z184,Z184⟩,(R u85 Z1073 85),(R u101 Z1987 101),(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨Z518,Z4132,Z518,Z518⟩,Z1341,(R Z2273 u106 106),Z3341⟩,⟨Z688,Z1584,(R Z2456 u44 44),Z3668⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3939,(R u65 Z64 65),(R u65 Z64 65)⟩,Z924,Z1830,(R u120 Z2791 120)⟩,⟨⟨Z335,Z4062,Z335,Z335⟩,(R u21 Z1131 21),Z2044,Z3158⟩,⟨⟨Z546,Z4153,Z546,Z546⟩,(R u85 Z1478 85),Z2345,Z3465⟩,⟨Z760,Z1605,Z2541,Z3756⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3964,(R u65 Z118 65),(R u65 Z118 65)⟩,Z969,(R u101 Z1890 101),(R u120 Z2842 120)⟩,⟨⟨(R u65 Z434 65),Z4087,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1193,(R u121 Z2106 121),(R (R Z3237 u59 59) u61 61)⟩,⟨(R Z587 u44 44),Z1530,Z2385,Z3545⟩,⟨Z782,(R Z1656 u128 128),Z2627,Z3816⟩⟩,⟨⟨⟨Z158,(R Z3995 u106 106),Z158,Z158⟩,(R Z1011 u28 28),(R u101 Z1933 101),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z475,Z4113,Z475,Z475⟩,(R u120 Z1227 120),(R Z2220 u123 123),Z3280⟩,⟨(R Z617 u92 92),Z1551,Z2414,Z3639⟩,⟨Z799,Z1734,Z2663,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3925,(R u65 Z25 65),(R u65 Z25 65)⟩,Z825,Z1797,(R u120 Z2691 120)⟩,⟨⟨Z191,Z4043,Z191,Z191⟩,(R u21 Z1078 21),(R u101 Z1998 101),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z522,Z4138,Z522,Z522⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),(R u101 Z2313 101),Z3417⟩,⟨Z710,Z1588,(R Z2461 u44 44),Z3694⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3946,(R u65 Z69 65),(R u65 Z69 65)⟩,Z929,(R Z1844 u44 44),(R u120 Z2795 120)⟩,⟨⟨Z346,(R Z4068 u106 106),Z346,Z346⟩,(R u85 Z1157 85),Z2048,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z551,Z4159,Z551,Z551⟩,(R u85 Z1488 85),Z2365,Z3491⟩,⟨Z769,(R Z1627 u28 28),(R Z2589 u122 122),Z3762⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3969,(R u65 Z128 65),(R u65 Z128 65)⟩,Z979,(R u101 Z1895 101),Z2852⟩,⟨⟨(R u65 Z446 65),Z4097,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1213,(R (R Z2139 u41 41) u44 44),(R (R Z3259 u123 123) u128 128)⟩,⟨(R (R Z591 u28 28) u44 44),Z1537,Z2389,Z3575⟩,⟨Z786,(R u37 (R u1 Z1672 1) 37),(R Z2644 u123 123),Z3854⟩⟩,⟨⟨⟨Z162,Z4018,Z162,Z162⟩,Z1022,(R u101 Z1938 101),(R u121 Z2941 121)⟩,⟨⟨Z488,(R Z4117 u106 106),Z488,Z488⟩,(R u121 Z1268 121),Z2255,Z3319⟩,⟨(R Z644 u5 5),Z1558,Z2418,Z3645⟩,⟨Z807,Z1754,Z2675,Z3897⟩⟩⟩,⟨⟨⟨⟨Z35,Z3930,Z35,Z35⟩,Z883,Z1808,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z288,Z4049,Z288,Z288⟩,(R u85 Z1106 85),Z2011,(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨Z533,Z4142,Z533,Z533⟩,(R (R Z1390 u92 92) u123 123),Z2325,Z3433⟩,⟨Z721,Z1595,Z2474,Z3715⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3951,(R u1 Z90 1),(R u1 Z90 1)⟩,Z936,Z1865,Z2806⟩,⟨⟨Z401,Z4076,Z401,Z401⟩,(R u85 Z1168 85),Z2052,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z557,Z4167,Z557,Z557⟩,Z1503,Z2375,Z3510⟩,⟨Z774,(R Z1631 u28 28),Z2594,Z3783⟩⟩,⟨⟨⟨Z141,Z3973,Z141,Z141⟩,(R Z984 u81 81),(R u101 (R Z1904 u69 69) 101),(R u120 Z2891 120)⟩,⟨⟨Z459,(R Z4103 u106 106),Z459,Z459⟩,(R u120 Z1218 120),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3265⟩,⟨Z598,Z1541,Z2394,Z3602⟩,⟨Z790,(R u101 (R u65 Z1704 65) 101),Z2649,Z3863⟩⟩,⟨⟨⟨Z175,Z4025,Z175,Z175⟩,(R Z1040 u92 92),Z1958,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z502,(R Z4122 u106 106),Z502,Z502⟩,(R u121 Z1280 121),Z2259,Z3325⟩,⟨Z654,Z1563,Z2425,Z3653⟩,⟨Z811,(R Z1763 u106 106),(R u120 Z2679 120),(R Z3907 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3934,(R u1 Z44 1),(R u1 Z44 1)⟩,Z920,Z1813,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R Z298 u69 69),Z4055,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1111 85),Z2029,(R u121 Z3143 121)⟩,⟨⟨Z542,Z4147,Z542,Z542⟩,Z1447,Z2340,Z3439⟩,⟨Z747,Z1599,(R Z2486 u128 128),Z3722⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3958,(R u1 Z103 1),(R u1 Z103 1)⟩,Z945,Z1869,(R u120 Z2838 120)⟩,⟨⟨Z406,(R Z4081 u106 106),Z406,Z406⟩,Z1180,(R u120 Z2056 120),(R (R Z3232 u59 59) u61 61)⟩,⟨Z562,Z1516,(R Z2380 u106 106),Z3517⟩,⟨Z778,Z1646,(R (R Z2615 u49 49) u59 59),Z3791⟩⟩,⟨⟨⟨Z152,Z3978,Z152,Z152⟩,Z990,(R u37 Z1910 37),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z470,Z4107,Z470,Z470⟩,Z1222,Z2201,Z3271⟩,⟨Z613,Z1545,Z2409,Z3616⟩,⟨Z794,Z1726,Z2656,Z3875⟩⟩,⟨⟨⟨Z180,Z4032,Z180,Z180⟩,(R u85 Z1062 85),(R u37 Z1970 37),(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z513,Z4126,Z513,Z513⟩,(R (R Z1337 u92 92) u122 122),Z2269,Z3333⟩,⟨(R Z670 u69 69),Z1572,Z2430,Z3660⟩,⟨Z815,Z1774,Z2683,Z3915⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3922,(R u65 Z19 65),(R u65 Z19 65)⟩,Z821,Z1788,Z2688⟩,⟨⟨Z185,Z4040,Z185,Z185⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1995 101),(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨Z519,Z4133,Z519,Z519⟩,Z1358,(R Z2275 u106 106),Z3352⟩,⟨Z690,Z1585,(R Z2457 u44 44),Z3670⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3940,(R u65 Z65 65),(R u65 Z65 65)⟩,Z925,(R Z1839 u44 44),(R u120 Z2792 120)⟩,⟨⟨Z336,Z4063,Z336,Z336⟩,(R u21 Z1133 21),(R u120 Z2045 120),Z3192⟩,⟨⟨Z547,Z4156,Z547,Z547⟩,(R u85 Z1481 85),Z2354,Z3467⟩,⟨Z761,Z1606,(R Z2564 u49 49),Z3758⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3965,(R u65 Z125 65),(R u65 Z125 65)⟩,Z970,(R u101 Z1891 101),Z2849⟩,⟨⟨(R u65 Z437 65),Z4088,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1199,(R u121 Z2109 121),Z3253⟩,⟨(R (R Z588 u28 28) u44 44),Z1532,Z2386,Z3546⟩,⟨Z783,(R (R Z1657 u92 92) u128 128),Z2630,Z3823⟩⟩,⟨⟨⟨Z159,Z4001,Z159,Z159⟩,(R Z1013 u28 28),(R u101 Z1934 101),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z477,(R Z4114 u106 106),Z477,Z477⟩,(R u120 Z1228 120),(R Z2221 u123 123),Z3283⟩,⟨Z621,Z1553,Z2415,Z3641⟩,⟨Z804,Z1737,Z2667,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3927,(R u65 Z27 65),(R u65 Z27 65)⟩,Z827,Z1799,(R u120 Z2692 120)⟩,⟨⟨Z284,Z4045,Z284,Z284⟩,(R u21 Z1085 21),(R u101 Z1999 101),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z528,Z4139,Z528,Z528⟩,(R (R Z1366 u28 28) u59 59),(R u101 Z2316 101),Z3424⟩,⟨Z714,Z1589,Z2462,Z3707⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3948,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z930 u81 81),Z1845,Z2796⟩,⟨⟨(R Z352 u69 69),Z4069,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1159 85),(R u120 Z2049 120),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z554,Z4161,Z554,Z554⟩,Z1496,Z2369,Z3495⟩,⟨Z771,(R Z1628 u28 28),(R Z2591 u122 122),Z3763⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3970 u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,Z980,(R u101 Z1896 101),Z2858⟩,⟨⟨(R u65 Z447 65),Z4098,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u120 Z1215 120),Z2170,(R (R Z3260 u123 123) u128 128)⟩,⟨Z592,Z1538,Z2390,Z3577⟩,⟨Z787,(R u101 (R u65 Z1692 65) 101),(R Z2645 u123 123),Z3858⟩⟩,⟨⟨⟨Z172,Z4021,Z172,Z172⟩,(R Z1036 u92 92),(R u101 Z1939 101),(R u121 Z2942 121)⟩,⟨⟨Z491,(R Z4118 u106 106),Z491,Z491⟩,(R u121 Z1271 121),Z2256,Z3321⟩,⟨Z645,Z1559,Z2420,Z3649⟩,⟨Z808,Z1757,Z2676,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3931,(R u1 Z37 1),(R u1 Z37 1)⟩,Z898,Z1809,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z291,Z4052,Z291,Z291⟩,(R u85 Z1107 85),Z2016,(R u121 Z3132 121)⟩,⟨⟨Z538,Z4143,Z538,Z538⟩,(R (R Z1391 u92 92) u123 123),Z2329,Z3434⟩,⟨Z722,Z1596,(R Z2482 u128 128),Z3716⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3952,(R u1 Z91 1),(R u1 Z91 1)⟩,Z941,Z1866,Z2823⟩,⟨⟨Z403,Z4077,Z403,Z403⟩,(R u85 Z1169 85),(R u120 Z2053 120),Z3211⟩,⟨Z558,Z1512,(R Z2376 u106 106),Z3512⟩,⟨Z775,(R Z1632 u28 28),Z2600,Z3784⟩⟩,⟨⟨⟨Z149,Z3974,Z149,Z149⟩,(R Z985 u81 81),(R u37 Z1906 37),(R u120 Z2892 120)⟩,⟨⟨Z460,Z4104,Z460,Z460⟩,Z1219,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3267⟩,⟨Z600,Z1542,Z2395,Z3613⟩,⟨Z791,Z1712,Z2650,Z3864⟩⟩,⟨⟨⟨Z176,Z4026,Z176,Z176⟩,(R Z1041 u92 92),(R u37 Z1959 37),(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨(R Z507 u106 106),(R Z4123 u106 106),(R Z507 u106 106),(R Z507 u106 106)⟩,Z1288,Z2266,Z3327⟩,⟨Z660,Z1566,Z2426,Z3654⟩,⟨Z812,Z1765,(R u120 Z2680 120),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3935,(R u1 Z45 1),(R u1 Z45 1)⟩,Z921,Z1814,(R Z2775 u56 56)⟩,⟨⟨Z331,Z4056,Z331,Z331⟩,(R u85 Z1112 85),(R Z2034 u56 56),(R u121 Z3144 121)⟩,⟨⟨Z543,Z4149,Z543,Z543⟩,(R u21 Z1449 21),Z2341,Z3445⟩,⟨Z751,Z1600,(R Z2487 u128 128),Z3724⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3959,(R u65 Z115 65),(R u65 Z115 65)⟩,Z946,Z1870,(R u120 Z2839 120)⟩,⟨⟨(R u1 Z408 1),(R Z4082 u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1182,(R u120 Z2057 120),(R (R Z3233 u59 59) u61 61)⟩,⟨Z565,Z1525,(R Z2381 u106 106),Z3521⟩,⟨Z779,(R Z1653 u92 92),(R (R Z2616 u49 49) u59 59),Z3792⟩⟩,⟨⟨⟨Z155,Z3979,Z155,Z155⟩,Z996,(R u37 Z1913 37),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z471,Z4109,Z471,Z471⟩,(R u120 Z1223 120),Z2203,Z3274⟩,⟨(R Z614 u92 92),Z1546,Z2411,Z3618⟩,⟨Z795,Z1727,Z2657,Z3880⟩⟩,⟨⟨⟨Z181,Z4034,Z181,Z181⟩,(R u85 Z1064 85),(R u37 Z1972 37),(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨Z515,Z4128,Z515,Z515⟩,(R (R Z1338 u92 92) u122 122),(R Z2270 u106 106),Z3335⟩,⟨Z671,Z1580,Z2432,Z3661⟩,⟨Z816,Z1775,(R u120 Z2684 120),Z3916⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3923,(R u65 Z21 65),(R u65 Z21 65)⟩,Z822,Z1791,Z2689⟩,⟨⟨Z187,Z4041,Z187,Z187⟩,Z1076,(R u101 Z1996 101),Z3052⟩,⟨⟨Z520,Z4134,Z520,Z520⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),(R u101 Z2304 101),Z3403⟩,⟨Z693,Z1586,(R Z2458 u44 44),Z3672⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3944,(R u65 Z67 65),(R u65 Z67 65)⟩,Z926,(R Z1842 u44 44),(R u120 Z2793 120)⟩,⟨⟨Z343,Z4064,Z343,Z343⟩,(R u21 Z1142 21),Z2046,Z3194⟩,⟨⟨Z548,Z4157,Z548,Z548⟩,(R u85 Z1482 85),Z2358,Z3471⟩,⟨Z762,Z1614,Z2580,Z3759⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3966,(R u65 Z126 65),(R u65 Z126 65)⟩,Z971,(R u101 Z1892 101),Z2850⟩,⟨⟨(R u65 Z441 65),Z4090,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1205 u56 56),(R Z2112 u106 106),Z3257⟩,⟨(R (R Z589 u28 28) u44 44),Z1533,Z2387,Z3572⟩,⟨Z784,(R (R Z1658 u92 92) u128 128),(R Z2641 u123 123),Z3824⟩⟩,⟨⟨⟨Z160,Z4011,Z160,Z160⟩,(R Z1014 u28 28),(R u101 Z1936 101),(R u121 Z2939 121)⟩,⟨⟨Z480,(R Z4115 u106 106),Z480,Z480⟩,Z1229,(R Z2222 u123 123),Z3317⟩,⟨Z622,Z1554,Z2416,Z3642⟩,⟨Z805,Z1750,(R Z2668 u56 56),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3928,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 (R u1 Z836 1) 21),Z1800,Z2697⟩,⟨⟨Z285,Z4047,Z285,Z285⟩,(R u85 Z1103 85),(R u101 Z2000 101),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z531,Z4140,Z531,Z531⟩,(R (R Z1367 u25 25) u59 59),(R u101 Z2317 101),Z3427⟩,⟨Z718,Z1591,Z2465,Z3708⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3949,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z932 u81 81),Z1846,Z2797⟩,⟨⟨Z353,Z4071,Z353,Z353⟩,(R u85 Z1166 85),Z2050,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z555,Z4165,Z555,Z555⟩,Z1500,Z2370,Z3496⟩,⟨Z772,(R Z1629 u28 28),(R Z2592 u122 122),Z3764⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3971,(R u65 Z130 65),(R u65 Z130 65)⟩,Z982,(R u101 Z1898 101),(R u120 Z2886 120)⟩,⟨⟨(R u65 Z450 65),Z4100,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1216,Z2188,(R (R Z3262 u123 123) u128 128)⟩,⟨Z593,Z1539,Z2391,Z3578⟩,⟨Z788,(R u101 (R u65 Z1698 65) 101),(R Z2646 u123 123),Z3860⟩⟩,⟨⟨⟨Z173,Z4022,Z173,Z173⟩,(R Z1037 u92 92),(R u101 Z1941 101),(R u121 Z2943 121)⟩,⟨⟨Z497,(R Z4119 u106 106),Z497,Z497⟩,(R u121 Z1274 121),Z2257,Z3322⟩,⟨Z647,Z1560,Z2421,Z3651⟩,⟨Z809,(R Z1760 u106 106),Z2677,Z3905⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3932,(R u1 Z39 1),(R u1 Z39 1)⟩,Z899,Z1811,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z293,Z4053,Z293,Z293⟩,(R u85 Z1108 85),Z2022,(R u121 Z3137 121)⟩,⟨⟨Z539,Z4145,Z539,Z539⟩,(R (R Z1392 u92 92) u123 123),Z2330,Z3436⟩,⟨Z723,Z1597,(R Z2484 u128 128),Z3719⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3953,(R u1 Z92 1),(R u1 Z92 1)⟩,Z943,Z1867,(R Z2829 u56 56)⟩,⟨⟨Z404,Z4078,Z404,Z404⟩,(R u85 Z1170 85),(R u120 Z2054 120),Z3219⟩,⟨Z559,Z1513,(R Z2377 u106 106),Z3514⟩,⟨Z776,Z1634,Z2601,Z3787⟩⟩,⟨⟨⟨Z150,Z3975,Z150,Z150⟩,(R Z988 u81 81),(R u37 Z1907 37),(R u120 Z2897 120)⟩,⟨⟨Z463,Z4105,Z463,Z463⟩,Z1220,(R (R Z2195 u44 44) u59 59),Z3268⟩,⟨Z604,Z1543,Z2399,Z3614⟩,⟨Z792,Z1723,Z2651,Z3866⟩⟩,⟨⟨⟨Z177,Z4029,Z177,Z177⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1961 37),(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨(R Z510 u106 106),Z4124,(R Z510 u106 106),(R Z510 u106 106)⟩,Z1331,Z2267,Z3328⟩,⟨(R Z665 u69 69),Z1569,Z2427,Z3656⟩,⟨Z813,Z1770,Z2681,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3937,(R u65 Z62 65),(R u65 Z62 65)⟩,Z922,Z1818,(R Z2777 u56 56)⟩,⟨⟨Z333,Z4057,Z333,Z333⟩,Z1128,Z2042,(R u121 Z3150 121)⟩,⟨⟨Z544,Z4151,Z544,Z544⟩,(R u21 Z1455 21),Z2342,Z3452⟩,⟨Z756,Z1601,(R u121 Z2516 121),Z3742⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3960,(R u65 Z116 65),(R u65 Z116 65)⟩,Z967,(R u37 (R Z1888 u5 5) 37),(R u120 Z2840 120)⟩,⟨⟨(R u1 Z417 1),Z4084,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1187,Z2059,(R (R Z3234 u59 59) u61 61)⟩,⟨Z566,Z1527,Z2382,Z3522⟩,⟨Z780,(R (R Z1654 u92 92) u128 128),(R (R Z2618 u49 49) u59 59),Z3793⟩⟩,⟨⟨⟨Z156,Z3980,Z156,Z156⟩,Z1001,Z1931,(R u120 Z2908 120)⟩,⟨⟨Z472,Z4111,Z472,Z472⟩,(R u120 Z1224 120),(R Z2217 u123 123),Z3276⟩,⟨(R Z615 u92 92),Z1547,Z2412,Z3619⟩,⟨Z796,Z1728,Z2661,Z3881⟩⟩,⟨⟨⟨Z182,Z4037,Z182,Z182⟩,(R u85 Z1066 85),(R u101 Z1985 101),(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨Z516,Z4130,Z516,Z516⟩,(R Z1339 u122 122),(R Z2271 u106 106),Z3337⟩,⟨Z677,Z1582,Z2435,Z3665⟩,⟨Z818,Z1782,(R u120 Z2685 120),Z3917⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3924,(R u65 Z23 65),(R u65 Z23 65)⟩,Z823,Z1796,(R u120 Z2690 120)⟩,⟨⟨Z190,Z4042,Z190,Z190⟩,(R u21 Z1077 21),(R u101 Z1997 101),(R (R (R Z3077 u28 28) u44 44) u59 59)⟩,⟨⟨Z521,Z4136,Z521,Z521⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),(R u101 Z2311 101),Z3412⟩,⟨Z694,Z1587,(R Z2460 u44 44),Z3689⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3945,(R u65 Z68 65),(R u65 Z68 65)⟩,Z927,(R Z1843 u44 44),(R u120 Z2794 120)⟩,⟨⟨Z344,Z4066,Z344,Z344⟩,(R u85 Z1156 85),(R u120 Z2047 120),Z3204⟩,⟨⟨Z550,Z4158,Z550,Z550⟩,(R u85 Z1487 85),Z2359,Z3488⟩,⟨Z767,Z1621,(R Z2588 u122 122),Z3760⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3968,(R u65 Z127 65),(R u65 Z127 65)⟩,Z972,(R u101 Z1894 101),Z2851⟩,⟨⟨(R u65 Z443 65),Z4094,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1206 u56 56),(R u58 Z2136 58),(R (R Z3258 u123 123) u128 128)⟩,⟨(R (R Z590 u28 28) u44 44),Z1536,Z2388,Z3574⟩,⟨Z785,(R u37 (R u1 Z1666 1) 37),(R Z2642 u123 123),Z3830⟩⟩,⟨⟨⟨Z161,Z4017,Z161,Z161⟩,(R Z1015 u28 28),(R u101 Z1937 101),(R u121 Z2940 121)⟩,⟨⟨Z484,(R Z4116 u106 106),Z484,Z484⟩,(R u121 Z1265 121),Z2254,Z3318⟩,⟨Z630,Z1557,Z2417,Z3644⟩,⟨Z806,Z1751,(R u120 Z2674 120),Z3896⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R Z3929 u106 106),(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u21 (R u1 Z842 1) 21),Z1801,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z287,Z4048,Z287,Z287⟩,(R u85 Z1104 85),Z2009,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨Z532,Z4141,Z532,Z532⟩,(R (R Z1389 u92 92) u123 123),(R u101 Z2320 101),Z3432⟩,⟨Z719,Z1592,Z2466,Z3710⟩⟩,⟨⟨⟨Z88,(R Z3950 u106 106),Z88,Z88⟩,(R Z934 u81 81),Z1855,Z2804⟩,⟨⟨Z400,Z4074,Z400,Z400⟩,(R u85 Z1167 85),(R u120 Z2051 120),(R Z3209 u122 122)⟩,⟨⟨Z556,Z4166,Z556,Z556⟩,Z1501,Z2371,Z3508⟩,⟨Z773,Z1630,(R Z2593 u122 122),Z3776⟩⟩,⟨⟨⟨Z139,Z3972,Z139,Z139⟩,(R Z983 u81 81),(R u101 Z1901 101),(R u120 Z2889 120)⟩,⟨⟨Z455,Z4102,Z455,Z455⟩,(R u120 Z1217 120),(R (R (R Z2191 u41 41) u44 44) u59 59),(R Z3263 u123 123)⟩,⟨Z595,Z1540,Z2392,Z3579⟩,⟨Z789,(R u101 (R u65 Z1703 65) 101),Z2647,Z3861⟩⟩,⟨⟨⟨Z174,(R Z4023 u106 106),Z174,Z174⟩,(R Z1039 u92 92),Z1957,(R u121 Z2944 121)⟩,⟨⟨Z499,(R Z4121 u106 106),Z499,Z499⟩,(R u121 Z1277 121),Z2258,Z3323⟩,⟨Z648,Z1562,Z2424,Z3652⟩,⟨Z810,(R Z1762 u106 106),(R u120 Z2678 120),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3933,(R u1 Z43 1),(R u1 Z43 1)⟩,Z908,Z1812,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R Z296 u69 69),(R Z4054 u106 106),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1109 85),Z2026,(R u121 Z3138 121)⟩,⟨⟨Z541,Z4146,Z541,Z541⟩,(R Z1393 u123 123),Z2333,Z3437⟩,⟨Z724,Z1598,(R Z2485 u128 128),Z3721⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3955,(R u1 Z102 1),(R u1 Z102 1)⟩,Z944,Z1868,(R u120 Z2837 120)⟩,⟨⟨Z405,Z4079,Z405,Z405⟩,(R u85 Z1171 85),Z2055,Z3231⟩,⟨Z560,Z1514,(R Z2378 u106 106),Z3515⟩,⟨Z777,Z1635,Z2613,Z3789⟩⟩,⟨⟨⟨Z151,Z3976,Z151,Z151⟩,Z989,(R u37 Z1909 37),(R u120 Z2898 120)⟩,⟨⟨Z466,Z4106,Z466,Z466⟩,(R u120 Z1221 120),Z2197,Z3270⟩,⟨(R Z612 u92 92),Z1544,Z2401,Z3615⟩,⟨Z793,Z1724,Z2655,Z3868⟩⟩,⟨⟨⟨Z178,Z4031,Z178,Z178⟩,(R u85 Z1060 85),(R u37 Z1969 37),(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨Z512,Z4125,Z512,Z512⟩,(R (R Z1336 u92 92) u122 122),Z2268,Z3331⟩,⟨(R Z669 u69 69),Z1571,Z2428,Z3658⟩,⟨Z814,Z1773,Z2682,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3938,(R u65 Z63 65),(R u65 Z63 65)⟩,Z923,Z1825,(R u120 Z2790 120)⟩,⟨⟨Z334,Z4060,Z334,Z334⟩,(R u21 Z1130 21),(R u120 Z2043 120),Z3155⟩,⟨⟨Z545,Z4152,Z545,Z545⟩,(R u85 Z1475 85),Z2344,Z3454⟩,⟨Z757,Z1603,(R Z2537 u81 81),Z3746⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3963,(R u65 Z117 65),(R u65 Z117 65)⟩,Z968,(R u101 Z1889 101),(R u120 Z2841 120)⟩,⟨⟨(R (R Z429 u25 25) u41 41),Z4086,(R (R Z429 u25 25) u41 41),(R (R Z429 u25 25) u41 41)⟩,Z1188,(R u121 Z2102 121),(R Z3236 u59 59)⟩,⟨Z567,Z1529,Z2383,Z3524⟩,⟨Z781,(R (R Z1655 u92 92) u128 128),(R Z2619 u59 59),Z3810⟩⟩,⟨⟨⟨Z157,Z3993,Z157,Z157⟩,(R Z1010 u28 28),(R u101 Z1932 101),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z474,Z4112,Z474,Z474⟩,(R u120 Z1226 120),(R Z2219 u123 123),Z3277⟩,⟨(R Z616 u92 92),Z1550,Z2413,Z3620⟩,⟨Z797,Z1732,Z2662,Z3883⟩⟩,⟨⟨⟨Z183,Z4038,Z183,Z183⟩,(R u85 Z1068 85),(R u101 Z1986 101),(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨Z517,Z4131,Z517,Z517⟩,(R (R Z1340 u92 92) u122 122),(R Z2272 u106 106),Z3339⟩,⟨Z683,Z1583,Z2437,Z3666⟩,⟨Z819,Z1785,(R u120 Z2686 120),Z3918⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
