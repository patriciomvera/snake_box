import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2728372 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1153060609606910140) (lf 57349) (lf 57349)) (node (lf 123708011454623) (lf 548899) (lf 123708011454623) (lf 123708011454623)) (lf 95509714816837451367415836) (lf 139103322218715)) (node (node (lf 11342651529) (lf 3408153) (lf 11342651529) (lf 11342651529)) (node (lf 10920940888539839889416) (lf 15033172035) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 1441187619047702560) (lf 6913040483)) (node (node (lf 117110136316053) (lf 3260743) (lf 117110136316053) (lf 117110136316053)) (node (lf 35737416622121) (lf 139654620758136) (lf 35737416622121) (lf 35737416622121)) (lf 1679555) (lf 1925347)) (node (node (lf 85837127663781805736230924) (lf 3441023) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 101717107957927) (lf 1728595) (lf 13651140117477859147826))) (node (node (node (lf 10000343173) (lf 9445881521099734106302) (lf 10000343173) (lf 10000343173)) (node (lf 55528894341157) (lf 126455112319016) (lf 55528894341157) (lf 55528894341157)) (lf 139100905906333) (lf 8265136760400524181660)) (node (node (lf 96217938927759) (lf 3211559) (lf 96217938927759) (lf 96217938927759)) (node (lf 385069) (lf 14363033686) (lf 385069) (lf 385069)) (lf 1597507) (lf 1062975421309026468)) (node (node (lf 47832447000599) (lf 3473751) (lf 47832447000599) (lf 47832447000599)) (lf 106114751766673) (lf 7315628109) (lf 8855504637150434525356)) (node (node (lf 1302559) (lf 86871619387416) (lf 1302559) (lf 1302559)) (lf 136901614297269) (lf 121510330671253) (lf 8389566517))) (node (node (node (lf 2617434119) (lf 141304224686305) (lf 2617434119) (lf 2617434119)) (node (lf 1026919682631049348) (lf 16107601972) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 69823350956063) (lf 123710025195679)) (node (node (lf 97317584773257) (lf 3244337) (lf 97317584773257) (lf 97317584773257)) (node (lf 7315234829) (lf 138552827412566) (lf 7315234829) (lf 7315234829)) (lf 117111747289221) (lf 8781695141208057757862)) (node (node (lf 7895918115861830975622) (lf 3457381) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12282405043) (lf 6375989319) (lf 131407143362735)) (node (node (lf 7010483411371519295630) (lf 139648178307096) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 9150418326558640242840) (lf 1761433) (lf 991336))) (node (node (node (lf 13745036271621) (lf 3326211) (lf 13745036271621) (lf 13745036271621)) (node (lf 127004935774343) (lf 12885450816) (lf 127004935774343) (lf 127004935774343)) (lf 140200686117047) (lf 53332690051153)) (node (node (lf 1220629) (lf 3211583) (lf 1220629) (lf 1220629)) (node (lf 4228243495) (lf 139653278580836) (lf 4228243495) (lf 4228243495)) (lf 1630405) (lf 16712016103)) (node (node (lf 10404368998033204142098) (lf 3359091) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11363716799950764670996) (lf 1513254010252525584) (lf 9445818464107210014928)) (node (node (lf 18143888220177) (lf 92369580261406) (lf 18143888220177) (lf 18143888220177)) (lf 35738222026805) (lf 14967087323) (lf 9372081034554964132026)))) (node (node (node (node (lf 1597573) (lf 2089087) (lf 1597573) (lf 1597573)) (node (lf 123708011454621) (lf 1966115) (lf 123708011454621) (lf 123708011454621)) (lf 103916399665309) (lf 139103053766813)) (node (node (lf 86321394720901) (lf 3522841) (lf 86321394720901) (lf 86321394720901)) (node (lf 101716168335525) (lf 15435874371) (lf 101716168335525) (lf 101716168335525)) (lf 106115691389105) (lf 59930430971941)) (node (node (lf 117110136283269) (lf 3195211) (lf 117110136283269) (lf 117110136283269)) (lf 35737416605713) (lf 1794255) (lf 68726792429613)) (node (node (lf 121508719730843) (lf 85771570872336) (lf 121508719730843) (lf 121508719730843)) (lf 135802102669463) (lf 14698586323) (lf 2023603))) (node (node (node (lf 11074117765) (lf 9408965512754617893054) (lf 11074117765) (lf 11074117765)) (node (lf 99517413531813) (lf 138549740404776) (lf 99517413531813) (lf 99517413531813)) (lf 9298023808194401632412) (lf 69825498701915)) (node (node (lf 113811198828687) (lf 3408169) (lf 113811198828687) (lf 113811198828687)) (node (lf 1433773) (lf 1736811) (lf 1433773) (lf 1433773)) (lf 1614019) (lf 61029942616103)) (node (node (lf 87421443301523) (lf 3178845) (lf 87421443301523) (lf 87421443301523)) (lf 132503030800529) (lf 14832738501) (lf 69826438291535)) (node (node (lf 86441664369572614550798350) (lf 105563317338136) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 101717107875993) (lf 1540282755446358086) (lf 16712130743))) (node (node (node (lf 10134560903) (lf 141303956250817) (lf 10134560903) (lf 10134560903)) (node (lf 30239321546759) (lf 105565330604086) (lf 30239321546759) (lf 30239321546759)) (lf 34638307647519) (lf 123710025097375)) (node (node (lf 7674638256168252850316) (lf 3424565) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12684992677) (lf 15033262176) (lf 12684992677) (lf 12684992677)) (lf 56630687948871) (lf 1908841)) (node (node (lf 1253401) (lf 3424615) (lf 1253401) (lf 1253401)) (lf 12282388627) (lf 14966989007) (lf 9372022478413690945710)) (node (node (lf 8191210140627843072142) (lf 100066027552796) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 4228341787) (lf 15101239449) (lf 8523849851))) (node (node (node (lf 92918464454791) (lf 3514795) (lf 92918464454791) (lf 92918464454791)) (node (lf 127005875298439) (lf 125357211287616) (lf 127005875298439) (lf 127005875298439)) (lf 105015911309471) (lf 1585320401457348640)) (node (node (lf 15944596496389) (lf 3375425) (lf 15944596496389) (lf 15944596496389)) (node (lf 11879702695) (lf 138553901154406) (lf 11879702695) (lf 11879702695)) (lf 1712325) (lf 16175145189)) (node (node (lf 120407194837147) (lf 3449251) (lf 120407194837147) (lf 120407194837147)) (lf 101716973625493) (lf 123709085573265) (lf 9445818464106941382832)) (node (node (lf 53328528777233) (lf 13087522846) (lf 53328528777233) (lf 53328528777233)) (lf 68723570860085) (lf 14967070875) (lf 14020088513050675347516)))) (node (node (node (node (lf 106662426886276) (lf 1720444884026638398) (lf 106662426886276) (lf 106662426886276)) (node (lf 303139) (lf 100066832859176) (lf 303139) (lf 303139)) (lf 106115557138589) (lf 139103322218701)) (node (node (lf 112710479093893) (lf 3391773) (lf 112710479093893) (lf 112710479093893)) (node (lf 128105521160357) (lf 1966147) (lf 128105521160357) (lf 128105521160357)) (lf 141300197728441) (lf 107598678076771388835266596)) (node (node (lf 7822230220957885309060) (lf 3342667) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 97318524493969) (lf 1053962173398220994) (lf 132507057823949)) (node (node (lf 103914386137229) (lf 13087408144) (lf 103914386137229) (lf 103914386137229)) (lf 9076653869361651925158) (lf 14698569875) (lf 1859795))) (node (node (node (lf 13221798021) (lf 141304359002305) (lf 13221798021) (lf 13221798021)) (node (lf 125906229469349) (lf 12080144436) (lf 125906229469349) (lf 125906229469349)) (lf 35738356244535) (lf 53332690001951)) (node (node (lf 26939175854089) (lf 3162411) (lf 26939175854089) (lf 26939175854089)) (node (lf 128655344124076) (lf 16913170556) (lf 128655344124076) (lf 128655344124076)) (lf 1459208065340948484) (lf 13208364209916567371814)) (node (node (lf 100615582834823) (lf 3408225) (lf 100615582834823) (lf 100615582834823)) (lf 8855301943827497287824) (lf 14832738445) (lf 140203907735783)) (node (node (lf 88521357582479) (lf 117657945423896) (lf 88521357582479) (lf 88521357582479)) (lf 106115288703129) (lf 14967038103) (lf 16577781975))) (node (node (node (lf 13355835527) (lf 9482761497348356702400) (lf 13355835527) (lf 13355835527)) (node (lf 56628540137479) (lf 117659958689846) (lf 56628540137479) (lf 56628540137479)) (lf 96111964126363120197550110) (lf 140202699579599)) (node (node (lf 1812111379) (lf 3359031) (lf 1812111379) (lf 1812111379)) (node (lf 15906349229) (lf 138553498501216) (lf 15906349229) (lf 15906349229)) (lf 15503843527) (lf 66527500738601)) (node (node (lf 1261025489527685140) (lf 3309933) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 33538661834789) (lf 13893165199) (lf 132507192107185)) (node (node (lf 35736342749213) (lf 117658213859356) (lf 35736342749213) (lf 35736342749213)) (lf 12685107355) (lf 2040033) (lf 8523833403))) (node (node (node (lf 11342520455) (lf 3211529) (lf 11342520455) (lf 11342520455)) (node (lf 1035927981531652230) (lf 16107700288) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 140200551833775) (lf 15101321437)) (node (node (lf 10182836931262867980292) (lf 3506497) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12819226791) (lf 16643981419) (lf 12819226791) (lf 12819226791)) (lf 1908873) (lf 16712081641)) (node (node (lf 981871590655615122) (lf 3391869) (lf 981871590655615122) (lf 981871590655615122)) (lf 828761849185206420) (lf 14027432081) (lf 958547)) (node (node (lf 53330676293657) (lf 125354929586206) (lf 53330676293657) (lf 53330676293657)) (lf 68723839311925) (lf 1810525) (lf 14020088509751603462204)))) (node (node (node (node (lf 4630585349) (lf 141304358887615) (lf 4630585349) (lf 4630585349)) (node (lf 55528357437477) (lf 14228455464) (lf 55528357437477) (lf 55528357437477)) (lf 139101174472861) (lf 121510330736797)) (node (node (lf 918828892453707908) (lf 3490079) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 8560081976655523119240) (lf 16912449603) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 9445602264933595545760) (lf 130307497435301)) (node (node (lf 30238650343447) (lf 3342673) (lf 30238650343447) (lf 30238650343447)) (lf 132503030849681) (lf 7315529805) (lf 132507057627309)) (node (node (lf 8117414157133615939732) (lf 16107307024) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 9076653868811560468630) (lf 117112149942421) (lf 8389599349))) (node (node (node (lf 2617319431) (lf 141304358904001) (lf 2617319431) (lf 2617319431)) (node (lf 125905692565637) (lf 123157382692916) (lf 125905692565637) (lf 125905692565637)) (lf 35738356211743) (lf 52232909938719)) (node (node (lf 82209907429036952849072140) (lf 3309867) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 7315267629) (lf 126458199326806) (lf 7315267629) (lf 7315267629)) (lf 15369674949) (lf 127008828350631)) (node (node (lf 118209782145171) (lf 3539297) (lf 118209782145171) (lf 118209782145171)) (lf 3959857203) (lf 5436465223) (lf 140203907735727)) (node (node (lf 122606218076311) (lf 15771828248) (lf 122606218076311) (lf 122606218076311)) (lf 106115288604825) (lf 16711868629) (lf 8121122920))) (node (node (node (lf 7305658333200028598407) (lf 3227907) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 96218610196615) (lf 16107618358) (lf 96218610196615) (lf 96218610196615)) (lf 106115691405471) (lf 8265145767599913156766)) (node (node (lf 14161207443) (lf 3506487) (lf 14161207443) (lf 14161207443)) (node (lf 3288719399) (lf 15772450916) (lf 3288719399) (lf 3288719399)) (lf 127008023109831) (lf 128108608659625)) (node (node (lf 10805780631) (lf 3285391) (lf 10805780631) (lf 10805780631)) (lf 11363716799950764785700) (lf 8781650092566125265038) (lf 141303419347153)) (node (node (lf 53328528793625) (lf 16107405340) (lf 53328528793625) (lf 53328528793625)) (lf 12550824091) (lf 6376104027) (lf 16980598971))) (node (node (node (lf 11342520453) (lf 3457297) (lf 11342520453) (lf 11342520453)) (node (lf 57727112241161) (lf 1736771) (lf 57727112241161) (lf 57727112241161)) (lf 9371806279240076607646) (lf 141302345474257)) (node (node (lf 117110136283283) (lf 3227973) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040583343) (lf 16644964472) (lf 16040583343) (lf 16040583343)) (lf 647235) (lf 909419)) (node (node (lf 51129237069845) (lf 3539325) (lf 51129237069845) (lf 51129237069845)) (lf 1396149973036711974) (lf 16175079633) (lf 1007667)) (node (node (lf 123705863954589) (lf 138549069316126) (lf 123705863954589) (lf 123705863954589)) (lf 33538661785629) (lf 53332555702301) (lf 141304224653501))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1153060609606779068) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88521223381137) (lf 1736739) (lf 88521223381137) (lf 88521223381137)) (lf 106115557187765) (lf 123709890977949)) (node (node (lf 6198790635083801870468) (lf 3424537) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 10920940892388331929608) (lf 15033983072) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 1441187619047604256) (lf 15504023779)) (node (node (lf 99516339626117) (lf 3293511) (lf 99516339626117) (lf 99516339626117)) (node (lf 26941189333009) (lf 139654889193596) (lf 26941189333009) (lf 26941189333009)) (lf 1794253) (lf 2056427)) (node (node (lf 86322065875085) (lf 3506559) (lf 86322065875085) (lf 86322065875085)) (lf 105015777091751) (lf 6107619411) (lf 2056439))) (node (node (node (lf 11074084997) (lf 9445881521099733975230) (lf 11074084997) (lf 11074084997)) (node (lf 55528894275589) (lf 11275165736) (lf 55528894275589) (lf 55528894275589)) (lf 7084401006900703232156) (lf 9298167940976811278492)) (node (node (lf 113810124972175) (lf 3227943) (lf 113810124972175) (lf 113810124972175)) (node (lf 483373) (lf 15034122336) (lf 483373) (lf 483373)) (lf 565315) (lf 1062977070777794724)) (node (node (lf 47832446984211) (lf 3490135) (lf 47832446984211) (lf 47832446984211)) (lf 132504104607917) (lf 7315496973) (lf 9298240007368015970476)) (node (node (lf 52231030431767) (lf 92369177608216) (lf 52231030431767) (lf 52231030431767)) (lf 106115288719529) (lf 990909030104334484) (lf 7852564533))) (node (node (node (lf 4764917767) (lf 141304224686273) (lf 4764917767) (lf 4764917767)) (node (lf 1368103) (lf 136351522422836) (lf 1368103) (lf 1368103)) (lf 34638576148511) (lf 140202833862871)) (node (node (lf 6493974569610265067656) (lf 3326257) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 11879686309) (lf 139652339056726) (lf 11879686309) (lf 11879686309)) (lf 125908377182341) (lf 9076843046387410583718)) (node (node (lf 7896026205551489900690) (lf 3539301) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 12550840499) (lf 7449731143) (lf 140203773255855)) (node (node (lf 8191075032088930599054) (lf 86871887822876) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 9150449853405433495704) (lf 16711868569) (lf 17249018041))) (node (node (node (lf 22541666164741) (lf 3350935) (lf 22541666164741) (lf 22541666164741)) (node (lf 100617059360903) (lf 13087801408) (lf 100617059360903) (lf 100617059360903)) (lf 106115691307167) (lf 53332690051105)) (node (node (lf 15944596496403) (lf 3277119) (lf 15944596496403) (lf 15944596496403)) (node (lf 7449468967) (lf 15435915366) (lf 7449468967) (lf 7449468967)) (lf 1712327) (lf 136904835915945)) (node (node (lf 10404369013426366930962) (lf 3391859) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 99517816152213) (lf 16174948559) (lf 9445818464107210014896)) (node (node (lf 35736342732825) (lf 98966650126366) (lf 35736342732825) (lf 35736342732825)) (lf 35738222026781) (lf 14832853203) (lf 2072701)))) (node (node (node (node (lf 1204359) (lf 1720444884832075870) (lf 1204359) (lf 1204359)) (node (lf 8264866511433774596240) (lf 16643981347) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 139100906021045) (lf 123709890928845)) (node (node (lf 95118293082253) (lf 3195163) (lf 95118293082253) (lf 95118293082253)) (node (lf 92919941079177) (lf 15436636262) (lf 92919941079177) (lf 92919941079177)) (lf 141300197744825) (lf 107598678076773038304280644)) (node (node (lf 6641530511650192507012) (lf 3244363) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 35737416572945) (lf 1925327) (lf 13429720636300764741676)) (node (node (lf 103914654638229) (lf 86871082516496) (lf 103914654638229) (lf 103914654638229)) (lf 105015642742935) (lf 14295916691) (lf 2056419))) (node (node (node (lf 13221601413) (lf 141304359002361) (lf 13221601413) (lf 13221601413)) (node (lf 95119098552453) (lf 139649252048936) (lf 95119098552453) (lf 95119098552453)) (lf 9298010295745849426076) (lf 53332690034719)) (node (node (lf 783713206245908614) (lf 3424553) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1532077) (lf 1925332) (lf 1532077) (lf 1532077)) (lf 1630403) (lf 57731273252903)) (node (node (lf 100615582834835) (lf 3277149) (lf 100615582834835) (lf 100615582834835)) (lf 132504104607889) (lf 15906480325) (lf 69826438291503)) (node (node (lf 86441664369572614550765582) (lf 10201096216) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 136901614297257) (lf 1540282755446358038) (lf 17114783975))) (node (node (node (lf 11208302727) (lf 9482770506747171700928) (lf 11208302727) (lf 11208302727)) (node (lf 56628540153895) (lf 12214362166) (lf 56628540153895) (lf 56628540153895)) (lf 69823216672815) (lf 140202833862815)) (node (node (lf 7674638256168252850312) (lf 3473717) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 11611185293) (lf 15772418144) (lf 11611185293) (lf 11611185293)) (lf 47834057990151) (lf 66527500755045)) (node (node (lf 18143619768341) (lf 3457383) (lf 18143619768341) (lf 18143619768341)) (lf 12550824083) (lf 16040730831) (lf 132507192107241)) (node (node (lf 8191210140077751713934) (lf 105563585773596) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 94905178124558541550665754) (lf 2040021) (lf 8389615707))) (node (node (node (lf 9731907719) (lf 3547567) (lf 9731907719) (lf 9731907719)) (node (lf 819750800968704134) (lf 126456722931776) (lf 819750800968704134) (lf 819750800968704134)) (lf 140200551866551) (lf 12986944728738600452128)) (node (node (lf 29139004497941) (lf 3408193) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819243183) (lf 139653412798566) (lf 12819243183) (lf 12819243183)) (lf 1908933) (lf 132506789388457)) (node (node (lf 120409073885339) (lf 3187075) (lf 120409073885339) (lf 120409073885339)) (lf 103915996881045) (lf 132505178595473) (lf 9445818463007429755056)) (node (node (lf 53330676293661) (lf 14228373534) (lf 53330676293661) (lf 53330676293661)) (lf 68723570860061) (lf 14698569883) (lf 14020088513050675216444)))) (node (node (node (node (lf 1089541) (lf 14093884496544365527102) (lf 1089541) (lf 1089541)) (node (lf 319523) (lf 105564391079976) (lf 319523) (lf 319523)) (lf 139101174472885) (lf 123709890863261)) (node (node (lf 112711552966797) (lf 3490077) (lf 112711552966797) (lf 112711552966797)) (node (lf 101716705222793) (lf 1966275) (lf 101716705222793) (lf 101716705222793)) (lf 141300197695665) (lf 130307497681093)) (node (node (lf 1237015) (lf 3178833) (lf 1237015) (lf 1237015)) (lf 132503030849705) (lf 1679437) (lf 132507057823917)) (node (node (lf 121508719730829) (lf 14228258832) (lf 121508719730829) (lf 121508719730829)) (lf 9076653869361651925142) (lf 8043744303020015894674) (lf 1859763))) (node (node (node (lf 7231862348606289805445) (lf 141304358969585) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 125905424130181) (lf 13087703092) (lf 125905424130181) (lf 125905424130181)) (lf 35738356244511) (lf 69825498701903)) (node (node (lf 44531361898505) (lf 3195179) (lf 44531361898505) (lf 44531361898505)) (node (lf 1417261) (lf 17047388286) (lf 1417261) (lf 1417261)) (lf 14295867589) (lf 13208337187768711561254)) (node (node (lf 118209782161559) (lf 3440993) (lf 118209782161559) (lf 118209782161559)) (lf 8855301943827363070096) (lf 15906480269) (lf 132507192058063)) (node (node (lf 122606352326807) (lf 123155503644696) (lf 122606352326807) (lf 122606352326807)) (lf 136902151184565) (lf 9076798001593970114710) (lf 16577781943))) (node (node (node (lf 11208417415) (lf 3162371) (lf 11208417415) (lf 11208417415)) (node (lf 88858040197222780681601030) (lf 123157516910646) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 96114251527134608856825886) (lf 140202699579551)) (node (node (lf 10134659219) (lf 3408183) (lf 10134659219) (lf 10134659219)) (node (lf 15906218125) (lf 139653010145376) (lf 15906218125) (lf 15906218125)) (lf 13893165191) (lf 132506789404901)) (node (node (lf 1261021641035644936) (lf 3342701) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 29140480991253) (lf 16040845519) (lf 141303419363537)) (node (node (lf 53328528793629) (lf 123155772080156) (lf 53328528793629) (lf 53328528793629)) (lf 16845873339) (lf 1843353) (lf 8255135803))) (node (node (node (lf 84122371432581) (lf 3244301) (lf 84122371432581) (lf 84122371432581)) (node (lf 1384489) (lf 136352327729216) (lf 1384489) (lf 1384489)) (lf 140200551833759) (lf 141302345490653)) (node (node (lf 99516071190675) (lf 3522881) (lf 99516071190675) (lf 99516071190675)) (node (lf 11745419407) (lf 16644923512) (lf 11745419407) (lf 11745419407)) (lf 1044949476048404616) (lf 136905372803241)) (node (node (lf 981886983818403986) (lf 3416479) (lf 981886983818403986) (lf 981886983818403986)) (lf 846776247694688404) (lf 132506252353741) (lf 958515)) (node (node (lf 53330676293649) (lf 126454441230366) (lf 53330676293649) (lf 53330676293649)) (lf 35738221912093) (lf 68725987057755) (lf 141304224768221)))) (node (node (node (node (lf 2483200005) (lf 141304358756543) (lf 2483200005) (lf 2483200005)) (node (lf 29139809902597) (lf 117659019165736) (lf 29139809902597) (lf 29139809902597)) (lf 103915996946589) (lf 139103053717661)) (node (node (lf 9961593105864873598982) (lf 3522847) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 8560118005452542083208) (lf 16913031292) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 9445602264933595480224) (lf 1062977070778040516)) (node (node (lf 47830836387863) (lf 3359063) (lf 47830836387863) (lf 47830836387863)) (lf 106114751766697) (lf 5436448781) (lf 139104127590605)) (node (node (lf 8117414157133615939724) (lf 136349106503696) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 106115288719541) (lf 14832804037) (lf 8121131109))) (node (node (node (lf 4764803079) (lf 141304224751857) (lf 4764803079) (lf 4764803079)) (node (lf 125906229436549) (lf 125356405981236) (lf 125906229436549) (lf 125906229436549)) (lf 69823350956087) (lf 69825364418639)) (node (node (lf 82209907429036952849055752) (lf 3326251) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 3020201997) (lf 15772336214) (lf 3020201997) (lf 3020201997)) (lf 14295801989) (lf 131407143297191)) (node (node (lf 100615985488007) (lf 3375461) (lf 100615985488007) (lf 100615985488007)) (lf 3557187603) (lf 6376005711) (lf 132507191861423)) (node (node (lf 105014032031887) (lf 16107372568) (lf 105014032031887) (lf 105014032031887)) (lf 136902151184553) (lf 14430150809) (lf 8121122920))) (node (node (node (lf 1122313) (lf 3252619) (lf 1122313) (lf 1122313)) (node (lf 127005338443943) (lf 136351656640566) (lf 127005338443943) (lf 127005338443943)) (lf 140200686117051) (lf 9371954918371161194654)) (node (node (lf 12013756563) (lf 3522871) (lf 12013756563) (lf 12013756563)) (node (lf 4228259887) (lf 16107995236) (lf 4228259887) (lf 4228259887)) (lf 127007486173319) (lf 136905372803303)) (node (node (lf 6789122479188201341064) (lf 3309935) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11363716799950764785684) (lf 1712209) (lf 141303419347121)) (node (node (lf 35736342749201) (lf 136349911810076) (lf 35736342749201) (lf 35736342749201)) (lf 16845856923) (lf 6241869907) (lf 17114816731))) (node (node (node (lf 92919001391241) (lf 3522833) (lf 92919001391241) (lf 92919001391241)) (node (lf 57727649128457) (lf 1736899) (lf 57727649128457) (lf 57727649128457)) (lf 1581121) (lf 17248821457)) (node (node (lf 99516339658901) (lf 3293509) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040452239) (lf 16913399932) (lf 16040452239) (lf 16040452239)) (lf 745551) (lf 1007723)) (node (node (lf 51129505521685) (lf 3359103) (lf 51129505521685) (lf 51129505521685)) (lf 1396149973036711958) (lf 15101206673) (lf 811091)) (node (node (lf 106113677910169) (lf 139648580960286) (lf 106113677910169) (lf 106113677910169)) (lf 68723570810925) (lf 68725987057693) (lf 141304224522429))))) (node (node (node (node (node (lf 1106053) (lf 1139548160517701820) (lf 1106053) (lf 1106053)) (node (lf 106113677893777) (lf 15301640227) (lf 106113677893777) (lf 106113677893777)) (lf 106115557187741) (lf 139103053766869)) (node (node (lf 24740957888517) (lf 3473689) (lf 24740957888517) (lf 24740957888517)) (node (lf 10920940892388331913224) (lf 15301640259) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 1441187618913386528) (lf 1053968771944571074)) (node (node (lf 117108525670533) (lf 3342663) (lf 117108525670533) (lf 117108525670533)) (lf 35737416622097) (lf 1925325) (lf 1941613)) (node (node (lf 103914386186381) (lf 3539327) (lf 103914386186381) (lf 103914386186381)) (lf 105015777091735) (lf 5839151123) (lf 2023651))) (node (node (node (lf 13221568645) (lf 9445881521099197104318) (lf 13221568645) (lf 13221568645)) (node (lf 88253503491431971867082756) (lf 16107503656) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 9298023808194401697964) (lf 1826911)) (node (node (lf 96217938911367) (lf 3309863) (lf 96217938911367) (lf 96217938911367)) (node (lf 876591) (lf 15302557796) (lf 876591) (lf 876591)) (lf 581699) (lf 1892455)) (node (node (lf 47832447049751) (lf 3539287) (lf 47832447049751) (lf 47832447049751)) (lf 132503030833297) (lf 14832771277) (lf 9298226494919463764140)) (node (node (lf 86441664234464075638292494) (lf 98966247473176) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 106115288719513) (lf 1761367) (lf 17114800375))) (node (node (node (lf 4765048839) (lf 141304224555201) (lf 4765048839) (lf 4765048839)) (node (lf 30239724216359) (lf 138550545711156) (lf 30239724216359) (lf 30239724216359)) (lf 69823216705591) (lf 123710025162911)) (node (node (lf 7674566190327676371080) (lf 3375413) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12685025453) (lf 125359358771296) (lf 12685025453) (lf 12685025453)) (lf 8412670172895966150788) (lf 9076870068535266164902)) (node (node (lf 7896026202252887867526) (lf 3359079) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 12148170899) (lf 7449862223) (lf 8855513644349823500462)) (node (node (lf 8191210140627843104918) (lf 92369446043676) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9150449853405299277976) (lf 1843413) (lf 1153058410315186360))) (node (node (node (lf 22541666230281) (lf 3416479) (lf 22541666230281) (lf 22541666230281)) (node (lf 127005875364007) (lf 14228652096) (lf 127005875364007) (lf 127005875364007)) (lf 140200686117039) (lf 1585320401457348688)) (node (node (lf 29138736029715) (lf 3309887) (lf 29138736029715) (lf 29138736029715)) (node (lf 4228243471) (lf 16108011622) (lf 4228243471) (lf 4228243471)) (lf 1908935) (lf 15638257833)) (node (node (lf 87421711769747) (lf 3539315) (lf 87421711769747) (lf 87421711769747)) (lf 103916265447589) (lf 14027448465) (lf 8892402629997261095088)) (node (node (lf 53328528777241) (lf 100066161770526) (lf 53328528777241) (lf 53328528777241)) (lf 68723839311931) (lf 16846135515) (lf 68726792364093)))) (node (node (node (node (lf 1597575) (lf 1720444884832075838) (lf 1597575) (lf 1597575)) (node (lf 8265006124671624741008) (lf 16912449571) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 139100906021021) (lf 139103322218709)) (node (node (lf 112710479126669) (lf 3277083) (lf 112710479126669) (lf 112710479126669)) (node (lf 101716705222823) (lf 876611) (lf 101716705222823) (lf 101716705222823)) (lf 106115557171377) (lf 107598678076773038304280612)) (node (node (lf 7822122132367603810436) (lf 3260747) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11215841098488869093392) (lf 1794243) (lf 13429788191944845393964)) (node (node (lf 121506840682645) (lf 92368640737296) (lf 121506840682645) (lf 121506840682645)) (lf 135802505322663) (lf 14698602707) (lf 2056403))) (node (node (node (lf 11074183301) (lf 141304359002353) (lf 11074183301) (lf 11074183301)) (node (lf 125905692598437) (lf 100067638165556) (lf 125905692598437) (lf 125905692598437)) (lf 9298023808193998979228) (lf 53332690001999)) (node (node (lf 927837190414786694) (lf 3457321) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1925293) (lf 1966292) (lf 1925293) (lf 1925293)) (lf 1728707) (lf 61029808136231)) (node (node (lf 87421443301511) (lf 3318163) (lf 87421443301511) (lf 87421443301511)) (lf 7084346957107568115856) (lf 13758931085) (lf 13503516619794991923246)) (node (node (lf 88521357615255) (lf 13087473688) (lf 88521357615255) (lf 88521357615255)) (lf 136901614297241) (lf 1540278906820018198) (lf 17114783959))) (node (node (node (lf 10134610055) (lf 9482770506747171569856) (lf 10134610055) (lf 10134610055)) (node (lf 56627600613383) (lf 13087719478) (lf 56627600613383) (lf 56627600613383)) (lf 69823216672799) (lf 140202699612375)) (node (node (lf 7674638256168252833928) (lf 3506485) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 15906218149) (lf 16107962464) (lf 15906218149) (lf 15906218149)) (lf 56630687883271) (lf 57731273498665)) (node (node (lf 10330320810210796666888) (lf 3539303) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 837769598330101906) (lf 14966972615) (lf 141303419363565)) (node (node (lf 1318945) (lf 13087506460) (lf 1318945) (lf 1318945)) (lf 12819341499) (lf 1745049) (lf 8389615675))) (node (node (node (lf 92919001325703) (lf 3383707) (lf 92919001325703) (lf 92919001325703)) (node (lf 1035923583082487942) (lf 12885778496) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 140200551866527) (lf 1585320401457250336)) (node (node (lf 29138736029701) (lf 3440961) (lf 29138736029701) (lf 29138736029701)) (node (lf 11879702671) (lf 1966187) (lf 11879702671) (lf 11879702671)) (lf 1613961) (lf 136904835899561)) (node (node (lf 102815008776339) (lf 3219847) (lf 102815008776339) (lf 102815008776339)) (lf 846777897163571364) (lf 15101206733) (lf 1007733)) (node (node (lf 35736342700049) (lf 117658348077086) (lf 35736342700049) (lf 35736342700049)) (lf 35738221977645) (lf 16846119067) (lf 14020088513050138345532)))) (node (node (node (node (lf 1409359877) (lf 141304358985967) (lf 1409359877) (lf 1409359877)) (node (lf 1351717) (lf 11274838056) (lf 1351717) (lf 1351717)) (lf 106115557073053) (lf 139103322218653)) (node (node (lf 918828891648401540) (lf 3522845) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 6789194545579406164104) (lf 16643981379) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 7121298999747529801888) (lf 130307497681061)) (node (node (lf 30238247673875) (lf 3211601) (lf 30238247673875) (lf 30238247673875)) (lf 106114751783057) (lf 5436448837) (lf 139104396091597)) (node (node (lf 6936696433977169445004) (lf 117657408552976) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 9076626847213796245654) (lf 14832804051) (lf 1728691))) (node (node (node (lf 1006706695) (lf 141304358969537) (lf 1006706695) (lf 1006706695)) (node (lf 99517413499013) (lf 14228553780) (lf 99517413499013) (lf 99517413499013)) (lf 69823350956091) (lf 69825498701855)) (node (node (lf 44532435656713) (lf 3244331) (lf 44532435656713) (lf 44532435656713)) (node (lf 3288703013) (lf 123159664394326) (lf 3288703013) (lf 3288703013)) (lf 15369609413) (lf 13208364209366475784230)) (node (node (lf 100615985488019) (lf 3490145) (lf 100615985488019) (lf 100615985488019)) (lf 1466419) (lf 8707854109071898083468) (lf 132507192058031)) (node (node (lf 122606352326799) (lf 125354526933016) (lf 122606352326799) (lf 122606352326799)) (lf 101716973658265) (lf 15101255893) (lf 16577650871))) (node (node (node (lf 13355901063) (lf 3187075) (lf 13355901063) (lf 13355901063)) (node (lf 88859811084653856798556166) (lf 125356540198966) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 96114251522628260181950494) (lf 140202699514015)) (node (node (lf 14161191059) (lf 3424567) (lf 14161191059) (lf 14161191059)) (node (lf 8707709976289488437388) (lf 126459138850916) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 15503909063) (lf 136904835916005)) (node (node (lf 1261025489527685128) (lf 3211631) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 33538661720085) (lf 14966972559) (lf 141303419363505)) (node (node (lf 18144022437905) (lf 125354795368476) (lf 18144022437905) (lf 18144022437905)) (lf 12819325083) (lf 2039961) (lf 17114833147))) (node (node (node (lf 9731907717) (lf 3293455) (lf 9731907717) (lf 9731907717)) (node (lf 26940786663461) (lf 138551351017536) (lf 26940786663461) (lf 26940786663461)) (lf 140200551768223) (lf 15101321377)) (node (node (lf 99516339626131) (lf 3547567) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040452263) (lf 16912449643) (lf 16040452263) (lf 16040452263)) (lf 647245) (lf 16175145129)) (node (node (lf 981886983952621714) (lf 3441021) (lf 981886983952621714) (lf 981886983952621714)) (lf 846777897163456660) (lf 123709085556881) (lf 1007715)) (node (node (lf 88521357631633) (lf 16107421726) (lf 88521357631633) (lf 88521357631633)) (lf 68723839311917) (lf 53332555816989) (lf 139105067180253)))) (node (node (node (node (lf 4630683653) (lf 140204578824383) (lf 4630683653) (lf 4630683653)) (node (lf 55528894308389) (lf 123156577386536) (lf 55528894308389) (lf 55528894308389)) (lf 139100905971885) (lf 139103053652125)) (node (node (lf 87420906365063) (lf 3178789) (lf 87420906365063) (lf 87420906365063)) (node (lf 8560118009301034123400) (lf 17046683715) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 9445602264933327044768) (lf 1062977070778040484)) (node (node (lf 30238247673863) (lf 3408215) (lf 30238247673863) (lf 30238247673863)) (lf 97318390276241) (lf 7315497029) (lf 139104127590573)) (node (node (lf 8117414155484147122316) (lf 138548129792016) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 101717107974313) (lf 14832803989) (lf 8121131061))) (node (node (node (lf 1543626759) (lf 141304224751841) (lf 1543626759) (lf 1543626759)) (node (lf 810742502202318980) (lf 126455917625396) (lf 810742502202318980) (lf 810742502202318980)) (lf 35738356146207) (lf 69825364418591)) (node (node (lf 97316510998665) (lf 3178801) (lf 97316510998665) (lf 97316510998665)) (node (lf 7315234853) (lf 16107880534) (lf 7315234853) (lf 7315234853)) (lf 15369543813) (lf 9076870068535266394310)) (node (node (lf 118209782210711) (lf 3391845) (lf 118209782210711) (lf 118209782210711)) (lf 3959873587) (lf 7449747535) (lf 140203773452495)) (node (node (lf 122606218076303) (lf 136349643374616) (lf 122606218076303) (lf 122606218076303)) (lf 7084382990303170461848) (lf 1843415) (lf 991348))) (node (node (node (lf 13745036271623) (lf 3260675) (lf 13745036271623) (lf 13745036271623)) (node (lf 100616656707719) (lf 138550679928886) (lf 100616656707719) (lf 100616656707719)) (lf 106115691372719) (lf 9371954918370892693662)) (node (node (lf 14161240211) (lf 3391803) (lf 14161240211) (lf 14161240211)) (node (lf 3288719375) (lf 136354743648356) (lf 3288719375) (lf 3288719375)) (lf 8486466157489704943750) (lf 16175145191)) (node (node (lf 1269787) (lf 3342703) (lf 1269787) (lf 1269787)) (lf 11363716796102272647188) (lf 53331750412305) (lf 132507057660081)) (node (node (lf 53328528793617) (lf 138548935098396) (lf 53328528793617) (lf 53328528793617)) (lf 9224227824150620029082) (lf 8255152219) (lf 17114816699))) (node (node (node (lf 10268844169) (lf 3277077) (lf 10268844169) (lf 10268844169)) (node (lf 10920688686960707141640) (lf 14362001475) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 35738356260913) (lf 9445746397716005126304)) (node (node (lf 117108525703317) (lf 3342661) (lf 117108525703317) (lf 117108525703317)) (node (lf 8781505959783715618958) (lf 17047617662) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 12175328519692063703106) (lf 1941739)) (node (node (lf 51131384569877) (lf 3383707) (lf 51131384569877) (lf 51131384569877)) (lf 1396146124410372118) (lf 16174948497) (lf 811059)) (node (node (lf 106113677910161) (lf 11274616867) (lf 106113677910161) (lf 106113677910161)) (lf 68723570810909) (lf 12839492372788972978204) (lf 139104127525053))))) (node (node (node (node (node (lf 1204357) (lf 1153060608667254972) (lf 1204357) (lf 1204357)) (node (lf 123705863938193) (lf 15435874339) (lf 123705863938193) (lf 123705863938193)) (lf 139101174472891) (lf 121510733455517)) (node (node (lf 9887797121270329483268) (lf 3490073) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 97318121824421) (lf 15302418532) (lf 97318121824421) (lf 97318121824421)) (lf 106115691421881) (lf 1876069)) (node (node (lf 117110136348821) (lf 3162443) (lf 117110136348821) (lf 117110136348821)) (lf 35737416605737) (lf 1695939) (lf 68726792429645)) (node (node (lf 121506572230797) (lf 83572547584016) (lf 121506572230797) (lf 121506572230797)) (lf 101717107859607) (lf 6107586579) (lf 2023635))) (node (node (node (lf 10000375941) (lf 9445881518900173848766) (lf 10000375941) (lf 10000375941)) (node (lf 88255274378863047984037892) (lf 136350717116456) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 9298023808194401697948) (lf 53332690034775)) (node (node (lf 113810124955783) (lf 3375401) (lf 113810124955783) (lf 113810124955783)) (node (lf 10994736881380318609442) (lf 15436775526) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 680003) (lf 61029942616135)) (node (node (lf 47832446984199) (lf 3359067) (lf 47832446984199) (lf 47832446984199)) (lf 132504104607913) (lf 15906513101) (lf 1957999)) (node (node (lf 86441664369572614550798358) (lf 100065759117336) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 136902151184567) (lf 52232641372183) (lf 16712130791))) (node (node (node (lf 9597689991) (lf 141303956250849) (lf 9597689991) (lf 9597689991)) (node (lf 56628003282983) (lf 139650057355316) (lf 56628003282983) (lf 56628003282983)) (lf 69823216705567) (lf 140202833862863)) (node (node (lf 7674638247921714299016) (lf 3391797) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 15906250925) (lf 126458870415456) (lf 15906250925) (lf 15906250925)) (lf 1630279) (lf 9076870067985174806694)) (node (node (lf 7896026205551489900678) (lf 3408231) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 12550856883) (lf 14027448519) (lf 9372026984762365821102)) (node (node (lf 8191210140627843104910) (lf 98966515908636) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 4228358203) (lf 16711950549) (lf 2056315))) (node (node (node (lf 9740061023700435124228) (lf 3449251) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 127005338427527) (lf 117660629778496) (lf 127005338427527) (lf 127005338427527)) (lf 140200686117023) (lf 12986944728738600452128)) (node (node (lf 29139004465171) (lf 3350935) (lf 29139004465171) (lf 29139004465171)) (node (lf 7449600047) (lf 136354877866086) (lf 7449600047) (lf 7449600047)) (lf 1630345) (lf 136905372803301)) (node (node (lf 102815008792731) (lf 3252619) (lf 102815008792731) (lf 102815008792731)) (lf 103916265447573) (lf 132506252353743) (lf 9445818464107209818288)) (node (node (lf 35736342732817) (lf 105563719991326) (lf 35736342732817) (lf 35736342732817)) (lf 33539064504349) (lf 14832853147) (lf 14020088513050675347548)))) (node (node (node (node (lf 1597587) (lf 1720444884831944766) (lf 1597587) (lf 1597587)) (node (lf 8265006124671490523280) (lf 98967321215016) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 106115557138605) (lf 123709890928797)) (node (node (lf 95118293049477) (lf 3293467) (lf 95118293049477) (lf 95118293049477)) (node (lf 101716705222821) (lf 1925187) (lf 101716705222821) (lf 101716705222821)) (lf 106115557171361) (lf 107598678058756990325784612)) (node (node (lf 7822230220957885309074) (lf 3293515) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 106114751783081) (lf 1925339) (lf 139104396091621)) (node (node (lf 121508719763613) (lf 105562780467216) (lf 121508719763613) (lf 121508719763613)) (lf 7010591510958326464662) (lf 14430134419) (lf 2056371))) (node (node (node (lf 13221666949) (lf 141304359002337) (lf 13221666949) (lf 13221666949)) (node (lf 99517145063557) (lf 105565196386356) (lf 99517145063557) (lf 99517145063557)) (lf 1564735) (lf 69825498701911)) (node (node (lf 927837191354310790) (lf 3522857) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1532079) (lf 16644735096) (lf 1532079) (lf 1532079)) (lf 1859779) (lf 13208364209916567371846)) (node (node (lf 100615985504407) (lf 3375457) (lf 100615985504407) (lf 100615985504407)) (lf 8855301943827497320616) (lf 15906611405) (lf 13503584176538449985582)) (node (node (lf 105014166282395) (lf 14228324376) (lf 105014166282395) (lf 105014166282395)) (lf 106115288703145) (lf 1540282755446259734) (lf 17114783927))) (node (node (node (lf 11208351879) (lf 9482770504547611443392) (lf 11208351879) (lf 11208351879)) (node (lf 56628540203047) (lf 14228570166) (lf 56628540203047) (lf 56628540203047)) (lf 69823216607263) (lf 140202699612319)) (node (node (lf 1543675923) (lf 3522869) (lf 1543675923) (lf 1543675923)) (node (lf 12684992653) (lf 136354475212896) (lf 12684992653) (lf 12684992653)) (lf 12027736546106338197510) (lf 66527500754985)) (node (node (lf 10330320810210796666888) (lf 3178861) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1482805) (lf 16040714439) (lf 132507192107217)) (node (node (lf 18144022470681) (lf 14228357148) (lf 18144022470681) (lf 18144022470681)) (lf 12685107379) (lf 16711852185) (lf 8523833435))) (node (node (node (lf 10268778631) (lf 3178761) (lf 10268778631) (lf 10268778631)) (node (lf 1035927981128999046) (lf 15772155968) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 105015642808479) (lf 1585320401323032608)) (node (node (lf 29139004465157) (lf 3473729) (lf 29139004465157) (lf 29139004465157)) (node (lf 16040468655) (lf 1966315) (lf 16040468655) (lf 16040468655)) (lf 1712265) (lf 15638241449)) (node (node (lf 120409073901723) (lf 3375485) (lf 120409073901723) (lf 120409073901723)) (lf 846777897163571348) (lf 16174948557) (lf 958563)) (node (node (lf 53328528744465) (lf 123155906297886) (lf 53328528744465) (lf 53328528744465)) (lf 35738221977629) (lf 9224371956933029675162) (lf 114852565098911132447113276)))) (node (node (node (node (lf 2483101701) (lf 141304358887647) (lf 2483101701) (lf 2483101701)) (node (lf 29140078370853) (lf 13087604776) (lf 29140078370853) (lf 29140078370853)) (lf 139101174472877) (lf 139103053717709)) (node (node (lf 918828892453732493) (lf 3359007) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 8560118009301034123428) (lf 16644595832) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 9445602264933595545776) (lf 130307766132901)) (node (node (lf 47830433718291) (lf 3244369) (lf 47830433718291) (lf 47830433718291)) (lf 132504104607919) (lf 6241787981) (lf 139104396091565)) (node (node (lf 8117288054694580748428) (lf 123154966773776) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 9076653869361651826838) (lf 121510330785941) (lf 1126035161941164210))) (node (node (node (lf 1543577607) (lf 141304358904033) (lf 1543577607) (lf 1543577607)) (node (lf 125906229502117) (lf 117659824472116) (lf 125906229502117) (lf 125906229502117)) (lf 35738356211759) (lf 69825364451415)) (node (node (lf 44533509398537) (lf 3260715) (lf 44533509398537) (lf 44533509398537)) (node (lf 4094042157) (lf 125358687682646) (lf 4094042157) (lf 4094042157)) (lf 13758931077) (lf 128108608413863)) (node (node (lf 118208171532435) (lf 3514795) (lf 118208171532435) (lf 118208171532435)) (lf 3691421747) (lf 1695823) (lf 140203907735759)) (node (node (lf 87421577519247) (lf 126454038577176) (lf 87421577519247) (lf 87421577519247)) (lf 136901614280873) (lf 1761493) (lf 2039929))) (node (node (node (lf 13356032135) (lf 3195139) (lf 13356032135) (lf 13356032135)) (node (lf 100617059377319) (lf 126456051843126) (lf 100617059377319) (lf 100617059377319)) (lf 106115691405495) (lf 9371954918371161194702)) (node (node (lf 10403111059) (lf 3473719) (lf 10403111059) (lf 10403111059)) (node (lf 1433647) (lf 15301697636) (lf 1433647) (lf 1433647)) (lf 15503777927) (lf 15638257893)) (node (node (lf 1261025489527668744) (lf 3244399) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 11363464594523139899412) (lf 16040714383) (lf 141303419347177)) (node (node (lf 35736342749209) (lf 126454307012636) (lf 35736342749209) (lf 35736342749209)) (lf 16845889723) (lf 1794139) (lf 16980599003))) (node (node (node (lf 92919001325701) (lf 3326223) (lf 92919001325701) (lf 92919001325701)) (node (lf 57727649128487) (lf 139650862661696) (lf 57727649128487) (lf 57727649128487)) (lf 9371810785588751483038) (lf 17248821469)) (node (node (lf 117108525670547) (lf 3178821) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819226767) (lf 17047576702) (lf 12819226767) (lf 12819226767)) (lf 745549) (lf 893035)) (node (node (lf 1286173) (lf 3506557) (lf 1286173) (lf 1286173)) (lf 1499191) (lf 132505178579089) (lf 1007699)) (node (node (lf 106113677910173) (lf 136350046027806) (lf 106113677910173) (lf 106113677910173)) (lf 68723839311901) (lf 68725987057741) (lf 141304224653533)))) (node (node (node (node (lf 9463472261) (lf 9445881521099734106334) (lf 9463472261) (lf 9463472261)) (node (lf 55528088969221) (lf 125355600674856) (lf 55528088969221) (lf 55528088969221)) (lf 139100905971869) (lf 9298167940976811344076)) (node (node (lf 113809185431687) (lf 3227941) (lf 113809185431687) (lf 113809185431687)) (node (lf 8560118009301034107016) (lf 17047249022) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 9445602263833815416992) (lf 1044961022799544484)) (node (node (lf 47830433718279) (lf 3424599) (lf 47830433718279) (lf 47830433718279)) (lf 132503030833321) (lf 5167947789) (lf 139104127393965)) (node (node (lf 8117414157133615890572) (lf 85772107743256) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 101717107974297) (lf 14295802005) (lf 8389566565))) (node (node (node (lf 4764852231) (lf 141304224751809) (lf 4764852231) (lf 4764852231)) (node (lf 1026915284316102788) (lf 12080472116) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 69823350956079) (lf 140202833862875)) (node (node (lf 114910844559501) (lf 3211569) (lf 114910844559501) (lf 114910844559501)) (node (lf 7315365933) (lf 136353804124246) (lf 7315365933) (lf 7315365933)) (lf 125908377247941) (lf 9076870068535266394278)) (node (node (lf 118209782145159) (lf 3424613) (lf 118209782145159) (lf 118209782145159)) (lf 3691405331) (lf 5436465167) (lf 140203773452463)) (node (node (lf 122608365592731) (lf 138548666662936) (lf 122608365592731) (lf 122608365592731)) (lf 9150449853405433594008) (lf 2040023) (lf 8121122920))) (node (node (node (lf 22541666164743) (lf 3293443) (lf 22541666164743) (lf 22541666164743)) (node (lf 127005875314855) (lf 139650191573046) (lf 127005875314855) (lf 127005875314855)) (lf 106115691372703) (lf 1843297)) (node (node (lf 7748434236364146507923) (lf 3277117) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7449485359) (lf 138553766936676) (lf 7449485359) (lf 7449485359)) (lf 14027382981) (lf 132506789404841)) (node (node (lf 10404224882845128286226) (lf 3482023) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 93091568025196665124454420) (lf 53331750395921) (lf 141303419314353)) (node (node (lf 53330676293663) (lf 139648446742556) (lf 53330676293663) (lf 53330676293663)) (lf 1548349) (lf 104576584825608357357961242) (lf 16846119099))) (node (node (node (lf 11342585993) (lf 3375385) (lf 11342585993) (lf 11342585993)) (node (lf 10920940892388331929636) (lf 14362894422) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 1441187619047702576) (lf 1859683)) (node (node (lf 99516071190661) (lf 3227975) (lf 99516071190661) (lf 99516071190661)) (node (lf 1450033) (lf 138555109113976) (lf 1450033) (lf 1450033)) (lf 1695949) (lf 1958123)) (node (node (lf 85837127663781805736280076) (lf 3408255) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1396149973036613654) (lf 132506252353681) (lf 679987)) (node (node (lf 123705863954577) (lf 12080021539) (lf 123705863954577) (lf 123705863954577)) (lf 68723570745373) (lf 123709890978005) (lf 1153060609606910172))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2c160e884390901 0x2c1e264862d0b51 0xfbc402861b13b5 0x1e241cb4b0987be) (w 0x25a4499438f871e 0x106c1ba43979106 0xe4a585c103046a 0x8bc1ba4b0d8682)) (q (w 0x1f244074b0f8206 0x652589c44d1623 0xac258ac2c90596 0x203a58bc45b08ca) (w 0x25cc49e4b198eee 0x21b448d85ae927b 0x2c760aa8b1b90fe 0x18c42d74b1f8c62))) (q (q (w 0x2c8e1d8836e9643 0x2342592c97d1235 0x2ca643f8b2792fa 0x2cae19b815106f6) (w 0x25c2589c6351625 0x2cbe4988b2d92e6 0x2cce3348b318fce 0xa59ac7070bee)) (q (w 0xde259bc05f00c6 0x89c153844b048a 0x215442d889d116a 0x2ce6001885310b2) (w 0x1afa59dc2fb0159 0x1c8259ec7890f26 0x14ac1b982310452 0x31a59fc7950b32)))) (q (q (q (w 0x27e2888099013e 0x65c0cf83d102e9 0x2d0e592887e9683 0x1de41bd4b458b56) (w 0x260446c8b47901e 0x247c491886710d2 0x2d2e3bf85aa9693 0x2d36092833706f5)) (q (w 0x25ea5a7c7d50ffd 0x2d4e4b78b5192fa 0x2d560b280f50329 0xfbc5abc0eb06b5) (w 0x2c825acc77f0ee2 0x20ac5a74b218236 0x29143878a3a96b7 0x1c3c5524b5d9482))) (q (q (w 0x284a5afcaad1562 0xac25b0c3b50762 0x28d25b1c45908c6 0x2d9e5218b658b96) (w 0x29cc5b4c5cb14c9 0x17542e68aae96d7 0x2dbe2e589ae96db 0x1a8a5b8cb6d137a)) (q (w 0x2b3a5b9c4b90462 0x26ca5bac5d50ba6 0x2dd65ba89bd0ba2 0x224649889731121) (w 0x200a5bbc5cd1469 0x23aa5bcc7d51062 0x20ac53a4b7b92e6 0x20fc53b4b7d906a))))) (q (q (q (q (w 0x2d3a5becb7d1606 0x28a450f8b7f8e1e 0x24225c0ca251456 0x1f544014b8392da) (w 0x2e1e2098b78970b 0x25ec5c4c97d125d 0x1e025c6c66d1717 0x2a8a4b0c86d12c2)) (q (w 0x23225c7c5d30b9a 0x20c453948c992d2 0x2df65be8aff1602 0x2e464a5895f1241) (w 0xe4a5c9cb271189 0x1a6a5cac7af08e6 0x29925cbc4b90e1e 0xea45244b998b9a))) (q (q (w 0xee450843a99426 0x26a21d4c3a9074a 0xea44d389a30746 0x2e265c4891a8753) (w 0x24dc49a4b9b8b52 0x231a5cec8f1126b 0x1ddc4054b9f96f6 0x2e8e43489829743)) (q (w 0x2d844d183af1351 0x2e963ea880096c3 0x203a5d3c5cd149d 0x1dcc3de4ba98876) (w 0x23a25d6c3791757 0x20bc5c24baf92fa 0x2ece3658ac49763 0x23a2445c96d1115)))) (q (q (q (w 0x4044e74bb5964e 0x1e241b74bb7938e 0x2eee18d82b09773 0x2ef65558b171565) (w 0xde25dfc327093d 0x1dcc1ab4bc191a2 0x404557435786c2 0x1c3c40343619486)) (q (w 0x2f163c788009787 0x2ab2449c8691125 0x243a5e3ca410202 0xa9c27e88b9125a) (w 0x2f2e39c82b09793 0x101c20b8bcd8dfe 0x2f4612e8394979f 0x3e45e9c34506dd))) (q (q (w 0x2f5e193849697ab 0x1d8a5ecc22906e9 0x1e6c3de4bdb8e72 0x2f7e209880297bb) (w 0x22ee15388631175 0x16a25f0c7af0725 0x1df43474be39632 0x2f9e20f880297cb)) (q (w 0x1ef25f4c7d90561 0x3f451a4beb8f3a 0x2ede5db80fd81f6 0x231a5f6c2c30561) (w 0x2a5c0084bef92e6 0x187438a8806952f 0x2fce49b88cc97e3 0x2f9a5fac5d5157d)))))) (q (q (q (q (q (w 0xdba5fbc61b0faa 0x95c1c74bf9883e 0x2ff623582b097f7 0x120c5ffcbaf12f5) (w 0x300e5cf84849803 0x30163d2882b0f89 0x2512603c327053d 0x1f3c4074c0992fa)) (q (w 0x1e1c3ca83949817 0x303e3878762981b 0xa9a608c6090a21 0x98414e48b99172) (w 0x18545f34c138dca 0x305e1188298982b 0x25ec60ccb190b55 0x24bc60dc86d1236))) (q (q (w 0x27a64f48010983b 0xe5260fc5fb0301 0xd045fc4c218f6a 0x1bd4193829c97f3) (w 0x30965da84809847 0x234643688d106f9 0x25d2464c8c912e9 0x17ec3f54c2792d2)) (q (w 0x30ae34e8aa49853 0x2ab25a9cb530fd1 0x25c2616ca651092 0x30be2408b7b96f6) (w 0x30c655988331559 0x22ae455896911d9 0x195a619c83b1559 0x7042a68c358bd2)))) (q (q (q (w 0x12e434f4c378392 0x30ee3ef87969873 0x255261ec1df1341 0x255639684fd1706) (w 0x248c5f14b83887e 0x236443388691302 0x10ec317837911aa 0x247e4b4891e90d3)) (q (w 0x2ea42d48be39302 0x18bc43487790efe 0x30fe3ea881e90d3 0x23564c0896911a9) (w 0x2682620c80f06f2 0x259c42c4c43824a 0x1c8a622c003116a 0x311e34d869f059a))) (q (q (w 0x168a624c41d0561 0x102c6244c4b8be2 0x2cc659886649893 0xd62626cb2f0fd5) (w 0x25c43f44c4f866e 0x314e1a0837098a3 0x1a6a62ac62f0b51 0xcdc1bc4c578e36)) (q (w 0x103421082b098b3 0x304630e8c10881b 0x19b462dcb8b101d 0x218262ec4410c6a) (w 0xd1406f486190c6 0x11a416482b090c7 0xd04586837106de 0x318607a801098bf))))) (q (q (q (q (w 0x248a631c3470f2d 0x319e46c8c65926e 0x9fa5e9c0f517a5 0xd1c1584c69843a) (w 0x144438f82b098d7 0x201c40187d70fb2 0x1faa608cc11081a 0x8541ae4c6d8f92)) (q (w 0x2cbe597866e98df 0x31c63348b9d0901 0x1faa5cdcb9b0cd1 0x2e7c2404c2f985e) (w 0x144263ac35b18e7 0x1da43b185470e32 0x31343344c778956 0x1da41638760989b))) (q (q (w 0x31ee5c4866898f3 0x2ab263ecc670b5d 0x31fe2e584e30ed2 0x31fc174828d04d5) (w 0x320e02b87c51903 0x172c27187611559 0x1f741588c7f058e 0x1f12642c8210e06)) (q (w 0x320c1328c850706 0x320e35d86b70f4e 0x2a82642c7dd0561 0x2dec3f44c878b96) (w 0x32261f887a1090a 0x16bc645cc6706f9 0x18bc646c121066e 0x32461748c7e991f)))) (q (q (q (w 0x15c1d38c9384d6 0x324e02b8c92992b 0x121258fc11b163d 0x314264bc76905fe) (w 0x1d84475870510ca 0x172c17f8aad090a 0x1e841f884e318fe 0x1aec35b87b716ce)) (q (w 0x324c1d08b6903e2 0x1adc35d8c950f92 0x324e2e58ab298a3 0xa3463f4c5198a2) (w 0x1adc35d8c51192b 0x85410e8c2a98a3 0x23ac43288c706b2 0x1e8464484850e0a))) (q (q (w 0x3840ce4c2b87e2 0x222643588889913 0x31466418c5116dd 0x127c24e841516c5) (w 0x31443e24c8383ee 0x19ba628c6b70f4e 0x21640014c998ab6 0x21b45e04c9b90b6)) (q (w 0xbc417484969783 0x1da42938724993b 0x59c0e24c9f8ec6 0x328e03281549943) (w 0x25722c6c58d1875 0x1c143b24ca59176 0xe4a654c55b194f 0xdb2655c26518d6))))))) (q (q (q (q (q (q (w 0x21ac4574cad8682 0x236e43588da915f 0x66a657c25b0561 0x21ac4674cb182ce) (w 0x233e62282a690d7 0x314a622c2371959 0x22d41534cb38742 0x32de3ba868a996b)) (q (w 0xac2485c90b09f9 0x10241584cb98806 0x20cc57d4cbb8836 0x20ec57e4cbd9056) (w 0x318a65eccbd1606 0xa34158826b0fb2 0x32fe3b48c7905d2 0x193c660c1690bdd))) (q (q (w 0x25cc4404cc38fb6 0x331e0ab8cc5918e 0xdba664c93d1151 0xb241b74ccb805a) (w 0x36e06d834c999b 0x32b2667c7791751 0x23b42414cd18742 0x55c1cb866e99a7)) (q (w 0x335e1d08b0c99ab 0xdfa66cc71d0d39 0x7944e54cdb8232 0x1de44074cdd83e2) (w 0x3386594815499bf 0x214e42a88530005 0x33441b7802d18c1 0x21561a083a11976)))) (q (q (q (w 0x2214456c95f1159 0x248c5d1880a98c3 0x2e8e0f286689247 0x16ba671cc8b0b59) (w 0x10bc66b4ce58226 0x1c0c6424ce78226 0x33a63278828990b 0x99442a4ceb8fb6)) (q (w 0x33b608e815490ab 0x220a58fc1d9163d 0x33c64768cef92d2 0xdfa679c34707b9) (w 0x31ec62a4cf58872 0x1f544104cf78c5e 0x33ee3bc880a99f3 0x321a4f2c11b13c9))) (q (q (w 0x1aec6484cfd89aa 0x10d46524c918d6e 0x202c40782e70e5a 0x1aec35b8c7e994b) (w 0x12145d7891a98ff 0x273c2c083ef18aa 0x2acc5568c11197e 0x172c2718b671556)) (q (w 0x12ac3db81f109a2 0xe845b786b9098e 0x3244135838319f2 0x1aec35b87c500ae) (w 0x2dac63f82ff0f4e 0x1f1435d8c950f6e 0x2ebe67e86b70f4e 0x1f145d783a71901))))) (q (q (q (q (w 0x1aec35b80570f4e 0x16bc6738b18975f 0x18bc48d897b18aa 0x2ebe6198bae9823) (w 0x2eba63fcb4302a9 0x1f8c65e4baf8b96 0x24bc4be8c109903 0x324649786689823)) (q (w 0x55264ac4c30d3d 0x19a265ec48519e2 0x21a43178a4f1822 0x7c455688331566) (w 0x13545504c118bf6 0x1e9c2638c11197f 0x2ac45b78c510486 0x32fa608cbaf0b96))) (q (q (w 0x131c4198ab310d2 0x2ebc5588c510486 0x30444e78855149e 0x172c25580571556) (w 0x314461685cb155a 0x21565d785cb1562 0x20a2434cc8f1861 0x3b40ab4c1188e6)) (q (w 0xc59b8883185b 0x216c499885910ce 0xa9c29e88b50cda 0x10fc6158307194a) (w 0x1a94588880b086a 0x7c45548a791406 0x2acc3e4884914ca 0x32a242ccaad1066)))) (q (q (q (w 0x121433687e905fe 0x216e474892f12de 0x1dfc2c2811f10b1 0x246c4bd85a90b5e) (w 0x1f24317885b10da 0x299455981f107e2 0x1e8455688491066 0x21a4527825f1432)) (q (w 0x1aec35b8243098e 0x215451a8b6f0d72 0x32fc5d78ab118a2 0x1ae60b281988d6f) (w 0x1faa42ac08b0191 0x25c442cc35b0ef2 0xd6a42dc865118e 0x19b2432c88717e6))) (q (q (w 0x322433c5af1712 0x6744e14869864a 0x162c1a4879690db 0x22d60b280de9107) (w 0x11b441448c781ee 0x25dc46688589237 0x172c35b48598f42 0x25f445346b78baa)) (q (w 0x25c641d87689267 0xd624bdc1690331 0x74c6264b3798e6 0x1e5a5d7c7a107fa) (w 0x30a5f9c3db07b2 0xf442124c2b85e6 0x246e3ee891a9863 0x1212056c2f30159)))))) (q (q (q (q (q (w 0x103c65c4c518616 0x109c155842c98e7 0x10b62e88aa2884f 0x171c5564c8f8b96) (w 0xd6a65ccacd1953 0x1adc6474cbf9726 0x33f61d087c499cf 0x9fa67fc52b0d39)) (q (w 0x78c2424d01915e 0x11044074d0387ee 0x1df43464d058c7a 0x1d8a684c35d1a0f) (w 0x204a293c7690a4e 0x31ca409c6af0eea 0x342e24e8499062a 0x20043c782c306d9))) (q (q (w 0x2a40e34d0d858e 0x344605080ca9a1f 0x344e15482ab08ed 0x1e9c36a86830d85) (w 0x1c00281409a2b 0x3466045819e9a2f 0x293a68dc73f0561 0x309c49f4d1d8b8e)) (q (w 0x334268fc7e9184f 0xac2665c3411996 0x208a690c405082a 0x8fc1b64d238c96) (w 0xe52692c2ab0686 0x1d1a693c05500ae 0x1cac5e44d298a9e 0x1dec3594d2b8e52)))) (q (q (q (w 0x34be34186be9a5b 0x30341c982f104d9 0x179c0b94c0d8f2a 0x34ce18b849c9a63) (w 0x2d8a49fc969127d 0x34d624c849f0646 0x25124a5c95f1295 0x1bc455649339266)) (q (w 0xba4098826c928b 0x1b1a69bc3910726 0x250269cc727098e 0xba424e494192be) (w 0x34ee2078c7316c6 0x126424f832116c5 0xc5405082fc9a7b 0x103c6398d3b16c6))) (q (q (w 0xc8c1584d3b9a7a 0x126424f845708ba 0x90c26386c29a7f 0x350e13283909a83) (w 0x1ee26a2c5810b59 0x34b42d64d478f32 0x352622b82b09a5b 0xe426a5c16707b9)) (q (w 0xdd26a6c7af08c2 0x6626a7c0210046 0x1c3c4004d5182ce 0x2fb61758bec9aa7) (w 0x127c1b783750686 0x355e3c588209aab 0xdb26acc7ab0d8e 0x1e4c1b84d5b8f26))))) (q (q (q (q (w 0x1ba42bc87689abb 0x358629980989abf 0x31ca430c8610005 0x1b4456d4d63862e) (w 0x359e02583949acb 0x31ca6b4c2690729 0x35ae24f849d08ba 0x35b652c812513e9)) (q (w 0x32a6b7c0a10391 0xf3423b4d71813a 0x2ff62388bfc88ef 0xe426b9c23b06e1) (w 0x11c44108d7585ea 0xe526bbc7af0faa 0x35e61a08b0d05e2 0x35ee3c187d90562))) (q (q (w 0x350a6bec6810d61 0x1ecc5864d7f8f66 0x2c346bc84769b03 0x3336666837088ef) (w 0x722479c8f511e5 0x360e237838f05e6 0x67a6c2cbfd1619 0x2f8c2d54d878052)) (q (w 0x1f245f1c63d1a0a 0x362e161832e9b13 0xdbc6bc8c5f08ed 0xc2c4cd4d8d8682) (w 0x36163d78d849b1f 0x364623087af1619 0x31226c9c0a30ab1 0x20826bbc3411aee)))) (q (q (q (w 0x17145574d95990a 0x12c02780c29b2f 0x51c00581429b33 0x2c002810c8287) (w 0x51e0298390821b 0x1a6a4a4c9691291 0xac24b4c711096a 0x10aa6cdc417080e)) (q (w 0x1af26cec2a9055e 0x23d444d4d9f8d06 0x2d4e5a98b109137 0x32126d0c7c91a09) (w 0x368e41388230e72 0x30066d084411801 0x36961a0812f1729 0x358e6b58d631a7d))) (q (q (w 0x35ae2078323093d 0x369e3ff878b0d41 0x3214158846d1045 0x1e3c37e88009b53) (w 0x104c24c836f1aaa 0x20943c188269aab 0x209e31e8b10904b 0x36ae01482cb047d)) (q (w 0x2b259dc5571675 0x1c0c3f040ad809e 0x1d2637f87488fc3 0x1d1226ec4ab09b9) (w 0x12bc34247458dfe 0x164e25685928d0b 0x1d1a262c4a90989 0x1bf439047478dfe)))))))) (q (q (q (q (q (q (q (w 0x1c8e37e87228e43 0x335a392c6fd0e49 0xf6406d4cd78f52 0xf663d48cfc81b7) (w 0x369267ec39b1b21 0x1bfc6944d91873e 0x1c3637b870c9a53 0x94a385c6f70e15)) (q (w 0x84c12a42538426 0x95625284ce8427 0x1cba112c2110449 0x128c25844cf8df2) (w 0x1cb637c872c8963 0x304a113c211044d 0xe84665472f80e2 0x332e0928cf49827))) (q (q (w 0x32aa686c41d1a19 0xab463b4cab8f66 0x31de0fe8d3c855b 0x2cd2606c7871819) (w 0x1bf459f4b358f3e 0x2ebe2fd8bae967f 0x34ea695c6f91a55 0x35e462f4d3b83fa)) (q (w 0x27e006809e98bf 0xa108c2111671 0x215c001485f90be 0xe42e800290af) (w 0xa9a42ec8b1054d 0x22dc15348b19166 0xf2e46e83ca854f 0x13f2459c90709f9)))) (q (q (q (w 0x243427e48b79212 0x241e48784fc91bb 0x177a27ec91109f9 0x258c3c045df924e) (w 0x1e064b287809213 0x177a44bc97d112d 0x25cc1e545df92fa 0x24264b989088797)) (q (w 0x221a43cc95f10f1 0x24dc44c4887926e 0x225647a88949133 0x217243dc8f510f5) (w 0x25ac459485d92d6 0x215e4b688569167 0x22da458c96d1161 0x259c44f48b792da))) (q (q (w 0x228e4b388a2913f 0x23fa47ac96711f1 0x256448048f992ce 0xe4ac800291ff) (w 0x2372153c959054d 0x24b443a48dd92b2 0x223e496888e90eb 0x240a47dc92d11f5)) (q (w 0x24b442f4901925a 0x240e496890690bf 0x230a43bc8e710ed 0x141c00848c391ce) (w 0x12b625680108a0f 0x42254c4a90021 0x12ac00844a18942 0x12be25780108957))))) (q (q (q (q (w 0x42280c5010021 0x285c008450d8a1a 0x241e543801091cf 0x42486ca7b0021) (w 0x2a6c008490f94c6 0x249e54f80109223 0x42496ca930021 0x2934008493794fe)) (q (w 0x257e545801092b3 0x424b1c9ad0021 0x28cc00849659506 0x25ae4c8801092cf) (w 0x1442008c9cd0021 0x24288400f801e 0x3600685108013 0x3172288ccab071d))) (q (q (w 0x1404f496d83be 0x25ce10e8d08813f 0x25f610e8be506b1 0x264619d8339119d) (w 0xdc46668023047d 0x2fbc49e897c935b 0x3c54b497d8f46 0x27365798009001a)) (q (w 0x285e098812b152d 0x28ce21c812506f5 0x97c526c7b30d85 0x261446d837a94c7) (w 0x18fc323800c94f7 0x2a0e168880294ff 0x10a41b74a878e42 0x2a2e3c787dd199a)))) (q (q (q (w 0x2a4e118834506e1 0x2a9254dcbfd17c1 0x8bc1b84a9f8f36 0x2f863658ae49673) (w 0x2b7a543ca870ffd 0x28ea5f2c7990f36 0x1afa62ec79b0f3a 0xd62655c73104be)) (q (w 0xc846a44c039806 0x342624f8499062a 0xe5269ec45d0939 0x35263da813f1b32) (w 0xd0c6d2c02d06d9 0xbac1588d259a4a 0x355424f84991a1a 0x36be6d5819e9b5b))) (q (q (w 0x1dd43f34db186ea 0x1e7c49e8b2d0d1a 0x14bc16687209b67 0x1e24400880306da) (w 0xb1c5f44db58f06 0x233a5f4c8071006 0x208a123c247049a 0x104c6d64db78faa)) (q (w 0xb4166823e9b5b 0x200c3c7836d06de 0x34941b74db9900e 0xc541584d258686) (w 0x45464d43218642 0x302e3148c0a9b77 0x55a6dec0f51219 0x92c6be4dbf81d2)))))) (q (q (q (q (q (w 0x18ae31586689b83 0x37a6e1c3431a95 0x5941a2858f026e 0xcfc1bd413781ea) (w 0x18a43344115822a 0x37161cd8cac8c53 0xdea326c64d1399 0x1f644014dc78efe)) (q (w 0x372e05180c89b93 0x100620082a711bd 0x18a246fc00310f9 0xb0c11f46298bea) (w 0x373e29788029b9b 0x243a6e8c0e310bd 0x243e004800d001e 0x249a6e9c24906f9))) (q (q (w 0x375657b8009001a 0x375e04480750199 0x35c26ecc8311b6d 0x119c24d4d7180d6) (w 0x37762b280cc9bb7 0x377e04480750012 0x378604e808b0185 0x203a6f1c39b0725)) (q (w 0x4746dd4447888e 0x312e0708c4a823b 0x36ee10281f71315 0x21fa6f2c11906f5) (w 0x2d445a34de796a2 0x2d1e49c892f11b6 0x1bdc37d87e915e9 0x114c15388e29bd3)))) (q (q (q (w 0x10bc24d4deb878e 0x37be37d87e69bdb 0xfac6f8c7cd0fd5 0x375c6b88a9687d7) (w 0x37d62db8abe9be7 0xf0a6fbc8311749 0x37e61ba83730682 0x22f26edc8391bb5)) (q (w 0x22cc4894dfb90ba 0xae43864dfd8ac2 0x12c443088fc9bff 0x380e251801d1c03) (w 0x38161a0839b06dd 0x36da703c82d187d 0x103c6d14e0988e6 0x20e41cd8461092e))) (q (q (w 0x230e46184fc9c17 0x1fc26f7c6f71bdd 0xf946f84e0d856e 0x383e0fe8dda9be3) (w 0x376a46fc8df01e1 0x10c3594e1183ee 0xb7c16c8d7c9c27 0x38563cd87be85b3)) (q (w 0x385e2a085450d5d 0x2aca70cc4131c09 0x1047094e1b8b6e 0x230664d88c09c27) (w 0x1da270ec5150961 0x1a043454e1f8e62 0xe6c2098cac9c43 0x13ec27b85609c47))))) (q (q (q (q (w 0x13ee230849689ef 0x2974524884314b1 0x24ac07185fc9c4b 0x389e48588dd1936) (w 0x2a64548884314c1 0x38ae38b8b629c53 0x38b61b9878f1005 0x1bdc6ff88bb12a5)) (q (w 0x1bec37c880a9bff 0x10d43e8880e8df7 0x20b44188a709c5f 0x29dc4218afc9c63) (w 0x20e45814e339c62 0x38ce7198afb14ea 0x1af271ac7311049 0x14f440544d589aa))) (q (q (w 0x120271bc6330cda 0x16dc53c4e39886a 0x32de65b87e89c77 0x237a6f1c3411bc5) (w 0xc42544e3d819e 0xf9421984809c7f 0x39062db8aa48867 0x33b2721c0f9120d)) (q (w 0x344834ced80be 0x3832722c009001e 0x1cc44284e0d8572 0x20a2723c8231052) (w 0x4244884e498e62 0x55c63082849c97 0x1dd63ba8e369c9b 0x203a6d7cdaf1bf1)))) (q (q (q (w 0x29bc4874e4f885e 0x29be08c837c921f 0x1074728c7171749 0x28c2b580c89ca7) (w 0x395e0f789929cab 0x39664c4861b1339 0x126a5c2c82d1709 0x119c0fb8da30646)) (q (w 0x25443854e5b9072 0x25743964e5d9206 0x1f043688e409cbf 0x126c715876a9c83) (w 0x38e61f28e389c57 0x398618083071171 0x2adc731c6d10f81 0x99435f4e419c82))) (q (q (w 0x20b47294e658e6a 0x382c1918da29ccf 0x382e41c87af08c2 0x3c004800d126d) (w 0x117424b4abb9576 0xe6c22f84969cd3 0x39b62db8aae9cd7 0x37ca720ce41157e)) (q (w 0x238c22a4df383ea 0x39be3c5882891c7 0x55a717ce2f1791 0x2d444084e7199e2) (w 0x120c5ff88109ce7 0x39de3ec88049ceb 0xdea73cc8990355 0x333e5938b51199e))))))) (q (q (q (q (q (q (w 0x368a73dc48311d2 0x365273ec839162e 0x20e41918317162e 0x10440838e049b2b) (w 0x3a065a8880e9cff 0x126a670cce106fd 0x38aa741c32b03fa 0x210c195857d03fa)) (q (w 0x37042a186b29c57 0x3a1612586810d9a 0x365436e87310a4d 0x202a743c8390e62) (w 0x6c40634e898e4e 0xbd415841b1819a 0x1e2c3ec86c30d7a 0x3a2e40388030e2e))) (q (q (w 0x2732746c7511001 0x2c4a747c5630ade 0x1f644004e9191aa 0x32b4609823e9d27) (w 0x1cd43624e958742 0x39c673884829d2f 0xac462487171001 0x3a6e3e48c4c9d33)) (q (w 0x335c23b8d131d29 0x3a560068e3e88ef 0x1cc440f878b0d7d 0x1af274ec6db1066) (w 0x1cc435b881f0f16 0x3a7641986db1d3a 0x30ba74fc8db1299 0xdfa617c5fb07ee)))) (q (q (q (w 0x2f044534ea19652 0x3326664868e9d47 0x2bde57b800f1ba9 0x24ba6eac11919c1) (w 0x10e46ea4e739ce6 0x2e765ce86689bab 0x53646c88870299 0x552752c82b1749)) (q (w 0xa0e1418c6198c2 0x34ec68582f918e5 0x19ba685c1fd18ee 0x17ec3344d3b8abe) (w 0xc8c18b82b09d4f 0x394e7298b169d53 0x3aae0ab83970cd9 0x42756c9310ccd))) (q (q (w 0x264a757c1070212 0x342e55589eb1a16 0x652758c32b093d 0x322759c3731b56) (w 0x344964eb58632 0xdea75bcaef001e 0x1de475cc8e9164e 0x3af661784811d77)) (q (w 0x121275fc0f90955 0x3e47574b7b96f6 0x333e21d8cce9d5f 0x1b0c35e82f504d5) (w 0x334e6778cd29d83 0x39ea342c7010d09 0x36941b74e7b8876 0x3b0e17c87449b4b))))) (q (q (q (q (w 0x202a762cdcf1d49 0x202a5c5c6691716 0x16fc7204ec78f92 0x198e33187e69d93) (w 0x3214158846d1041 0x67a765c3250632 0x185c5a74ecd811a 0x2840644ecf8e2a)) (q (w 0x11d44104ed18632 0x11bc6a14ed38e72 0x41c65d836e9a87 0x3b246438e409dab) (w 0x3b2676587689c83 0x27b22d0c5a106e5 0x16dc50c4ecb8232 0x1a2e383868a9daf))) (q (q (w 0x3b6608c843906f5 0x30ba70bce170cd9 0x46421c8b051d76 0x46421c81aa9d77) (w 0x37ee6fd830c9db7 0x217c08e825106f9 0x1aba08ec8b9196a 0x385c76ec53d0a72)) (q (w 0x32c00f80c89c2f 0x3b8639887649dbf 0xe42771c3090909 0x1b7435e4ee584ae) (w 0x1b7c6554ee78e62 0x33d608c8cf49957 0x1af4673cce70d7d 0xfc43f44ee98f4a)))) (q (q (q (w 0x3bb606b81749dd7 0x324065801f0131 0x155402680ae803f 0x2662a684dc809b) (w 0x1ffa057c7af19f1 0x3aa469e4eef8e1e 0x34fe69f84071b36 0x36526b4c7b31ad1)) (q (w 0x1fba778c7ab0e62 0x1c443b54ef38e0e 0x3bde3bb85aa9deb 0x3be63348b890b55) (w 0x289277dc79d0f71 0x1d446fb4efd9086 0x33e439c8d9b092e 0x18d43e48bae9dff))) (q (q (w 0x3c06131838e975f 0x15c17a86bb04d9 0x3c0e4188cf88d77 0x70269fc8431a7d) (w 0x2c5c24c4f058142 0x1ddc77c4f079ad6 0x1a7a785cc4d1e13 0x2cbc3f84f0d9aba)) (q (w 0x3c3e04580cc965f 0x1a72788c5890b45 0x1f12789c713046e 0x1b6c3e24f158f4e) (w 0x1afa78cc7a71e2f 0x19b235bc6bd0d6e 0x1a7278dc1df0c62 0x2c942d54f1d8d06)))))) (q (q (q (q (q (w 0x3c8637387c49e3f 0x1a0c34d4f239066 0x30a793c6d51e4b 0x35d2794c0a105d2) (w 0x4ec4734d7585f2 0x9a468a4f2b826a 0x1ea40a38cd69e5b 0x20ec79041478682)) (q (w 0x24bc3bb8f1e9e5f 0x31a4b6c66d12da 0x82c02681410092 0x3bfa026c1b30b62) (w 0x14c13645b19ca6 0x10141908c829dff 0x106430d8b789e3f 0x316e62d86689e63))) (q (q (w 0x1e9c36a86830d6d 0x16bc5c886ae9e67 0x2e465c886b29e6b 0x36da78fcf1f18ed) (w 0x35d46424f378f4a 0x3ce65fe88251046 0x311279dc2e904d9 0x40c6b94c458836)) (q (w 0x6cc0dc81969e7b 0x3cfe2c18ef88373 0x12127a0c5f30c4e 0x1ef2706c3f51c1a) (w 0x4842d64f438f32 0x2efe1d78bbe9e8b 0x29e27a3c6830f2d 0x7943374f498b72)))) (q (q (q (w 0xdbc1a28e3e9e97 0x3ac0a84f4d86ea 0x3d460f881509e9f 0x2d227a6cf4d0b45) (w 0x29e27a9c62f0876 0x1ce44124f558b96 0x209417d81c89eaf 0x3d6e2e28a789eb3)) (q (w 0x39227aec57f0cf9 0x134435e4e498f56 0x3d863d5873d1ebf 0x1cc440f4f638d06) (w 0x2445a04f658f56 0x1cdc32388249ecf 0x3c00484a09ed3 0x3dae166823c8943))) (q (q (w 0x168a7b6c419100d 0x192c4124f6f8d32 0x1cdc32a88249ee3 0x3dd630d88049ee7) (w 0x1f547bbc4171001 0x1f5460a4f798e3a 0x340668089429ef7 0x5427bec7d51da5)) (q (w 0x29f25a1c5ad1686 0xcdc6f24f499e92 0x3cde4158f369bcb 0x120a7bfceb90901) (w 0xf544114f818616 0x23a458243db87b6 0x3e163e48ba89f07 0xd726f2c44d1bc9))))) (q (q (q (q (w 0x226446c4f8790d6 0x3b6421c81a71133 0x1c3c34e4ed98232 0x3e2e3c58ee89f13) (w 0x3b0e40f8ec31045 0x3d127c6c4b90d35 0xd6a7c7c4a7094a 0x1ef27c8c3370f42)) (q (w 0x2eac1bd4f938eda 0x3e565b184949757 0xdea7cbc7510935 0xd6a7ccc1a71132) (w 0x75c2404f9b866e 0x1daa7cfc4391f3b 0x1b2c3dc4fa1864e 0x128600684a09f47))) (q (q (w 0x1282749c70f1d25 0xbac3b344a1951e 0x3e9e16987229f4b 0x2f7a7d4c6830d3d) (w 0x10ec23f4fab908a 0x15242a588249f5b 0x3ec6046819a9f5f 0x3ece19b843b06f5)) (q (w 0x3325c6cb8d1021 0x3ede2bb8fb5811a 0x354a7dcc3b30f89 0x2a527ddc7d5083e) (w 0x1da27decf550f7a 0x152c3b14fbf8ac6 0x12843748fc18ed6 0x3a4c3eb86171d52)))) (q (q (q (w 0x2a143878d531786 0x2a545478fbd0f36 0x28c2250ca791eaa 0x12842098fbd97d6) (w 0x3d5454a8a991c52 0x3d5454a8f4314c2 0x29864168f7c8943 0x37ea714c6c90f81)) (q (w 0x3c92500ca8d1402 0xc4c60b4a8d8972 0x16c13c8c49142a 0x1ba40aa87c11aa6) (w 0x222441687d50486 0x2a746718a99150a 0x1dcc3cc879b124a 0x1ef47c781211ea6))) (q (q (w 0x2a3c2528e3b14fa 0x3d5454a8a4b094e 0x3d6c54084a103e2 0x2a447aa8a951f7a) (w 0x292e39d87628943 0x128625085cd1355 0x19a24d5c1eb0901 0x3ebc3b34a7d8c62)) (q (w 0x12862508a789503 0xe62547c2610535 0x3dac34d4a9d885e 0x37ee3c88c178d3e) (w 0xa6a71dc3ef0901 0x21045e14f2584be 0x3d6e3da83989eab 0x1f54387882d0ffd))))))))) (q (q (q (q (q (q (q (q (w 0x3df641d87c49ed7 0x16a27c7c25f0729 0x3ef625384a50c62 0x38627e1cb250b51) (w 0x1b6c7be4fc58202 0x8c407983709f8f 0x3f2e165823c9f93 0x2dca608c7af1821)) (q (w 0x1b3c5488a150e1e 0x11cc1cc4a158d92 0x28543e04fcd8f5e 0x1e6c54c8a8514f2) (w 0x2fac51887bd0f32 0x1b245cb8a90942b 0x2a645428a790d06 0x1f043de87990f36))) (q (q (w 0xdba50aca151512 0x8c46294a31873a 0x167c34f4a91873a 0x3f3e1f884809533) (w 0x24327e8cb4b06f9 0x2aac0068009001e 0x370e2368dc29fa7 0xc641588c851976)) (q (w 0x3fc4864fd5864a 0x2340cb4fd781e6 0xbbc3a34fd98c26 0x8c41a1836c9fb7) (w 0x2eee1878bba9fbb 0x103439a83130ec5 0xc4c14e4fdf900e 0x1ecc1c84fe184b6)))) (q (q (q (w 0x3f963d586bc9fc7 0x3f9e29085d909f9 0x1b127f4c7b318c5 0x2f227f5c7310f56) (w 0x8f27f6c4450896 0x1a6c1648fef8062 0x94a7f9c69d1fe3 0x94e35786b305c6)) (q (w 0x364a7fac68314c5 0x77c4c54d938aca 0x7c461e4ff783e6 0x3fe63b9837a987b) (w 0x3fee20c8843100d 0x39de158840d1ced 0x24006800f12c5 0x3e44314ffd9372))) (q (q (w 0x2ff40574fff8b16 0x4845a5837a815f 0xac2800cb25164e 0x200c3ff82d1079a) (w 0x2bbc0048eb6a007 0x73e0e78f4e9d6f 0x40163648c391ac9 0x30a24c8c99106b5)) (q (w 0x56a614c7c907fa 0x1b647fa500780fa 0xbec2ab87449feb 0x402e29c8254a013) (w 0x403621d862f1831 0x3412807c5cb1405 0x31944c187bd0eda 0x404e3b887bca023))))) (q (q (q (q (w 0x18f480890158b56 0x17ec1fb8c4ca023 0x406626385aea02f 0x3b9280dc2c50529) (w 0xc2c738501d88ba 0x1b243dc4e7180ca 0x40860848b38a03f 0xa6a5e8c13f17a1)) (q (w 0x3852811c22f0042 0xbac14b4e158d96 0x404608d9010a04b 0x409e12e80d70281) (w 0x255a697c2651a5d 0x2e5c501495791f2 0x28125cbc799141a 0x2e842d550298e1e))) (q (q (w 0x1e6c8148a0c9743 0x1940ab4a0d8f32 0x235c4a586b0a053 0x18443908800a057) (w 0x40be11b8cd8a05b 0x16aa818c1fb0931 0x18bc80a50338ee2 0x28143418b96a06b)) (q (w 0x1b3c3688a07172f 0x28243e087bd0d92 0x1cc43d58cf8a06f 0x28145b98a02a073) (w 0x1b243658a0d13fa 0x282c3e087bd206e 0x1e6c5cb49fda01e 0x281c3e087bd0d92)))) (q (q (q (w 0x28248078a0b13fa 0x135634184d493fb 0x1bcc502c8330f89 0x1f24317880a940f) (w 0x283641a8fb89413 0x327a5b9c25b1d2d 0x3e525cbc8390e62 0x100c7ee4e9783f6)) (q (w 0x2c5c6994f95875e 0x34ce7838d6b18e6 0x282a783c4b90b45 0x76453e4a0b8b96) (w 0x3efe39b8fbea01f 0x40de242827b02ad 0x27f44ff8beb1415 0x1cc477449fd9406))) (q (q (w 0x280e1a3839093ff 0x200a505c08102b5 0x1e342d1503b8c2a 0x40fe2638c54a07b) (w 0x366a818c3b92061 0xc4468850418e72 0x411628b85fca087 0x411e31781f10cd1)) (q (w 0x38dc29c877718a9 0x34be3d98d2ea093 0x2e82825c3471a95 0x3c5a69cc5af1a72) (w 0x1b6c4ff4f179066 0x1dac2a5874893ff 0x10645f8454b8ec6 0x3e9e2998fa6a09b)))))) (q (q (q (q (q (w 0x3de20a3c3a1028d 0x20b481c4f799062 0x3f5e0808fd6a073 0x3c5a506c7a51419) (w 0x210c8264f178f56 0x383e1958e0ea09b 0x1ada74ec7ab1d39 0x1eac65546b78f4e)) (q (w 0x350e3d98d429957 0x2f42827c7a71e8d 0x20b47dd4bd18f6a 0x3f8636f8fe09f77) (w 0x3f9a7ecc2071fb1 0xed47e44fe78dee 0x2dce36f8b729f93 0x3b6a545c7d51515))) (q (q (w 0x1f547624edb83ae 0x30a63d08c289d8b 0x30ba6b1c39b1ac5 0x1eac7434c2f83d6) (w 0x34ce41c8d329d0f 0x3b62729c8391ca5 0x7b47384ed983ae 0x25ce3d189729ce3)) (q (w 0x3ce265bc79f196d 0x1eac7234f398f5e 0x25b6317896c9c8f 0x11da2d8c8390b61) (w 0x1b7c7ef44778742 0x13633a804c9fbf 0xcc619882a90665 0x43e08780070221)))) (q (q (q (w 0x44632d85090cb9 0xcce36087850d89 0x3f2232dc7a51e45 0x1b346e0465d868a) (w 0x1b064158ec48ceb 0x11da362c5051d0d 0x56402644778f52 0x1b3c3688ad4809b)) (q (w 0x289c03f899a82b3 0x3a1e54f87bc9b83 0x3b165138071152d 0x14b6294852d0335) (w 0x1a3a791c2291c45 0x3f26340821d0f46 0x37464fe80e91ba1 0x201c716878d1edd))) (q (q (w 0x41c20f861b1006 0x3a560078e949edf 0xa3c27487690e76 0x14ac11f87210522) (w 0x168c1b782b10062 0x1e3c3ec87d7059a 0x38b440387030f1a 0x186c083841f17ce)) (q (w 0x33c70988ce851f 0xd741ac82db078e 0x21ac62c837d04fe 0x92c19b88db115e) (w 0xadc1ac429193fa 0x22bc435829104fe 0x9fa148c24b066e 0x1b3416c82e71d46))))) (q (q (q (q (w 0x217a16cc6750496 0xdf400e8e13019e 0x24f4593835d0d1e 0x1e8c45488a717de) (w 0x1a041bb84a1066e 0x27f412586cd043a 0xa4400a835c8e07 0xddc250833710d6)) (q (w 0x6428e84b08523 0xa444a1868f0d1a 0x22e447d87030502 0x1a0412586cd0f46) (w 0x1be410e833705b2 0x1e0216cc9fd0cea 0x12c22c3c7d30b0e 0x1474381c90b11ea))) (q (q (w 0x1e042c38e008f03 0x1a3428e82b905b2 0x1e8c14889430d1e 0x1be474283770942) (w 0xa0401d827f0cea 0x1a0412586cd0d66 0x88c1ae427f93fa 0x93402f82808523)) (q (w 0xb664178c3e849b 0x1f1228ec8371eb9 0x1daa2c3c7a90756 0x1f4e38b8781864a) (w 0x201a467c6f31ef9 0x2c947e848fb8a56 0x45c2d64e01964e 0x1bcc2c34e2d8b0a)))) (q (q (q (w 0x3a8e2bc867c9d0b 0x2302704c7af1c11 0x23064fe830d1402 0x1e5a500cad91c89) (w 0x39163ea8ad98f5e 0x3d7638b841d100d 0x55c0aa80cf1c05 0x45c2d54fd193fa)) (q (w 0x3afe0848ebea0a3 0x3afc829c4e10b45 0x48c19f837ca0ab 0xcc29880968247) (w 0xc9c57740978b36 0x2bbe24e85319776 0x2eee32a864f1d6d 0x415e31a86311585))) (q (q (w 0x415c4f6862f13f5 0x415e39f882893f7 0x30625c4cb890b5d 0x4166092863d089a) (w 0x416e4c581e91385 0x416c0e981dd1311 0x1b1c37f8d1a83bb 0x20ac61f46ff8f56)) (q (w 0x15cc309867c9a37 0x117c1d1838ea0b7 0x25ce49e8972a0bb 0x3b8a518c3411461) (w 0x11d46874ee383da 0xcdc75c847e9a1f 0x18dc4054eb98876 0x18e42d5505f8f9e))))))) (q (q (q (q (q (q (w 0x241412a46398236 0x15d42b48008a0c3 0x41963c885a2a0c7 0x46c833c1d702a9) (w 0x19b428b8668a0d3 0x32964fe8ca4a0d7 0x91a695c9fd1a55 0x27f4429424793fa)) (q (w 0xe4fe800290a7 0x218242bc9fd10ad 0x27f464d486193fa 0x217e4fe885e9937) (w 0x22ea45cc9fd1171 0x27f465a48bb93fa 0x21764fe885c996b 0xa9a458c9fd1161))) (q (q (w 0x27f471742a793fa 0x2f264fe8bc89c5f 0x1002730c9fd1cc1 0x27f4701440193fa) (w 0x389e4fe8e269c07 0x38f246fc9fd11bd 0x27f46ff4e3d93fa 0x37ae4fe8dea9bff)) (q (w 0x3fb208ec9fd0239 0x27f44c84fed93fa 0x27f62f086589323 0x2afa7cec4411f39) (w 0x26c22ddc9bd0b76 0x16ee2dd85b90b9e 0x2f2448a83090ac1 0x97414e4915916e)))) (q (q (q (w 0x2a842e189aea0db 0x30cc55845bb8b76 0x30ce41d8e848b87 0x1db466f81df18e9) (w 0x41be2208635101e 0x84a838d06b09f9 0x295a452c85f114a 0x2dc2839ca550d96)) (q (w 0x2374495507597d6 0x14f483cd04520ef 0x2a54334866d20d6 0x24d483a80eb17d6) (w 0x1be40ef848111e2 0x302c31a8b111022 0x218283ad06f0882 0x39c0d381a9007a))) (q (q (w 0x24a482280ef02f2 0x41ac29e84fd1166 0x225c37c86690cda 0xf6478893511d2) (w 0x16ea073c6d709a9 0x3ef47a440ef8f6e 0x1204474803d164a 0x2c44605906f20ea)) (q (w 0x18d4220881103be 0x6a636f8af8807b 0x1a0c12f86d90d7d 0x1d942ab80c689ab) (w 0x12022ddc7170596 0xf444bc98511e6 0x1d9201ec1df0882 0x21ba459c2cd0586))))) (q (q (q (q (w 0x346a437c06710a6 0x1e9c5754d1b8f4a 0x344b24f498f4a 0x2b2e565800f0012) (w 0x3ef638a856f0ec1 0x3982837c86109f9 0x41d624084850862 0x3ff2753c1eb1d4d)) (q (w 0x39f478185e10aa6 0x104c6fb8b870a5e 0x41ee73389b91ca6 0x41ec3d28e151379) (w 0x26e47299039136e 0x1f544188d53136a 0x81424d49b98826 0xdf43be86b0a0f7))) (q (q (w 0x26e44dd507d9812 0x41fe0e989a09373 0x1882294c52911f5 0x23ee40088070fae) (w 0x3c0a840c21d06b9 0x1e44b15041a082 0x420e372872f053a 0x421614e8023052d)) (q (w 0x273a843c78f0ffd 0x32bc199508981d6 0x42361cf8d78a117 0x242a847c39d1959) (w 0x31aa848c62d0c4e 0x31ae1c78a9b04ae 0x424e07f839f1ae5 0x2c1284acbfd1051)))) (q (q (q (w 0x1ecc7c74b05976a 0x40861ce90209f1f 0xf7284bc1090b45 0xdea84cc78b0f26) (w 0x2aaa84dc3370242 0x1ecc26a509d8b96 0x427e4fd8b1089ab 0x2bca850c6d30d7d)) (q (w 0x1b6434e50a38f82 0x242c47c8254a14b 0x42a63c48da4a14f 0x31625c9cb9306b9) (w 0x92c66d50ab8496 0x1c0437e8f8c99b7 0x1c060ea81548dfb 0x20d641a87a51041))) (q (q (w 0xe4a856c21d06ad 0x1a32857c3911dfe 0x3bfc1c84d019a02 0x3e8a77fc3411bc6) (w 0x221c0e750b18f46 0x42d63d58820a167 0x16ba85bc1211c01 0x218483050b98242)) (q (w 0xe642638ce4a0c3 0x42ee3d986c719cb 0x2aac37e8bdd1401 0x1416287850b0a0a) (w 0x142e34e8fef0d35 0x3c0a287c5851211 0x48473d46fd8f56 0x16ba484c62f03e2)))))) (q (q (q (q (q (w 0x3a02555c62f1ea6 0x120c3de88e90eda 0x371e6e38f449cf7 0x89285ec3410721) (w 0xb9c5e4401b8036 0xf841f688ba844b 0x66c0138198a17f 0x2e7e5cf847e804f)) (q (w 0x32d2860c3f51791 0x1b3c3e050c38e56 0x10bc0898398a18b 0x13340938d2ca18f) (w 0x43260f884829a5b 0x35f2865c78906d9 0x426a499cc691266 0x29ec4084c25984a))) (q (q (w 0x48421d8f531696 0x1ab46204c698c5e 0x18bc7a98aab1696 0x35f6090843b18d2) (w 0xd5a866c5f31a55 0x2e7424250cf842a 0x29ee5a58a7a973b 0x4847c290d19692)) (q (w 0x1e8c1ac50d38876 0xb411e50d5843a 0x43661ef835aa1af 0x3bfa85cc62f2171) (w 0xce41ac4eff8736 0x18cc394880aa1b7 0x253e42e894e8c67 0x231a86ec85f1cc1)))) (q (q (q (w 0x231e2c58349026a 0x1412851d09d2145 0x427457990a30d92 0x32d41248c9a8a0b) (w 0x45c08f886095e7 0x428e1ce8b0ca13b 0x2e8a7e7c1f11f9d 0x15ec33e4ba38bf6)) (q (w 0x84c45888a0a1bf 0x10fc21a88b8a1c3 0x4945a58a32a1c7 0x17dc69d50e58c62) (w 0x34b61288d2c9a77 0x1ac617082e70d61 0x11fc62c827506b1 0x9d647988db10d6))) (q (q (w 0x3e0223fc3491169 0x47c0a948b583e6 0xbcc1364c5980be 0x3f3423981c9009e) (w 0x210460a4f8183f2 0x277c7e689c2982b 0x17744b050e79392 0x25863258f808bbb)) (q (w 0x18ec2d485431d8d 0x154404e84dc9f03 0x1472874c4f30196 0x20dc41250eb8c96) (w 0x1c243f450ed88e6 0x99439a8332a1df 0x43ce0228280a1e3 0x32d2229c8e108a5))))) (q (q (q (q (w 0x1f343f450f5860e 0x295470c8adea1ef 0x43ee0b381c0a1f3 0xe543d987af15d5) (w 0x43fe1f78356a1fb 0x396e72d84151b45 0x44061f6822106ad 0x3dea881c3f521dd)) (q (w 0x27044cf89bf105e 0x27ba7bdc9a51366 0x1ba43b551059b22 0xe7c5fc51078e1e) (w 0x4414529510981f6 0x43de1f290f6a20b 0x442e2098845093d 0x26944df89b91381))) (q (q (w 0x35ee2828d7aa21b 0xe4a887c2690d85 0x44463c187c71c9e 0xe4c22b845d0561) (w 0x1b747f551138a0a 0x85c1f68356a22b 0x111e3e88446a22f 0x84288cc45f0931)) (q (w 0x84610e8337042e 0x203a88dc09d00b1 0x3f9288ec7d1078e 0x447e36987310d06) (w 0x2ba890c7af0731 0x14145fe40af8a0a 0x1a8a891d12117fb 0x436a892c70f0dd2)))) (q (q (q (w 0x106424d50db87d2 0x44a63fe86a0a24f 0x5fa04dc2e50135 0x1de43f342e58792) (w 0x29a45bf8a708793 0x3dac5204b7f94ea 0x44ae5238a3b148a 0x9b2896c3b106e9)) (q (w 0xf345e5512f809e 0xb243c28da3187e 0x1c3c37491250d36 0x2f2e28287d51aa6) (w 0x27d2879c03b21e5 0xdc14051319c12 0x10687985ad0082 0x37627e5c0291f95))) (q (q (w 0x133a6ecc7af08c2 0x1cc485a50f385ce 0x1a0c39890a0a267 0x118441150a18f56) (w 0x44144d951358f5e 0x44de3c5869aa20b 0x44e63d5873f05b1 0x8f289dc6d30d35)) (q (w 0x92c12a513d8e3a 0x5f40bd8480a27f 0x44ee341913a82f7 0x28ec51e8b5d1482) (w 0x2c5e2828b16a283 0x27a158c5050561 0x14145b1409f8a0a 0x1446282851096c7)))))))) (q (q (q (q (q (q (q (w 0x320a62fc50518bd 0x141464f4c838a0a 0x1036282840c993f 0x311a65dc5051975) (w 0x14146394c478a0a 0x34862828d2098e7 0x358a69ac5051a69 0x14145f64d638a0a)) (q (w 0x31de2828c7697db 0x31226cdc5051b35 0x14146d44c498a0a 0x36362828d8c9b53) (w 0x36126bbc5051aed 0x141454d4d858a0a 0x2628280089537 0x34226d6c5051b59))) (q (q (w 0x14145f44d098a0a 0xc86282832097d3 0x3a006c5050019 0x141453f400f8a0a) (w 0x38ae2828e2a94ff 0x3652745c5051d15 0x141474c4d958a0a 0x377e2828dde9d33)) (q (w 0x3b5273ec5051cf9 0x14142d84ed58a0a 0x3aa62828ea88b63 0x34ca764c5051d91) (w 0x14147294d338a0a 0x3bc62828ef09ca7 0x3ce269fc5051a7d 0x141478f4f398a0a)))) (q (q (q (w 0x400e28290029e3f 0x3f527efc5051fbd 0x141473b4fd58a0a 0x418e28290629cef) (w 0x3a5274bc5051d2d 0x14145cb4e958a0a 0x42562829094972f 0x32ba845c5052115)) (q (w 0x14148204caf8a0a 0x14162828c6aa083 0x2b4a15fc2bf1fd9 0x259a635ca39220a) (w 0x4ec1c74fed8012 0x270c6c889dea20b 0x10dc45c49df9392 0x240078958a287))) (q (q (w 0x4516007891092b3 0x24007800d12bd 0x451e393876892bf 0x3c328a4c6df1fd5) (w 0x3fb28a5c2310dd6 0x1a727f6c00f001a 0x4536375822d0e26 0x1bac11687130d45)) (q (w 0x2f5e7298bd6a29f 0x239e004800f11cd 0x2f5e209883117ad 0x2fa47ca87d92059) (w 0x2efc1878d0d0a62 0x14c2729c4132216 0x40b624f849908ae 0x101c6cd85311a79))))) (q (q (q (q (w 0x3b4c6d44d3da05a 0x454623a8f56a217 0x1a0434651539892 0x455e23a82b0a2ab) (w 0x20a28accd771461 0x456e3c78343179a 0xf741c881ad204d 0x1ebc28282b1068e)) (q (w 0x94e7098252a04f 0x1fc2709c0890065 0x1de41ac515d87e2 0x3c363778f0ca2bf) (w 0x45127d4c6d91f51 0x22e28a2c009001a 0x241a8b0c3e107da 0x1faa8b1c13b026a))) (q (q (w 0x1ce4624515fa2be 0x459e0f68988a2cb 0x45a6375870f0d45 0x7228b5c6810d1d) (w 0x1eac23688252012 0x3d628b6cda90562 0x11d44124f5988ea 0x2f2e4168bcaa2df)) (q (w 0x415e3d5847520ad 0x2e127accf5922d9 0xa728a9c82d22a6 0x3ea28b6c3290dea) (w 0x2ff47724fa98462 0x2ff465d8bd89dcb 0x76c4c34bd988e2 0x45ce05080c2a2e3)))) (q (q (q (w 0xac28bac05d02a9 0x73a8bbc313063e 0x59c15841cf8236 0x10340cf81990116) (w 0x45ee118908ea2f3 0x45f623784690561 0x409a886d10d1351 0x118424b830f0636)) (q (w 0x15342a7881ea04f 0x154c32c517f89ba 0x14128c0cdb719f2 0x1ce43b4450597fa) (w 0x1dac1778c48a307 0x1c542b78fbd1002 0x193c32a890e9f7b 0x3c0068010a30b))) (q (q (w 0x8c478651878012 0x3d408189629e1b 0x366c24b5189933e 0x1cc418f8762a317) (w 0x34473518d8dbe 0x2566006895891cf 0x3e3a8c7c4570561 0x354415851918682)) (q (w 0x1e4c5315193881a 0x84a8cac6e51f1e 0x2114729519785c2 0x441612e91049ca7) (w 0xa7a8ccd1770539 0x8c47ca86ef0a62 0x1b4096815aa337 0x127c18d8b62a33b)))))) (q (q (q (q (q (w 0x11748c7431ba062 0x4d409d8964a063 0x467e2378bfaa31f 0x468662482eb0529) (w 0x46628d1d09d0b59 0x46547c784e7068e 0xd628cac6f504be 0x159c33e42bd857a)) (q (w 0x328415851999082 0x1c3c89b51a5a2fa 0x469e77786eb226f 0x46a64df89bb136a) (w 0x46ae8428241052d 0x126a8d6c5630e91 0x4d454b51af9d52 0x34a435f51b18276))) (q (q (w 0x46d62389002a367 0xd0466691131b19 0x46e680e8c72a36f 0x432a6c4c11b1b11) (w 0x468280dc2292036 0x211c74251a186d6 0x46e61a091b8a377 0x40ea8ded009038d)) (q (w 0x4654694503b907a 0x1b8c59e8a6305f2 0x1ea41ca8793071e 0x46fe1598bc8a32b) (w 0x3c528e0c01310bd 0x8b466c51c38dc6 0x45b603f916c845b 0x27328e2c7350d7d)))) (q (q (q (w 0x15d44e651c78c06 0x32146e151c98ad2 0x2e447a24dc38562 0xc4c12c829c9723) (w 0x47360908150a397 0x46628e7c6491399 0xa1c1b651998c92 0x474639d8766850f)) (q (w 0x474e62487fd0626 0x2a5a8eac64f1399 0x1a46f051d78096 0x37864208eee80d3) (w 0x476638786eb0d39 0xac28edc71d0561 0x1b945474cd999b2 0x3f746ad8cd8951f))) (q (q (w 0xa6c14f82e91892 0x8c404086ef19b3 0x3ec65d83749fbb 0x33661188cd881f7) (w 0x2dca547c071151d 0xac28eecfe109ce 0xdbc1ba83430452 0x1a618e8068a3bf)) (q (w 0x3be28f0c4c910cd 0x2a4c25451e383b2 0x18c48f14f0d9e1a 0x47961998ae6a3c7) (w 0x2732669ccd302a9 0x1d0c41451e78e6e 0x330c4e6865523d3 0x348a8f5c7890f2a))))) (q (q (q (q (w 0x260c4094d238faa 0x16a44908c651296 0x204e264863b0e52 0x12ba8f6c25d152d) (w 0x33648ec807700da 0x47be118865d0dd6 0xb6639e87ab05b1 0x471a8f8c73d1399)) (q (w 0x12d435151c78c26 0x1a0c8ec51f38e22 0x475632a91d4a3eb 0x327a503c7a5140d) (w 0x47de69084150e72 0x24b28fcc06d1259 0x1c9c19941298252 0x18ec2648f34a3f7))) (q (q (w 0x8cc25e86a28c77 0x59454b4f358dde 0x47fe3c2869ea3fb 0x3e3c1c788191679) (w 0x33140a8481984be 0x480e69384aaa403 0x9c240cc6e31031 0x90c1be520585d2)) (q (w 0x37ae1708deaa40f 0x1c2a904d09b06fa 0x11b4650494f929e 0x482e2b389cc9943) (w 0x1daa906c46f0731 0x75c0a8520f8ade 0x1bb63768586a423 0x97c53184e70539)))) (q (q (q (w 0x1334264906ea427 0x47ee26391faa42b 0x89a90bc0a30195 0x89e1ad835d07da) (w 0x18490cc85f21c5 0x48761828e74a437 0x33e28a1c4312285 0x487e3d5873f08ea)) (q (w 0x105c2038b6315dd 0x2fa218dc1fb0636 0x1c745d24aef861e 0xd1c8e282b08e3b) (w 0x1ecc8be83990f26 0x18bc7048b00a443 0x18c44fb92238c4a 0x1c5c8188496a44b))) (q (q (w 0x409a913c3a3064e 0x48a61d18d3d0faa 0x3a2a874c07f21d1 0x542915cb73081a) (w 0x46c908522d90fe 0x193c32a8958a423 0x48c62068802a45f 0x842919ce890d6d)) (q (w 0x322c2d542118436 0x48d61758be89917 0x338a81dc4192075 0x1afc35e8243098e) (w 0x48e67bc8b16a46f 0x1f5441085531b6d 0x328e0f78ca2a477 0x1daa91ec1ef2051))))))) (q (q (q (q (q (q (w 0x15f48a3523f8afa 0xf7c1ab51478656 0x312438e8da8a483 0xcca38ecdb708ea) (w 0x13447ed52438e66 0x12c26284f29fb7 0x846108835ca48b 0xac2923c717162d)) (q (w 0x1fc82152499a96 0x49366628152a497 0x200424b871716c5 0x4946164823ca49f) (w 0x3aa4929c7330ed1 0x1f5c3ec89cd1d1e 0x1a7425a8fef1eee 0x1b5c341870f0d36))) (q (q (w 0x3fbe2f089cc9eef 0x56a88cc1fb2231 0xba4199406f80de 0x1a6c89e869ea4ab) (w 0x40e49238762a27b 0x1a7a92bcef10e62 0x1b0a92cc4bd0476 0x1c9c3b1525b80a6)) (q (w 0x12d47e08e94a4bb 0x1a7434d87d71d52 0x28743688ac49f83 0x35966b28a24a4bf) (w 0xa72930c3471fc5 0x1e2c7e052638a62 0x3f063878d531d26 0x460237ec73f0df9)))) (q (q (q (w 0x48e45bc8db70bc2 0x1cfc35f52398f56 0x366c7548bdaa4cb 0x2b943878d53080e) (w 0x2f6e3ea86c902b2 0x47d2933c6d11369 0x32bc14b51f58462 0x3e54118822d0a62)) (q (w 0x3f044da52698d06 0x3f044f8526b9376 0x49be8188a5aa4db 0x27da92bc6dd24ad) (w 0x40c47f152718236 0xebc1a0825f1e46 0x105c58b86fca4e7 0x99492446fd9b36))) (q (q (w 0x3f02924c7b30732 0x40ac1be4fc18dd2 0x40c23b7c7730ede 0x15e48834f239e46) (w 0x29647e08a54a057 0x46be5b191aea20f 0x2b82577caef0935 0x7346f652759f82)) (q (w 0x48a493a8afc9bdb 0x95c8d55107a20e 0xd5a8d5ca550746 0x3a4c7545275998a) (w 0x1f5c399890ea4ef 0xb0c2948d530ec6 0x1a74285869b0592 0x29c4535870f0d06))))) (q (q (q (q (w 0x9cc36886cf14d2 0x134492152798d92 0x463638b918ca487 0x1eac1588caf24c9) (w 0x315e25a8c56995f 0x1d82929c56324a5 0x49ee39a92658ac6 0x3a4c3eb82b1121e)) (q (w 0x495293ec70f1aa6 0x1cd43b0876309be 0x1a6c25a927d1892 0x1b3c5358683205e) (w 0x200a26fc70f0d92 0x1cd415852558c12 0x1c5c3c587d90d6e 0x49268be9248a4fb))) (q (q (w 0x201c93fc7170561 0x200c3c587d91cca 0x4a0e23682b0a503 0x31e41c184e32229) (w 0x1c5c162876289c7 0x4a1618c8d1098f3 0x67c0b480931399 0x1ccc7af52878332)) (q (w 0x4a2617487629ebf 0x10342108739015d 0x45563669154a517 0x4a22946c73b0ec1) (w 0x2ffc66f528985ea 0x1cdc7f78822a51f 0x1c5c38a80af17fa 0x20b43ea8ba51006)))) (q (q (q (w 0x47547044fef8f5e 0x1d2e3a580aea523 0x1a7427482c30ed5 0x3fcc6a952938a16) (w 0x20ec38787830f0a 0x4a4c34d4ff38dce 0x78c4e952938dce 0x142c161869ca52b)) (q (w 0x1f5c3048804a52f 0x47ee12191faa533 0x34aa3a5c7170e95 0x4a6e407880b086a) (w 0x2ec28abc46d22ad 0x3994158529d8c2a 0x2c7294fc78b0fb2 0x1b4c78e52a1898e))) (q (q (w 0x2bc39f840c9e3b 0x1e2c3e39232a547 0x4a9639f80aea467 0x33e2951c4212545) (w 0xbb419747458e8a 0x1442176c0cd018a 0x157433652a7a2fa 0x1940f68e4ca553)) (q (w 0x22a448e8040a557 0x189431891308083 0x2eee5dd8e089153 0x438a898c7d923b5) (w 0x17c0aa51db9206 0x4abe90f840ca55b 0x200a958c64f12bd 0xce45e452afa55e)))))) (q (q (q (q (q (w 0x4ad610380caa567 0x10344019131100d 0x1d1691d8744a263 0x483295bc3cd0845) (w 0x400443f520d84ca 0x4aee39f8d2ea573 0xd6295ecca10561 0x4a3c63a4217842e)) (q (w 0x48363d9920c98eb 0x37606e85eb0b25 0x164e1a38fe907ba 0x39a2f5c3412041) (w 0xd0484940e78f62 0x40861ce91909fd3 0x490a849c6e923e5 0x1b347e451918dba))) (q (q (w 0x343e32a8d0e9f93 0x2f5a875c1ff21d5 0x21048154bd7875e 0x3e6e3ce8f9aa057) (w 0x3d7a732c7b31cc9 0xae46ff4f5f8dba 0x18e62c186389bff 0x42528f9c7a30521)) (q (w 0x1f8c8a050958f5e 0x41862529060a283 0x466a8dcc3af2371 0x32ec6e1519b875e) (w 0x40b61d1902c9b87 0x3baa729c3af1ca5 0x1e848ae4eeb8f42 0x20661d58818a2bb)))) (q (q (q (w 0xc6a7eec3b51fb9 0xe8c69e431b8772 0x47be1da91ee9a7b 0x4a2a921c6db24f9) (w 0x1d5c3a5527d905a 0x25b60ef896c8e97 0x456a853c4a5214d 0xe745ec515b8f12)) (q (w 0x45661ce915897b3 0x4852909c6e52425 0x210c9135215894a 0x49a636c9268a44f) (w 0x24ca04bc59d012d 0xc942dd49338d9a 0x44463c791108b77 0x468272dc4671cb5))) (q (q (w 0x20c491451a186ce 0x46ae15491aaa453 0x9fa26fc4df24f1 0x1e3c8f5427f843a) (w 0x47de41c91f6a3d7 0x40b2652c6fb1949 0x1b7c9155027a04e 0x13ac8e58720a05b)) (q (w 0xd0c158852b09da 0x3d3400282cd047e 0x20143ca85a30d32 0xdd430d836f0f1e) (w 0xa3a34cc41f020e 0x7d4034428f9ede 0x3d361d7926880d3 0x396a2ddc56b0b75))))) (q (q (q (q (w 0x46c8f14e5b9072 0x46ae18791aa9edf 0x47da8f1c47523d5 0xe8c81351eb8832) (w 0x3f1e3d38fc6a04f 0x3f1c57e86e11809 0x349e6938f2c980b 0x47de6db91392005)) (q (w 0x3a62915c6f11ef9 0x14e4830526988da 0x4a2e6248804a4f3 0x200c40387d924fd) (w 0x1da2947c40d24ff 0x13ca95fc5630e76 0x8c48ec52c189a6 0x4b0e04491b0a3b3))) (q (q (w 0x32ac531903f1601 0x1e0c3c783989957 0x473e32091cea07f 0x2012962d151251d) (w 0x1aac2d652c78f16 0x35bc8d252c986fa 0x255c3964d6fa2fa 0x1ace74f86b2a597)) (q (w 0x20b47f79165015d 0x254c3864e9f9cce 0x487c93490388e1b 0x2e924a9c82d0faa) (w 0x373e3ea92911b9e 0x364e32a873d1b25 0x21fa7f7c1e302a1 0x5a40e248d191a2)))) (q (q (q (w 0x494c174826aa2cb 0x1202966c6dd2322 0x7c44cf4c7598ea 0x4b3400452cf83d6) (w 0x12c27952d1800a 0x2e443be8ce2a5a7 0x7b4669477d8242 0x16c2794b9180ca)) (q (w 0x47548b74cd382aa 0x11d48f452d59b86 0xbc485051e98caa 0x178441252d7a072) (w 0x3ef43b1862105d6 0x3eec777870f0dd2 0x1f546a98c490e72 0x1cf47744621905a))) (q (q (w 0x19f2774c6830daa 0x15a433e4fbb83f2 0x7e48e7867c9f7b 0x2f8e08d8be2a5b3) (w 0x432496dd00111d1 0x492e2be924aa5bb 0x31248bb82570539 0x477a518ca310816)) (q (w 0x1b444f852df9892 0x1b2c51052e193c2 0x2b1a0acc159143e 0x26da971ca1d0d9e) (w 0x268a972c9a30d9e 0x1b3c5125267a4ce 0x28ac3678aeaa5cf 0x1c5c63c8800a5d3)))))))))) (q (q (q (q (q (q (q (q (w 0x20b481c873117fa 0x1ce43b04c798faa 0x18846a985791892 0x188638787d5105a) (w 0x4bae3c287930725 0x3fc63418ff11e39 0x20b481c918d17f9 0x2b843658aeaa31b)) (q (w 0x28ec3658a3ca5db 0x2ece5d98ac6a5df 0x1c9c1cc842f1021 0x44c36183330f26) (w 0x2d4462a85ab098e 0x4bc631787b3164a 0x210438786151fbd 0x4bd635385a8a5e7))) (q (q (w 0x4bde4da86cb136d 0x4be60408fe125bd 0x37266248dc90561 0x12ba97dc00f13d1) (w 0x4bf6006800f0012 0x200a97fcbe115b5 0xd1c65753018f16 0x2ff47f187932607)) (q (w 0x40941c8530584be 0x1fe43fe8dc904ae 0xd0411886a323fe 0x40968bd841d073a) (w 0x2002983cc931601 0x16c279874f0ea6 0x24e43e3888902ae 0x4c2639386691716)))) (q (q (q (w 0x1d34557903d1009 0x4c242f8928f1076 0x186c7e95309881a 0x1ecc9408bf10c12) (w 0x4c3625989cca617 0x1af4984874d2532 0x20ec557840d1ebe 0x18c90c8cdea613)) (q (w 0x31641ae9117022e 0x21ac4c1815102ae 0x31544928c651112 0x8749848a95098e) (w 0x2bc45218a2715ba 0x3d7c206930b1076 0x18bc0f887b31cca 0x1c5c92489ea98b3))) (q (q (w 0x1ecc94088010c36 0x3dd438b92a6a22f 0x20ec1e28aaf13ee 0x43c42065219a22e) (w 0x44c08d84c72432 0x43c631785ab18aa 0x103424082651539 0x544089921907be)) (q (w 0x249447988892422 0x31643c5879321e2 0x2a760f887b308f6 0x31664ed85cb139d) (w 0x2b3c984c5cb1545 0x2404805866ca61f 0xacc46690e3126a 0x8749538c7506ae))))) (q (q (q (q (w 0x289c56e89f707de 0x1a9457883c51486 0x9ec242490188f6 0x290c51383ef2623) (w 0x2a948568a18a627 0x4a045b385cb07be 0x19a42f893131076 0x2224435892f02ae)) (q (w 0x1b244928b2511e6 0x40da856c1f10f66 0x23345f7888711d6 0x2a9450c821d06ae) (w 0x24045b385cb07de 0x3154089811b023e 0x2a7462c90ad0b56 0x40de31781f10d92))) (q (q (w 0x286449c821d1f0d 0x186c3348aa5146a 0x172c4f54f878be2 0x2c84089920d13ee) (w 0x283a989c4c70b5e 0x12140ab835b04f6 0x2494479888910d6 0xf7c3c983332626)) (q (w 0x4a04732873504ca 0x7c43d986c9251e 0x41ac6fe866ca627 0x221c49a8e37247a) (w 0xd7446288cd16a2 0x289c56e9315843a 0x286298bcaf11486 0x172c5528aa9262a)))) (q (q (q (w 0x129c2c1931716ce 0x40dc3bf93158eee 0x486281bc1f10c5e 0x1e2c3c98ef90226) (w 0x4c2c9408f5f0be2 0x1ecc63c93070c5e 0x12048638150a433 0x1e4c97888e910fe)) (q (w 0xf7c2068e6504ca 0x4c1c0f8847b2432 0x602863c7b318f2 0x4184652808507e6) (w 0x24bc2a1889516a2 0x2163348b8b1272 0x9ec29c8a23214d 0x24d424281570cda))) (q (q (w 0x26144c188f31112 0x150c853418183e2 0xf7c0c086fb1016 0x17c42fa85f92502) (w 0x315408b811f010a 0x431c62c90ad0b56 0x2f8c31781f10d4a 0x1b243d98c79260e)) (q (w 0x290c3d18adc810b 0x1db43b880851076 0x3e1c9894181a06e 0x31e4983862f03e2) (w 0x172c4804a238dba 0x3154089811b023e 0x43c62c90ad0b56 0x2143bc876d1446)))))) (q (q (q (q (q (w 0x4c1c317818103e2 0x2012042c6dd18f2 0x1cd43a6878b081a 0x9a426b83330d86) (w 0x186c07b8105152e 0x2f8e41d86dd0f66 0xf4089811f1201 0x42b41f785ab18aa)) (q (w 0x2b743d18be318b2 0x21441d8aaf1486 0x4c1c317818103e2 0x43a042c6dd18f2) (w 0x4c5c41d8a230b96 0x1dc43bb84a70b06 0x60431780850efe 0x1b7463c930703e2))) (q (q (w 0x43e2e88d96810b 0x2160428181a61e 0x288e908811b1689 0x19b431485391bf9) (w 0x24d462a923d20d6 0x23144668b25110e 0x2aa450c821d06ae 0x172c1f78aa514f2)) (q (w 0x3e1e31781f116ce 0x315408987a31201 0x2fbc59280410b56 0xfbc10e8357118a) (w 0x3e1c5218a2715ba 0x21451190c718b2 0x4c1c3178b7103e2 0x4c527c3c6dd18f2)))) (q (q (q (w 0x18bc7c3877f0ee2 0x31e49838b7103e2 0x1944cd4f878dba 0x6067c38180a06f) (w 0x4c1c5b88be31539 0x21049878aaf18f2 0x290c56e87a30dba 0x240254ec1811076)) (q (w 0x1042d58c550226 0xd5c4628bef164a 0x288c54e8c5907de 0x1e8c513821d010a) (w 0x7c441d8a4315ba 0x2104987862f16e2 0x1b7463c93070302 0x1ddc2c193168083))) (q (q (w 0x7c431780410efe 0x290c56e930f0f46 0x60441d8841152a 0x1b7463c8b71260e) (w 0x202c71b8b828083 0x261483586fb1632 0x21625387771272 0x10452d83bd1f8d)) (q (w 0x172c57c404188f6 0x542480caad0303 0x2d160898a9d968a 0xcec08b920106b9) (w 0x2f8e71b8ca49707 0x2a762c281171539 0x264258dcb1b02a1 0x1e8c88083570446))))) (q (q (q (q (w 0x25ce5f789729323 0x1202020c0411201 0x10b45574901a1c6 0x31e665c8af898b3) (w 0x2b7455285c71589 0x4ec09a89669973 0x1f5441592ae92cf 0x20ec38792929f0f)) (q (w 0x172c55650ad8d06 0x316290cd0ad218f 0x486402052af8b96 0x1a6c3878af8a433) (w 0x2abc34186d70972 0x1c3c7f88f54a617 0x486498553138da6 0x185c47340418082))) (q (q (w 0xe9c78a52198c0a 0x3c565278a65107e 0x21ac5a88cfb06b9 0x446a67dc939125e) (w 0x9a426b813b00d6 0x1b842e58f14a237 0x118491d530b8082 0xe5e1cb8150a62b)) (q (w 0x4c5e318811b0cda 0x2de27b6c61b1ed9 0x15f43b453198dfa 0x33ec8a3899aa637) (w 0x1e8c755866d00ca 0x1cd43b44cfb843a 0x38ac1958d9b228f 0xf7c2f89280a63b)))) (q (q (q (w 0x2fbc49c83570cd2 0x4c7e3d988811112 0x266c08d931d13ed 0x156c98f923d02a2) (w 0x1b7492b8b0119f6 0x33ee57c821d244a 0x276c22f832b224d 0x7bc0f289f71336)) (q (w 0x2b7467d81cd03b2 0x26f45218af91eee 0xb46c34cfb944e 0x1b5c25c8c39227a) (w 0x2be27bbc6830c36 0x29cc67d91279086 0x1069858a5b0082 0x2abc67dc5c5159d))) (q (q (w 0x126c18a8be8a27b 0x4c2c020913c97d3 0x22a64548afc8083 0x2a0e3ea8a83169d) (w 0x31748a084b91469 0x45063de8bdd0f3a 0x2c9480a530b8d4a 0x18c408d815110fe)) (q (w 0x1069858040a02b 0x11cc98ec73d1051 0x29dc71d8a46a63f 0x201271dc42f08e6) (w 0x4c86953840d0e2e 0x28ba991d0490cd9 0xcd41cc532597d6 0x3bf677e8a12a64f))))))) (q (q (q (q (q (q (w 0x213a112c5430449 0x350c20653298b8a 0x224082819ea657 0x4cbe2a09060a65b) (w 0x5a40db90630189 0x4cce05181c8a663 0x18447e953358c92 0x1b5c61c53378c02)) (q (w 0x152406553398d06 0x1a8299dc0a30392 0x127a99ec71b097e 0x26ba91ac499246a) (w 0x2ab299fc9b30b8a 0x4c9a9a0caaf1866 0x31c41ad9327885e 0x29cc4ed922507de))) (q (q (w 0x4d163718586a687 0x4d0e12f87b32686 0x97c1d588192329 0xd6c99384809033) (w 0x23cc40c8a731612 0x2c028cac25f0f66 0x20644e689f7263e 0x24e433486250c5e)) (q (w 0x4d0c3f987f7232a 0x17c43d981130236 0x186c66e86170c0a 0x46569a292249033) (w 0x38ee5808e3b2639 0x32044ed89cd13ee 0x189431791950fe6 0x23c449c8669201e)))) (q (q (q (w 0x20640a888871112 0x186c302861719ba 0x2be240cc7b30be2 0xeac4fb917d0e2e) (w 0x44c08d903f1f1e 0x34e2640c78f04be 0x54443f8b2516a2 0x4d145398b0103e2)) (q (w 0x200c8ca87d51902 0x97c3d99301100e 0x421416682409903 0x330c8f84d39852e) (w 0x1c5c42791d51052 0x478c427471f8e3e 0x88c56e870f267a 0xac416b916110be))) (q (q (w 0x8541f789db0e3e 0xd1c402835d06b6 0x40fc19a87930f2a 0x2a5457887b30732) (w 0x1dfc6374f8f94e6 0x247c0498cab05aa 0x203c2a78981139a 0x1f1c3eb8a630d7e)) (q (w 0xfbc40289db0f16 0x31d438b86df22ee 0x11a4580884f0c5e 0x3e3c217847322fa) (w 0x46c08b811f13ee 0x320412f87b30226 0x2be216aca7303e2 0x160c0424c6fa31a))))) (q (q (q (q (w 0x2c0431785ab010b 0xa9c4714cab94e6 0x2c946378caa854f 0xb540a8887f1112) (w 0x20642e58a7303e2 0xb5602093410d4a 0x373c2d489231601 0x13544fb84c70e4e)) (q (w 0x29cc56e8a231fea 0x273226ad195268a 0x213a40cc6050c2e 0x45f491083992606) (w 0x1ecc089811b13ee 0x8b42638b4304be 0x7c434186d91fea 0x13542e58a7315ba))) (q (q (w 0xb543b687710f46 0x2c02116c0412682 0xe647e6842f18ea 0x1dfc51189f7168a) (w 0x2b7216ac35b066a 0x7c416a87a32672 0x1ecc8ca934514e6 0x13561ab821504be)) (q (w 0x2c02471c2eb0561 0x1ecc16a862f18de 0x429216ac1f104be 0xb543d18add0d06) (w 0x13543fc85cb14e6 0x8b41ef8357042a 0x410a116c0412682 0xb44158842303ea)))) (q (q (q (w 0x266c1cc8347210e 0x121424080b7085e 0x17c42ad8c8107be 0x19b44fb805b0226) (w 0x48440ab81510cd2 0x46549a28a7303e2 0x38ea16ac25f0f66 0x19a44ed86250c5e)) (q (w 0x17c430d87f31032 0x21497844238f66 0x1a94580884f0dbe 0x2166378a7304be) (w 0xb1c26ac6e50531 0x13523f9c25f059a 0x1fcc40282c50592 0x3f3482b83470562))) (q (q (w 0x18943178b010faa 0x16c0898423010a 0x48440ab815113ee 0xb542e58a7303e2) (w 0x21ac443893511d6 0x8b446288cd17de 0x216020934104be 0x2145678c3318f1)) (q (w 0x30cc52040858082 0x21602080851486 0x2c945a887271741 0x19b4263892f0666) (w 0x293a116c62f10ce 0x21452d82d58b96 0x365c41e9344810b 0x1f1c6828b008847)))))) (q (q (q (q (q (w 0x2abc30688031762 0x108c68e8a5a89ab 0x4d12042c041010a 0x1b948424423907e) (w 0xe448d883470a62 0x1ecc1d1845f20ba 0x489c3b547f384be 0x8b42ad8af9064e)) (q (w 0x97c2d292291602 0x1fc93149238846 0x248c20c84070416 0x2b3c12f83a31a7a) (w 0x108c89384230fe6 0x27dc08d81d90352 0x17142118acf0fe6 0x470a0d4c423155e))) (q (q (w 0x296c211c3bb107e 0x21602080850352 0x461a0d4cbeb1469 0x4bc23f9c6050c2e) (w 0x2902491c92f2026 0x8cc64a4b4397d6 0x4c2c0424b458d06 0xccc59e8ce4810b)) (q (w 0x2c64405842f0e4e 0x1ecc31792f10eee 0x273a5d8cb51164a 0x3a8a637c60d0c2a) (w 0x298a63ccfd30c82 0x3c92640c4af0956 0x32041c2917d0456 0xac2672c13b026a)))) (q (q (q (w 0x1c5463c4d1d8592 0x7e499b88411fbe 0x2240fc93309b9f 0xf8c1f988b89c77) (w 0x20bc32591f69d47 0x4322417c7d50f56 0x18f477b4f25860a 0xce41ad4f8f9a0a)) (q (w 0x404e5f589a49feb 0x1e4c7f15043810a 0x131c393842f0d8e 0x16ac2d78ba11632) (w 0x41763d98b2516a2 0x410c4de8c331375 0x1060208085134e 0x484042cb271755))) (q (q (w 0x410e2c288a49757 0x3804842d1fb1741 0x3ec439050a5a172 0xc441588e7702ce) (w 0x3dc35c4e77863a 0x3ec62b48fd28d73 0x465653985c714c9 0x39dc34191b31a29)) (q (w 0x1b8c3d382990622 0x259413082990652 0xf7c10a932d0d72 0x186c371835b06ba) (w 0x1c9c34192369cef 0x1dc43d1880d1972 0x1e9c3718e770eda 0x265c4e98bef130a))))) (q (q (q (q (w 0x234c46d8acf13de 0x3d449088fef0876 0x16c40483371f66 0x4840a881cd02a6) (w 0x16ac22590429973 0x128459290011c02 0x2c0273bc12106ee 0x27aa821c9f7105e)) (q (w 0x410c2e38ab3105e 0x20be9088fef18de 0x410e30685c72085 0x27ac3d3883d1a45) (w 0x10bc8218aaf1566 0x21fc593909b1466 0xcdc0909195105e 0x2b4c30d8f86905f))) (q (q (w 0x274c5678aa313de 0x4849088fef1ea2 0x11f48678296907b 0x43643604d2385fe) (w 0x193c2d58acb0ee2 0x20ac79b923b0c4a 0xad42424ad395a6 0x27ba7c3c3ed06ae)) (q (w 0x32e45514ad395a6 0x7b47a8930b021e 0x32e6020812102a2 0x4c2c65c882f1079) (w 0x144c390483d8082 0x89c38f89030d0e 0x1dc42c085830c5a 0x186c7a285af1006)))) (q (q (q (w 0x84c4ed8001008a 0x228c1ef83ef1612 0x450c65a8485113e 0x40e43728f871a46) (w 0x2c040f887d50f56 0x2abc1df89f7159e 0xddc25086a515e2 0x2c944408bef04e6)) (q (w 0x10bc519888711e2 0x90c84d84370862 0x3ecc417833706fa 0x48441e887f164e) (w 0x4c1a109c0412616 0x24aa113c1211f66 0x1142fe900b11fe 0x41ac336858316b2))) (q (q (w 0x18942d585af0cd2 0x2b4c0f882271e6e 0x10bc41782130f4e 0x426c1be8fb31466) (w 0x2fbc5938b251272 0x20f4440887f1112 0x4c2c09086a50fc6 0x4292109c041066e)) (q (w 0x18bc0908b2516a2 0x4c2c1098b6a844f 0x365c1dd91c28427 0x449c577471f908a) (w 0x1ae454b806916c6 0x27dc20c861b265a 0x7bc0ec89db1336 0x4840a881cd03ca)))))))) (q (q (w 0x20be38f8acf155e 0x1dc456e82911ced 0x42e42d586d9008a 0x2fbc59282271c02) (w 0x18bc417888110fe 0x9cc09086a5159e 0x426a148c71f066e 0x79421781511652)) (q (w 0x183440c8acf2476 0x1eac798931913b6 0x2abc1488b7d1602 0x1f8c109847b0846) (w 0x84e020930b0242 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979735667294212),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,702641815212294172),(13,10773132750418941878293),(15,515044718053547161499015979150),(19,8117414157133615939717),(30,4685909879624235917343),(32,76473081297118850762326036),(38,4523492377869821477881241731743884),(52,6383334645262242160775),(55,6789122479188201341063),(66,1860053170718695446),(75,547233879010451197975512285317),(76,1035950524204638342),(77,9961593115210722435078),(79,4422080338314117699579800034803847),(86,113260906021007),(87,9445881522748464226476),(109,100067639189659),(110,117661972979867),(115,130857387729111),(119,16710811672),(125,6789217066326187810969),(126,86321931657268),(134,954848893111279751),(135,1843320),(136,1144037465621446814),(138,1396149973036507155),(142,3456759802610970293228846808983953707041439748),(145,1396163716931960851),(148,8855153311844110745732),(155,968373436358566035),(161,963870386419859607),(163,1121500773102297223),(166,11474018942780788867080),(172,1035953269896061033),(189,11806335077677747380245),(192,16107872376),(212,14228553849),(216,62870636590030026458628232),(220,67405731727066671241920652),(231,10330568523584068886553),(238,711654512695975969),(264,231997675199934759797019889317968914386248728664227846),(265,5132021612429920029695860334075924),(267,93091568025196665124528169),(274,2251609936497299083896645445173292),(275,1022608598670229528097451335705),(278,4706091006520444807941596649881622),(291,2150190453584585897409895756611588),(294,89464348038143194538647559),(297,7261830578286269596025549368918039),(298,1468229558850871302),(314,8782570580117619737042018246213673),(319,7261835529744121302002566739337220),(321,257506036793998641153001570312),(323,56826302738956097294770343),(327,1153060607123431581),(339,311992928758686608703401328670),(342,633898146676441616215547707565),(344,12483674284),(350,93091568245876895357747245),(351,21103705478202829551900480125868154935),(362,16711598134),(364,9408979015306290381007),(370,703177749932507134316507275276),(374,4868293345967529398097962876371080),(397,9445872482559229943961),(400,106115355779217),(408,1080969475564830864),(409,1071984270166769830),(427,1387141674136010772),(432,1116976830227611700),(455,855785096552431766),(459,1589788262325731348),(468,833201119059836952),(484,14020088509751603462195),(485,126035017979635242799349786),(492,1153058409375260853),(493,9445881518899099820187),(501,14020088509750529450013),(512,307041168527758110209454997532),(518,139100905914525),(529,1139547610426122409),(531,1135012671898681500),(534,16711843936),(537,11806479192865621934111),(547,1720444882952609823),(553,118479379190005248588890142),(571,5152348602382944499075917903282326),(575,63475357754257671850197139),(592,1491011),(596,108311694327940),(597,109411205955716),(598,116008275722372),(599,124804368744580),(600,178125984538628),(610,1026937276964839556),(615,1648386740299874350),(618,63475829722060889339885419608284864543),(622,1035945575865442438),(623,5192923329040936136274417992335401),(625,42540468476325277691029982146253480109),(635,184724061036560),(637,77380661164111953577566384),(638,15053020595190753755202),(640,112709740839044),(642,9408668240540165546134),(643,113809252466820),(645,71335183677961894102401192),(646,120406322233476),(647,126035018222850515277332499),(648,8523251547150365327510),(654,77077913344508114605703313),(659,9445818464106941358256),(660,1153060606586691772),(662,7564052382712339865754),(664,106115355779241),(677,633902075796053850299794063534),(707,1153058409375260841),(710,9076816018191838306482),(713,5071174397523272421231499501068471),(720,66801010733996155004666020),(728,77078356160951919358443701),(733,626470506219255790949660500104),(737,141303956013180),(750,124825870961239459784966194),(751,124826092304153396034289690),(757,959367338091946117),(784,77078356138428975835414709),(788,12987079838376621506589),(789,12986944727639021322271),(793,14093884496543895789647),(796,1540281106178498585),(797,314470019275912684101796749334),(806,77078171589914098054824056),(813,1148554810352246968),(814,1031423831812808851),(817,940872213290279997007087788065),(826,13208364209366676987945),(834,15436906723),(837,881451091183166767883663024196),(844,1139527816062607517),(856,13208337187768711503919),(857,11474343244840013709350),(859,9187550532977523703905),(860,66498779238544706425299091),(861,131404995559591),(864,1148557009912176828),(866,1148550411634450625),(886,1153058409173934249),(893,210015244607582),(894,1148557008704118973),(895,77077544414117043620905126),(896,10330316306611169271816),(897,32039854985043497856811012),(901,1639370194458083372),(902,1837536825003573292),(910,633902378470275646072586412191),(912,1080994217999302828),(913,1135039063399170220),(914,1135037413527748780),(918,1648378493358686254),(919,1040432680804884615),(930,633902378470275652120437309614),(931,1144046262788145326),(932,1144045712428351662),(933,9408979020804653916343),(951,35365138975855109248172054),(954,115465402853036562720612384),(958,257522661221316976361771155481),(960,77380144848956864553394321),(1001,77380587593332631719485585),(1008,1144052860663316666),(1017,9335047913926496059420),(1033,38387232159450403762200638),(1036,9335169515514951745656),(1042,1153061708313116862),(1043,14093884498192089202719),(1050,9408965514403885097150),(1065,1751936540138848260),(1066,62870636653085369849487502),(1067,1769950938648330244),(1068,15790975927630359339028),(1069,126035128903311657187844116),(1070,1751958533056086060),(1071,1823994134176776196),(1072,1842008532686258180),(1073,7748447747163028619411),(1074,10367592619970448998420),(1075,29319919505397767626555414),(1076,72845455256526777146785932),(1077,3547445),(1078,544750442628953971534915158044),(1079,19948751844240868136501252),(1082,3318031),(1083,3350799),(1084,3481873),(1085,3547409),(1089,9224480046622218576019),(1091,3514649),(1092,3547417),(1093,3219739),(1095,3318043),(1096,2892061),(1097,3514653),(1098,3547421),(1099,1724914395572043808),(1100,2547999),(1101,3547423),(1106,252559716987521837668862312452),(1108,633901773527466709431788232791),(1109,2629929),(1110,3481897),(1111,3547433),(1112,1769972931565568044),(1113,8892402627796626940069),(1114,11806353092076256960529),(1115,14499618272979467206722),(1116,1819512527466643500),(1117,1842030525603495980),(1120,1176501089039917271056484411686916),(1121,11252991316006586122306),(1123,959367336615452819),(1124,3121461),(1127,9335174032860353331369),(1128,1265541735216627734),(1130,3137847),(1133,3547447),(1134,14794766178158820032578),(1135,19949194611137382822494212),(1137,105015844151468),(1139,981897982156013608),(1145,3547457),(1146,3252549),(1148,3252551),(1149,633901773380077451713015414940),(1152,1000352270494106844473351045152),(1153,14942340130748496445506),(1155,1026900988382969956),(1156,38386973832963681350451225),(1157,14610298737421724516418),(1158,116558031536260),(1159,981897982156210240),(1160,1134987379439861884),(1162,17614096561584327188230061121174118446),(1165,9408947493956987871391),(1167,3449175),(1169,7160265064089486414844110685610071),(1171,1143994578694602878),(1174,131951194325124),(1177,33249260523574189116170278),(1178,3514721),(1179,963850593599782998),(1182,3416421),(1183,3449189),(1184,3481957),(1186,16712016084),(1188,3449191),(1189,3481959),(1191,32947139744644019507281964),(1193,9408979020804250837151),(1194,274854729019115366590001463342),(1195,3006791),(1196,981897982156128310),(1199,1035947774888738918),(1200,5172583969358076896419974768468118),(1201,684627416702812184),(1202,1008886589873487968),(1203,6752319066331931508788),(1204,1085495068914893005),(1205,657604719426961424),(1206,38386973832971928358608918),(1208,76473745654672370307825840),(1209,126034501659974902867107860),(1213,66499000599473590939918484),(1214,126034354072493372836585513),(1224,51177428023221085793878941840464576518),(1237,11806353092076257116189),(1238,68915560935102388437680265),(1244,9408978994412616089624),(1254,1117012568181407864),(1263,54709649410832983379918876),(1266,6715326459403781218327),(1268,711649014467035166),(1277,1144031963700273247),(1278,8265145769249180598430),(1279,1148554810352263394),(1280,1026940575633997924),(1281,9076653871010986516646),(1282,9408961009155191931064),(1283,1148554810351878313),(1284,14093884498193632993367),(1285,6789163015433339715732),(1286,1148554809747972277),(1290,991299),(1291,9150409303414520447096),(1297,28412966863743516720439316),(1304,5132046386947294934277022154915976),(1305,11437373174605322534943),(1317,77380144848956864486310063),(1318,8560329705973257527462),(1328,9408979023553700946079),(1329,8560329705973257527465),(1335,11437229051169768464409),(1341,115767265224433358701256726),(1342,12986944727638752886815),(1343,1148541615004549255),(1344,633902378027517763353822347440),(1345,1153061709319733421),(1347,77380587633869427754893516),(1349,77078282130749907755303060),(1350,1062977070912282837),(1351,1040432680335081607),(1352,1031424932129874068),(1353,8449437547607555735699),(1355,1116972980930379896),(1356,8560320698775009263765),(1357,9408668240540568223894),(1358,3468379716618840866835),(1359,125358553636981),(1365,38386973832966430800666646),(1373,981902380337037398),(1381,1008926177124515936),(1388,9408965501757622247602),(1401,17613609726801645310645872814238875652),(1403,1144034165945630846),(1410,11474167580812160262173),(1411,12618036870511105556559),(1412,5132068674705623946038599567777845),(1413,828761848849604741),(1414,9076653869361651949718),(1415,6936804533563372576901),(1416,1720444885033271358),(1417,14093884498192760234015),(1418,6383316631413488566420),(1419,140200686117036),(1420,1720444882952806462),(1421,28412966809682178847457300),(1422,28412966809682178847457288),(1423,3579060201952221798408),(1424,12618009843414641926169),(1425,7121289988699581522068),(1426,3383639),(1427,3383607),(1428,2547993),(1429,18740379584583234373206036),(1430,3416445),(1431,309520072655047512638869700640),(1432,309521886338974382107604516944),(1433,309521886338974382107604516896),(1434,37783433323428041827393568),(1435,287221736446443471758726299680),(1436,6789217068525546537093),(1437,131401304367238),(1438,1071984270166614182),(1439,594282855571058041966338416809),(1440,544759509646406076895413289100),(1441,16107602041),(1442,8560329707623531487365),(1443,13023973324872827199510),(1444,12655038443398636167190),(1445,1540282755446104086),(1446,11437373172956055117855),(1447,1153061709319864540),(1448,3383679),(1449,314474553411877577907929333820),(1450,56826191963905616159858828),(1451,93091568025196665124397081),(1452,11363568183911840456729),(1453,1148557009912430812),(1454,1067452076055625780),(1455,130306355986532),(1456,833265441161150488),(1457,106115691282591),(1458,16711581748),(1459,12080578612),(1460,16711680064),(1461,12885884992),(1462,1253496),(1463,16711352344),(1464,983064),(1465,9076883578782177681577),(1466,8053850136),(1467,12080848948),(1468,1148557007965921468),(1469,1715907196182986784),(1470,1157494381789249600),(1471,77380661285711338512613440),(1472,77379369779402714337017896),(1473,287228385206301860954808418323),(1474,1148557009375428796),(1475,1148557007965921461),(1476,1589822351347335190),(1477,38387896273767753061204000),(1478,38387453493361538668937248),(1479,1253472),(1480,19647332181198187853430801),(1481,11474397260544529956884),(1482,9408668240540568117398),(1483,5172638443557316751253578446143660),(1484,12886155328),(1485,29319919527919614859722784),(1486,29319919527907518755242016),(1487,1391648023146627120),(1488,115465033918161135642271766),(1489,12987070831177568067609),(1490,1153061709319864508),(1491,12215066678),(1492,14093884496543291547703),(1493,15237555588271918473241),(1494,1396182409099534374),(1495,4686035998005518393373),(1496,1022608598670481767612419940439),(1497,8486529217774857560160),(1498,2629943),(1499,84122639171612),(1500,1112492474403037332),(1501,77380661434356519864295583),(1502,954869236693827710),(1503,77380144655277889508679840),(1504,1860020734655873062),(1505,9445872508951536042172),(1506,1153060608666992819),(1507,131951664209972),(1508,262470492037476332793191841836),(1509,9408979020804116955332),(1510,1148550412171165868),(1511,9408979020804787806397),(1512,7932928714643804070023),(1513,846777897163399315),(1514,959370087072440467),(1515,9408979020801700700329),(1516,77076068480927015890034836),(1517,5192928284427907634631152159735849),(1518,991333),(1519,9445872513898734166197),(1520,1080990362527146085),(1521,63477776521383864298703544457057632288),(1522,138553766912117),(1523,9445872513898734067869),(1524,633901772789642017670159401105),(1525,991285),(1526,105015844151461),(1527,3416373),(1528,9445872508949925167261),(1529,1108009767241474203),(1530,117658012811350),(1531,9445881522746786488477),(1532,9334881264245931221140),(1533,7010591510958125162646),(1534,140200551833772),(1535,3137857),(1536,38388006850631808615448607),(1537,287221736372624968617094840352),(1538,1139547610426048638),(1539,72846340790327503502999688),(1540,3383655),(1541,1720444883154198590),(1542,69521019982603231002017926),(1543,77380587593335931865440432),(1544,9408965508355497320607),(1545,1121499673590669445),(1546,9335178533710127866013),(1547,70126147164355531113824388),(1548,115465033918152339079282710),(1549,15237582613719651172374),(1550,13023973324874504978454),(1551,703187724824897537175839735820),(1552,7932928714643804045462),(1553,8892199939422498898056),(1554,215421214167891416914290016281),(1555,3121509),(1556,14020097521897922011165),(1557,53199193175658590463164552),(1558,10330415389651463372805),(1559,37783433390982034291671069),(1560,9298023808193998979227),(1561,1139547611097129129),(1562,9371954918370892693659),(1563,5152286701149998147341654684778638),(1564,1044961022799683748),(1565,9076816018191502762162),(1566,711652310518341665),(1567,9445881522749001547998),(1568,38387896201690914952200230),(1569,5829855722268025618455),(1570,8449437548707872874653),(1571,76171182117838041390874820),(1572,139100905971886),(1573,959382182504931349),(1574,309521886338924840862301519904),(1575,11363716799950899028004),(1576,11806208974137992675345),(1577,828762948898160788),(1578,12618144956902162448454),(1579,1139538264443338957),(1580,14228062304),(1581,38387896215219308503482400),(1582,125356406153333),(1583,74355727132377067642077332),(1584,1337586683192983560),(1585,9224480046622017282231),(1586,3514711),(1587,2810167),(1588,38387453493357689371549721),(1589,67704494910301063121977368),(1590,14020097521899197399100),(1591,139103322218524),(1592,29319919527907518889558048),(1593,106115557138606),(1594,2576153250165031468994611160285204),(1595,9445602263833815277713),(1596,5192893613643958057414705378754719),(1597,1544788004811014176),(1598,1400671166997774358),(1599,1544752266052026376),(1600,70126220757662196286144644),(1601,9445602261634255151261),(1602,140204578291884),(1603,16711860310),(1604,8117414155484147056661),(1605,28412966863738020437475350),(1606,28412966809694825110355993),(1607,2039904),(1608,1855536379099578400),(1609,17047691390),(1610,8560320698775009263749),(1611,6491004971315210977273829407555616),(1612,1585381974309830688),(1613,1787965337157812228),(1614,9445602263833815408807),(1615,633901471333153050184327233708),(1616,77077212197062438848536726),(1617,10330613552982870114321),(1618,945824577910268267328631742508),(1619,8892402627796626964589),(1620,16712073441),(1621,588064759688547585638154815193259069145110),(1622,846777897297813668),(1623,77077581330138582339649705),(1624,66497856896837421320347788),(1625,1121496924677243028),(1626,1783483730447679532),(1627,940942028867007175288410374204),(1629,103915996954781),(1630,19647258394216945212899336),(1631,11474397264393022095380),(1632,75566055071195379098968221),(1633,9408830389920510238877),(1634,2531609),(1635,1391629878721413128),(1636,89767022219441209998868516),(1637,11437373174605322436639),(1638,828761849185280148),(1639,15237582613718174720022),(1640,1121499673590669476),(1641,693316547372087957579322564630),(1642,29319845686869884097691656),(1643,1121500773102297238),(1644,76473118411300978417803400),(1645,93695551328666361425813529),(1646,864776896871931929),(1647,1720444882952634419),(1648,18740379517029239962648584),(1649,26297162157928486757777430),(1650,574474000741979680196294533256),(1651,75264709141079201391853767),(1652,77078245480485829578571935),(1653,9408947493956786569375),(1654,10330424401798990340103),(1655,3449113),(1656,2629913),(1657,9224227824150620070042),(1658,11437274089914821238809),(1659,38386973855493775927328800),(1660,9445881522749001547966),(1661,136353737015392),(1662,1148524020133961878),(1663,8560320698774472663204),(1664,2353026940507877404979661744947236),(1665,11806479192864883712025),(1666,14093884496542821785631),(1667,107598678076773038303895588),(1668,77378373745326616365760657),(1669,77379074744119415330291728),(1670,9445872477612233072813),(1671,9408771818932743168154),(1672,62870636662092569238446216),(1673,1144019871287582878),(1674,1121523316177813670),(1675,963857191877664901),(1676,66497856833787026402869393),(1677,1148557009912447198),(1678,103916332499109),(1679,13171538285660035973180),(1680,106115557081245),(1682,8412562077158187901096),(1683,616568497025452864129841119367),(1684,1144046262788087982),(1685,314470321470415540720478142508),(1686,108211478896886720403791879),(1687,8781695141208258961583),(1688,995397782700515474),(1689,9408924951217289207968),(1690,77380144655277889709932703),(1691,4990042272347147856988088550359193),(1692,586853704731351957705168593062),(1693,12987070831176427241489),(1694,9445872482560169549984),(1695,9335137974922451017888),(1696,9076843046387409543207),(1697,8523224525002509770911),(1698,1540347076876484630),(1699,8389599336),(1700,4361173682034490242070852326752391),(1701,75564874335441879278280861),(1702,9408708773487305965734),(1703,846777897163235461),(1704,66497856896837421320347796),(1705,9445872513900143747260),(1706,77380587377133459514589332),(1707,9445881518900173889726),(1708,77380661366797577248817318),(1709,1022420481855627428),(1710,1022418282630906004),(1711,9445818464106740195504),(1712,1067447680156934276),(1713,9445818439364641202336),(1714,1080989266169765993),(1715,74355727132375417770549383),(1716,8523224525002509566087),(1717,77380144655275690485457056),(1718,1080963976730959895),(1719,549700692145356836058130727057),(1720,7674638256169192398983),(1721,8449437547608159715461),(1722,9076874545743393079471),(1723,77380661434328480975610037),(1724,9076626847213997645974),(1725,76473819184913246393303190),(1726,314473646016451012195346997273),(1727,8523251547150365376687),(1728,8523251547150365401238),(1729,67102172214685994126139542),(1730,9408668240540769550486),(1731,66497856797758229383905413),(1732,38388006850641155605127193),(1733,8855301943827497287845),(1734,628947895979257966596365402260),(1735,9150233644881339097129),(1736,1148518522441425049),(1737,9408879922918536241297),(1738,9408947495607329104049),(1739,16644841592),(1740,6494006103054195196039),(1741,139101174472878),(1742,1135011022027219100),(1743,9076870068535266418886),(1744,14093884498192089227295),(1745,77380661402831873436532908),(1746,846777897163571333),(1747,77380587570812985120686244),(1748,77380661402821424854696095),(1749,125355601207437),(1750,633901773084789919550507647136),(1751,337597995446056364462690448302451536887956),(1752,4624934140076169162931527503552660),(1753,126035128867289459990429732),(1754,633901773785977887723682726069),(1755,9445881522749001416894),(1756,633901773084911518939671339176),(1757,869283249304879120),(1758,7822234725107067043972),(1759,10330320812410021150725),(1760,1116968032187777040),(1761,9408654724793481027741),(1762,869298094457921700),(1763,846844681832268996679970267158),(1764,9445872497403442348204),(1765,62871780364728738858016908),(1766,1026918033095172228),(1767,5132046386646576243005542133653661),(1768,14942159953224739758086),(1769,11437229051169969717255),(1770,19647073881740212246355976),(1771,7674638256169058181253),(1772,1148557008100139191),(1773,77077913200374231879385247),(1774,7637744768020833730696),(1775,65893984233300869403254917),(1776,9335178533710396661980),(1777,9076667383459068944534),(1778,11437553313092724842521),(1779,3137817),(1780,1711506404651393084),(1781,311992928795602618697113722910),(1782,9445602263833277620257),(1783,1711436585663029340),(1784,14020088509750529499195),(1785,614081130122138649675026276472),(1786,136353737015382),(1787,1148557009039663292),(1788,614076294861681134167680811156),(1789,70126147096801536703266948),(1790,32039854998555396720312336),(1791,4575283464424686755886),(1792,15237433991081509568534),(1793,342311506240749574),(1794,869298094457921684),(1795,9408979023553701462238),(1796,9445881522747390484639),(1797,9408924967160811806901),(1798,940931148534666665823371108384),(1799,9408924951217557463185),(1800,77077913200374231879377053),(1801,59243416400319521383055493),(1802,8121016421),(1803,886471457437845056170932953120),(1804,1139516820879220884),(1805,17047412862),(1806,178126320082948),(1807,77380661380308928101482672),(1808,107598678076773038438522948),(1809,1139516820879220900),(1810,1157525168114368566),(1811,168797668150216573936684183442075429158916),(1812,1908857),(1813,76473450466210052343849105),(1814,1540278906014343187),(1815,519972560299795235629690440237428496515116),(1816,141304359002176),(1817,141295700901952),(1818,9445881516150925017278),(1819,115465402853049207104331808),(1820,11806488233050628382752),(1821,557121078272726585324201902213),(1822,19949194611138482535448580),(1823,108312969494662),(1824,15301525545),(1825,68916630846242718391238756),(1826,9408979012556504359090),(1827,5172638446277990141194655717916862),(1828,9408965510005369061566),(1829,76170185763930494244798588),(1830,257506036793989633953746812936),(1831,1720480069539807326),(1832,9445881522748665594029),(1833,9335065917328211648672),(1834,72845418376549429549342860),(1835,954842292349575193),(1836,8154420226473410658320),(1837,77078097884006443927199901),(1838,269902968788186869195566759980),(1839,1837529677708247086),(1840,14905446628855839596585),(1841,8120999977),(1842,8892375605650314944687),(1843,1148557009375109293),(1844,77378373745326616365891759),(1845,77378373745326066475860127),(1846,16644759672),(1847,9408947493957323702462),(1848,2398355975300804935697),(1849,1589840494832894014),(1850,38387453479834795660148768),(1851,68623971400984126681762589449790734340),(1852,129660762420795607546511374),(1853,38387859308204417270284320),(1854,9408947495606255362220),(1855,959372835784401053),(1856,1860056473280430142),(1857,77380144655278989489987729),(1858,1153058409979240617),(1859,15302557817),(1860,1720506457818873950),(1861,5192923330552536312854939442921660),(1862,77380587633869978248642737),(1863,1117025213370474616),(1864,11474446839726003904543),(1865,9445872508951535780027),(1866,981897982156251301),(1867,58337607600936672474423449),(1868,77380587633869974691815598),(1869,314474553190431072933779046432),(1870,9408961006405741690977),(1871,77078356169959117942071416),(1872,1265545583842869270),(1873,14905446628856040898589),(1874,1148557009912430780),(1875,12987070831177568362525),(1876,132504104681649),(1877,29319919473846178935898120),(1878,15348127970173423058976),(1879,959366236432547868),(1880,77380144655277889709932689),(1881,4624854909797813294788254985568404),(1882,72845455265533976401526924),(1883,131956026753228),(1884,38385793119740276307787798),(1885,20771540433833348987680678671466864665),(1886,20771540433833349061490185608892751894),(1887,959376134184804486),(1888,609136625549358428175966994566),(1889,633902378359595187678180262094),(1890,9150242661430939549736),(1891,1720444885033402462),(1892,5192928282312693481398185753829521),(1893,7895918079571503816727),(1894,66498484090639526938181777),(1895,9445881522748665798861),(1896,72845455265533977341075596),(1897,77380661420849022000029855),(1898,7859141737249454276765),(1899,14429782056),(1900,28412155085398837223964697),(1901,86441664383096057816621070),(1902,13208337187768711651407),(1903,7674638256168252850309),(1904,77077913394053208803508400),(1905,11806208974138261053457),(1906,631423775762676315618001911977),(1907,9408947495606859612358),(1908,1148554809681158351),(1909,14020088513050138124341),(1910,981886983952621719),(1911,9445872513900143747292),(1912,1148550411634352305),(1913,940872213290279993158461399100),(1914,77380144830940816776732848),(1915,1540298698834763798),(1916,29319919527919614859411478),(1917,8121024565),(1918,1157564203729944616),(1919,609136019684333933426464112808),(1920,7010591510958125006983),(1921,9408979023553499766974),(1922,57430433512784046031290513),(1923,1031445275242807444),(1924,37178048044889095121666070),(1925,2535588431865492539136796390588438),(1926,69217792390001096586739844),(1927,62870636653085369849487496),(1928,990912328840544404),(1929,8892375604550803300525),(1930,76473745614136124027437110),(1931,1148554810352263352),(1932,1153058409979633848),(1933,12986944724889504325663),(1934,1085497268072390820),(1935,9445602261633114284177),(1936,9445854497302611009720),(1937,9334921801040758481065),(1938,96717644530288697423372305),(1939,1121526065091354820),(1940,52896666541324006669254792),(1941,6752265023136403062824),(1942,9187519006128649724039),(1943,9335174032860353700024),(1944,1148557007496159389),(1945,1121527164602982497),(1946,129757741392005),(1947,1148557009912316094),(1948,77380661294714143680905388),(1949,1035925232349929606),(1950,8449437547608159789189),(1951,29319919527921814218211350),(1952,4612122917624860639254),(1953,1024121),(1954,12617964804669589348377),(1955,9224480049372071608498),(1956,136905774579814),(1957,12986944727638283100185),(1958,9335092958717990576297),(1959,10330415389651731947542),(1960,10330613566177009647636),(1961,103670074941846170930438166),(1962,9335137994716412084412),(1963,9445881516150320775343),(1964,633902377990552182424838856854),(1965,7932955736241568268438),(1966,9445872508950931742893),(1967,1108018014988288207),(1968,1148545463832297679),(1969,1148545463832322255),(1970,9445881521099398504670),(1971,4462669916623847844076646281920645),(1972,9445881516150522241214),(1973,1148557009375502556),(1974,9445872506201683009693),(1975,3579082729299630088217),(1976,9445881514501254660255),(1977,9445881516149314142367),(1978,9335178530960543547549),(1979,5132021627240884795634275759423645),(1980,1148557008569901229),(1981,45943830283361617287807000),(1982,9335174032860353724600),(1983,19647332235249081641074710),(1984,115465033918169381509677135),(1985,15200409883701489688605),(1986,14093884498192558989367),(1987,96725429056282854917668884),(1988,9335137996365948010660),(1989,9408970018003512787175),(1990,1062977070778040533),(1991,115465033918148489311936534),(1992,11363757332347545362452),(1993,1007737),(1994,1031430430090764457),(1995,633898146713357608616604434592),(1996,232751467765222564116929134614),(1997,11363739317949035880468),(1998,11806488200064943775769),(1999,11806208974138932191257),(2000,77380144848956864553558185),(2001,66528238952549),(2002,77380144857966262831538351),(2003,138554573168781),(2004,1040457421158785193),(2005,9335178524913699397813),(2006,11806488200064943972400),(2007,1153061706366836926),(2008,8302016734450324963473),(2009,11437553318590417379350),(2010,62871706577752443885592712),(2011,72845344589573134576918664),(2012,9445854497302006735029),(2013,77379554490089513994674333),(2014,77379554490089513927573649),(2015,9445881516150992003248),(2016,9445872508951535820988),(2017,1860038328989663302),(2018,9335011874132817518745),(2019,1139547611097522360),(2020,13134545706772720951337),(2021,98967322140813),(2022,9408663734191356371094),(2023,96718677692073663508422681),(2024,84627611588889214233673734),(2025,119860996194508),(2026,77077913146324987896111249),(2027,99516071190662),(2028,8301958157414907936913),(2029,9372026984762164437169),(2030,1139536611954204825),(2031,633901773564598946092073427101),(2032,8892371076208741654664),(2033,8523251547150365376678),(2034,9408911461862038323398),(2035,15053034108739421585474),(2036,1031424932129742981),(2037,9408924972660920205478),(2038,981897982156111924),(2039,10330469431197724491796),(2040,596758434119240263244606505128),(2041,76473745681695617137934504),(2042,11363716799951167463444),(2043,711647912471830561),(2044,1396180210076278806),(2045,9335137998564367016093),(2046,981897982155882520),(2047,959366236768223379),(2048,15237433991081979469849),(2049,9445872513898734149806),(2050,72543888064555955904127017),(2051,6789122479188201341073),(2052,131957436235919),(2053,1468229559052197894),(2054,945889557857517472536567668758),(2055,12986944727638752878617),(2056,4686017978110256078873),(2057,98966248038424),(2058,36573585103523594035732500),(2059,309521886338924840860489351197),(2060,1540340480276619286),(2061,74657958578269128305721480),(2062,74356059178275094828277929),(2063,15637356660),(2064,1040432131384615062),(2065,70124486754712069675851909),(2066,76473118411307575621886121),(2067,5192928283520622974146660447625368),(2068,10330361346455935025169),(2069,1139543212245655728),(2070,5192923330552536308345291024965789),(2071,9335097462319832539309),(2072,106115691372716),(2073,1540295400299880470),(2074,12618144970096973111318),(2075,9150233644879728287753),(2076,1148557009375518910),(2077,9335178538108174475421),(2078,1130524467044843668),(2079,1130507972356915350),(2080,77078356160951919358492861),(2082,12839492372788973019164),(2083,106390158035981836829073433),(2084,7748752081750438496603893685411872),(2085,75564874335441879613825181),(2086,1139543210634780829),(2087,9224493560170953719986),(2088,12617996332616565071891),(2089,990909030104359060),(2090,8117526774614909689990),(2091,9408965504507206557855),(2092,14094852773211485429791),(2093,77380144799411770892746909),(2094,8377207150223629689048501349703702),(2095,1720444884026613847),(2096,3763487110841554223108),(2097,1013429776952729733),(2098,1022438075987951764),(2099,10330469432297236119560),(2100,10330568530181138620424),(2101,1585320401457225760),(2102,70124486763723117422510215),(2103,262470492037476332790507159556),(2104,8276094660117651752209828521984032),(2105,8486529194685113376822),(2106,1000352269719158943043713048608),(2107,12876304794493026664514),(2108,2515281262251981717995589676318748),(2109,77378373754336014173970577),(2110,1022632168259496368033604354070),(2111,5829855727764107403288),(2112,93091568209844249846685716),(2113,571983915231563073497886507032),(2114,63477573957288180182837350397078986774),(2115,1153060608667254963),(2116,954848886466486293),(2117,71939646596761015184359593),(2118,9076622342514455814294),(2119,846777347407683748),(2120,119687567288493311217205314),(2121,132506520756388),(2122,9408965508355497320620),(2123,8117526774614708363397),(2124,1022421581635739802),(2125,11437373172956055117849),(2126,15089828501747556081668),(2127,945862964699494161091715145790),(2128,1148550411634647206),(2129,9076653868811761819798),(2131,32040297760945562395926534),(2132,1112492474403037317),(2133,11437445230550093045801),(2134,76473745654668521815572648),(2135,609136019573626447386241253544),(2136,66527366520885),(2137,15827545123067422515222),(2138,9445881521099197178046),(2139,15237433991081509568537),(2140,103367843486942513972305945),(2141,56829324605287432133439569433671221335),(2142,9076653869361651949734),(2143,15089914069593136472110),(2144,20771337592410081520240230993746149422),(2145,119688342114800850189107244),(2146,8121016361),(2147,2040048),(2148,11806353092076257017881),(2149,1112492474403037348),(2150,21104030009139818081447655068085469228),(2152,115759333124481663594061846),(2153,38388006882169101775986713),(2154,11363649245956354228265),(2155,810742502202318997),(2157,11363757363134139375652),(2158,2150098845719447346883892655210500),(2159,9445746397716004733073),(2160,262474118076930293647676858374),(2161,14905541226988472623148),(2162,103374594995273491332653087),(2163,440756830163169145189180882972),(2164,38552277361872608387087034337868374161),(2165,9408924968811890991249),(2166,77077913403056559163367583),(2167,114852565098911131977089069),(2168,9442441713578978407244189704401019422486833476063743522523452285947363353),(2169,1648386740299874367),(2170,119687567144357779625852969),(2171,14020088509751603241019),(2172,68915892976479219582009398),(2173,57430876234641815261855886),(2174,55617340012335922936791142),(2175,11363487112520337170452),(2176,11363649248705133256724),(2177,114852565098911131977130029),(2178,7010591510957722427527),(2179,42540427844643706227215211721208397878),(2180,1139511323186667673),(2181,633902378359595188227398795423),(2182,5608377720134768689176),(2183,74357498236005667501957255),(2184,115461676867485035196833886),(2185,74356059178275094828253334),(2186,1148550411634393254),(2187,2854839792710507255308698586117073845221507102),(2188,77378373745326616365752473),(2189,1040432129908023431),(2190,1720444882952626235),(2191,1148550411634647238),(2192,9408695262138332397718),(2193,9408663734191759081622),(2194,1139543212245418148),(2195,1157564209099710584),(2196,76473007717346079250292900),(2197,8117378109642684268596),(2198,7121289988698641997972),(2199,1035923583082487951),(2200,9445872502353861918877),(2201,9445881521099398504638),(2202,9445881521098123124919),(2203,9335183037310225391812),(2204,9408979015306290380975),(2205,1085497268072390852),(2206,16643981408),(2207,98530332310453589293457414),(2208,139100301500518),(2209,14905446628856175190060),(2210,1135026966690889852),(2211,77380144830941916288123055),(2212,9408924972108949561510),(2213,72846230123373860933148820),(2214,1085493419445690537),(2215,1085493417432424617),(2216,9445881516150320652447),(2217,77078356138423477673042079),(2218,107598678076772488547999780),(2219,140200551743647),(2220,77380661434325182239285396),(2221,77077913330979720920457388),(2222,14020088505352482988085),(2223,940927521757207821935511511076),(2224,14905446628856040955950),(2225,8412539543764673265764),(2226,67103463518288104782012566),(2227,5756032705080064180249),(2228,9335137994714465509540),(2229,107598678058758090038738980),(2230,1085468676608802961),(2231,9445881514501053210783),(2232,5608458752490387791896),(2233,53199193144132843315757192),(2234,10330320810210796642311),(2235,132503634845865),(2236,626464157218668824716580651153),(2237,1031427681043259561),(2238,105015642783903),(2239,633902378359595182179548192902),(2240,5192928284428498070106432943407262),(2241,77380661380308926557716655),(2242,9408843892471847182400),(2243,981897982155915292),(2244,6678405983748827086872),(2245,77380587377136758250930350),(2246,9408979020804250853545),(2247,8264965591174996852832),(2248,132506654990502),(2249,626464157218722868461999202452),(2251,10847144917140509089798),(2252,76473450434699699634307231),(2253,1031430429688012936),(2254,55616823422433217687486599),(2255,6789226074075533926550),(2256,626455393059973521956687487112),(2257,1012738318503120918144163717124),(2258,549700692219197856098387468438),(2259,77380587593330983257538729),(2260,633891798266078374155336319000),(2261,574473094121388438019575152694),(2262,9372031488361724780718),(2263,633898145016036473604085645471),(2264,9150409306713055330424),(2266,77380661434362018496241847),(2267,76775866172376166591283348),(2268,9076667382909313130665),(2269,1121528813467394217),(2270,594283460661206683532781674650),(2271,428359293447726618612752400430),(2272,1824030971037630470),(2274,74357830281905344559308966),(2275,9150598491985956544632),(2276,9150598490336890331256),(2277,72846340749790159054110855),(2278,10330568524683647590420),(2279,9150598493085333971064),(2280,77380144848943670346776751),(2281,5192923329040641060474117315535017),(2282,9408956492908697215096),(2283,9150337241971252297848),(2284,9335137994716478873769),(2285,2576128490155799620174094575067180),(2286,9076883578781238157481),(2287,6936804533563708219540),(2288,255044968012293734397450125334),(2290,74962182511230070920511590),(2291,77078171670992086292332664),(2292,9408965512752537133215),(2293,631422266376491898638158921885),(2294,74960153085638142573183096),(2295,9335137994713458876569),(2297,11363649242107861958661),(2298,9335137995816191828137),(2300,8855198347840048930948),(2302,74959267587872811111186552),(2303,1112516666678870180),(2304,1391629878721429524),(2305,74356280539203979342659716),(2306,1035927981732978822),(2307,1396207697397170198),(2308,28317999314527931696611639795903146108757618139158),(2309,74962293160180313788874872),(2310,8523220018653901873302),(2311,9445818463007429730480),(2312,10330568530181138620436),(2313,8523413676736950698153),(2314,262474421489161483201370275844),(2315,62871780364728738858016904),(2316,9335047913926496157736),(2317,172881056005580874663032708443925809012742),(2318,314470018906806646047871598609),(2319,9445881522747994398879),(2320,596757225156310956348273844374),(2321,5192923331154859071525899773665367),(2325,1139547611433148600),(2326,1855500640340590612),(2327,9408843892471176093750),(2328,9445872513898734010525),(2329,945862059296734858826667008094),(2330,77380587498735597725876384),(2331,40878588658345834222172338505426288662),(2332,42540468506033722902982806148048453790),(2333,9445881522749001294014),(2334,10330613552982870097937),(2335,9445818463007429492881),(2336,1387212592636002324),(2337,76473819477679111768170593),(2338,4706083592785844875714312574918788),(2339,9408979020804653588671),(2340,5071174386037333283627667467509910),(2341,8892118866382264983697),(2342,1391626030229389320),(2343,5192923331761461956805541234081951),(2344,851279296895164548),(2345,9445818460808339382448),(2346,9445872513898667016349),(2347,9445881522748665946305),(2348,1044961022799421573),(2349,74357498236005667501695111),(2350,9445818463007429492847),(2351,8412724196295184293984),(2352,8523251548799699968166),(2353,70124818818631641123307656),(2354,9445818464107210014927),(2355,8412471985919958523928),(2356,5192928284428645720605370663420063),(2357,633901773232363874337260601368),(2358,5192923329041046821279297073610782),(2359,9150454360302924267574),(2360,9150296695277598482455),(2361,9335092938926110187689),(2362,1265544484197007380),(2363,77380587593330981445533873),(2364,3763500621640436334596),(2365,77380144848956866097176751),(2366,9408979020801432281245),(2367,9445872508950931800238),(2368,5192923330552536312854939442839735),(2369,1148522920018280607),(2370,72845455265533977341075592),(2371,41210530509533317509903960959219826808),(2372,9445818463007429484711),(2373,9335178530961013252270),(2374,77380144848956864553672879),(2375,9445872508950931685533),(2376,633902378470284639525328380024),(2377,633900564638779330363789836456),(2378,8264843959344669401113),(2379,71335183677961894102442152),(2380,1139540462795194525),(2381,63473212966837899587181743815665393708),(2382,1148557008301424797),(2383,626473529050466816413817823404),(2384,60147527905544420282515464),(2385,77380661434351571055337629),(2386,77380661434351570652618924),(2387,8523224525002106986646),(2388,12986944728737727643665),(2389,257511174986999933356833144849),(2390,10330361346455935041543),(2391,16711090272),(2392,77077507507122496574054502),(2393,2150158270771006118239079124811820),(2394,68009751991577410062631048),(2395,7084410015749225414812),(2396,10367493555622657843225),(2397,9408884439714383716527),(2398,631416521838774196876183052438),(2399,9445818460806728515759),(2400,8560226112736332939399),(2401,614073573708567749238702841976),(2402,633902378470253124226024464541),(2403,1139540463332327612),(2404,6937351639011331406781848649875478),(2405,1472738107891236910),(2406,77380144826425120776323206),(2407,702645111263600673),(2408,633898146418124141091108487301),(2409,8560226107788530868359),(2410,42540468493656437207782447438632296568),(2411,9408979020804251230383),(2412,5192910944804508034723052925460600),(2413,11843233081519421972505),(2414,240188780588150954005828599833),(2415,9334881263145949929620),(2416,8412471989218493407262),(2417,8486511172590022500448),(2418,8486258962214796730392),(2419,1080956277666685031),(2420,9371981909726180876393),(2421,1022421581367271574),(2422,9371981942711529709673),(2423,8486529193585601749044),(2425,76473450461726246408888477),(2426,103367253227169749989515346),(2427,8486529178192438960152),(2428,626470506182258724409126887572),(2429,65894058146376852752597022),(2430,124809201172684),(2431,1080990369707925609),(2432,1153060608063275196),(2434,77077581330115492394139817),(2435,17046683768),(2436,16711942240),(2437,139103724535929),(2438,9150566962390518767736),(2439,15033368672),(2440,96717939678192776861974537),(2441,626470506182461410585037144232),(2442,77380661434359818600587447),(2443,29319661219429147404869652),(2444,1148557008704340161),(2445,9445818464106941120657),(2448,344407298587490712921875069428003861930134),(2449,7748752081750438496607742378762272),(2450,105565196853312),(2452,9482770504547611353280),(2453,626467482318183186744703443101),(2454,66498779238544706290983045),(2455,3763563672035219521540),(2457,67103020796430335752716433),(2458,68009715161141307633746065),(2459,1139534415615656142),(2460,127008962683044),(2461,512564606734553706001419346056),(2463,10201333784),(2466,1153058409308151977)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2728372,get4 s2728372 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2728372 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa4621c81d71849 0x84e985821316cd 0x2be2306c7a32101 0x3ecc2178b012072) (w 0x3d4443f8b272136 0x4845398d97159e 0x1c7e7e38ca88db3 0x21fc5938fb31809)) (q (w 0x1c7c09093091ea2 0x1041bb83bd0db2 0x3f1c538930b0426 0x1041bb83bd0db2) (w 0x84236cc2132616 0x11142d587710b0a 0x9241bb84a10c5e 0x2062108c33706fa))) (q (q (w 0x2c043d593192476 0x426c217821116fa 0x21fc5f78b27164a 0x11ec09087e31102) (w 0x3c7a38fcaaf15e2 0x266c4ed89f7224e 0x54465181e503b2 0xf046cb8acf0e3e)) (q (w 0x4c2c0908377144e 0x1c7e36c80410426 0x84631786fb0421 0x3452417c5cb1431) (w 0x10bc121849b1fb6 0xcdc090909b06fa 0x31944c28ba0907b 0x1c9c41e88d911b6)))) (q (q (q (w 0x23143068aa51e66 0x1b8420c82271c56 0x172c4f58993139e 0x1940e681e503b2) (w 0xcdc090815302a2 0x20f63178809107e 0x2c945a882112001 0x220443f8bef164e)) (q (w 0x846090862f107a 0x1874304923b1fa5 0x27ac4e7931908ce 0x7940ec85cb1566) (w 0x20f641f87a702a2 0x1a0c62b85e11fa5 0x1b8498c923b1e6e 0x10bc2e58ab3154a))) (q (q (w 0x2fbc593860d2136 0x84441e888110fe 0x4c2c090882f255e 0x1e9c02083370426) (w 0x2d9c36c871f107e 0x144c5e44041a616 0x26945f589bc8423 0x485a36cc0410427)) (q (w 0x1142d7471f80fe 0x20fe093837d107b 0x1060208b6f0db1 0x272236cc61b2461) (w 0x227e12f825b251e 0x1e2c3c6905314c5 0x138483246e58dca 0x40b49478e651147))))) (q (q (q (q (w 0x23fe30d87b30dbe 0x42ea495cbeb159d 0x1e2c3c787c71d12 0x1f1c5928b511c9e) (w 0x3400784a894c7 0x4a3a25fc4c3097e 0x450456744c384ca 0x373a569c6a50b8a)) (q (w 0x27ac0fc8aad2332 0x4caa577caaf2022 0x31e438a8bf1210e 0x2bbc1e28aad2332) (w 0x31bc80889eb03f2 0x2abc5518a65139e 0x1040758ad3149e 0x2bbe5f58af895a7))) (q (q (w 0x34e25b3c25f1761 0x227c3878b7d8626 0xefc30d8fdf251e 0x276a44fc6df1392) (w 0x2bbc44f8beb11fe 0x227e02080eb01c2 0x200c0898421254d 0x41749388a6320ba)) (q (w 0x298e36e8b3c91ff 0x3f8c17586dd0ed1 0x24bc336855b14c6 0x130c947873511fe) (w 0x276c539861b03e2 0xf145778beb14b6 0x18bc02080eb113e 0x2fac55744c395a6)))) (q (q (q (w 0x3202261c4c3113f 0x1541c748ff826a 0x2b4e80889f494c7 0x2ab426188092651) (w 0x3014420892a980b 0x1d34402492b8986 0x471435f8c05881a 0xcca63cc78d0f22)) (q (w 0x1b942708b73180a 0x276c30d8c790b46 0x1b7c3d9825f17d6 0x2dce5f58a5a8dcb) (w 0x213c07580e10dca 0x1b9644f88090cbe 0x150c0aa805f20c1 0x32ac2d78ba11112))) (q (q (w 0x18bc4048b2516a2 0x4112602ca7303e2 0x214c489892909ee 0x328c334866d00be) (w 0x301443f892f02aa 0x7c454a862f0fc6 0x4c342d144f794e6 0x4a643c5878d1ebe)) (q (w 0xaa438b84212642 0x49c430d87b3254e 0x276c51384f70226 0x3ac07086a517d6) (w 0x197c42780e501da 0x227c3728b731012 0x130c49586e5078a 0x3d7c57c44c38082)))))) (q (q (q (q (q (w 0x1f5c2d18529139a 0x186c98088030f1a 0x2abc4ed87b30832 0x3ac0708beb14b6) (w 0x2bba27bc4c30082 0x130e26184f71086 0x130e261930b1485 0x37f227bc11f2559)) (q (w 0x16ac5d085430b06 0x14a631785af1946 0x186c3eb85891981 0x3f7c12d8b7c8dcb) (w 0x1b7c42092f3251e 0x24a6090900c9227 0x27dc3eb920b25b1 0xf7c26a880317e2))) (q (q (w 0x2b743d1821d06b2 0x21044898a272626 0x31944c28929159e 0x234c46c88db17de) (w 0x276c539861b1f66 0x3ac5778beb155e 0x290a26ac121066e 0xefc26a8913a282)) (q (w 0x130c1bb80410d4a 0x1f5c7af89cc877f 0x413498088030f06 0x2abc4ed84190c36) (w 0x3ac577884317d6 0x39da1dfc3bf0082 0x2c940908e01107a 0x1a941df89128987)))) (q (q (q (w 0x324226ac5cb077f 0x170c2c3483d8c5e 0x1b8c3f184d5149e 0x1b8478a4587877e) (w 0x445c2208b189227 0xe041c3840d21e2 0x2d445d8923304ca 0x3f1c23d87b7164a)) (q (w 0x18bc1df86db1076 0x1cd41ef8c969257 0x156c2f8928f2502 0x23a4497866d0cd2) (w 0x316431781f11256 0x244c556883b0db6 0x1edc26a8a4f139e 0x10407583bf0f4e))) (q (q (w 0x235460c45878b0e 0x18bc21d8fb31ea6 0x24ae26a8aac9227 0x490c5b9d2551fa5) (w 0x264c195923f24a6 0x413420c882f1946 0x89c532887f0846 0x20ec36d8c591226)) (q (w 0x1edc26a89cf1256 0x48402080eb077e 0x118c5f444d58b0e 0x244e43f81548b0f) (w 0x121424084351cc1 0x13545b283be9257 0x1f5490f86d8877f 0x2a0c95286d889ab))))) (q (q (q (q (w 0x351236cc7d50c36 0x12cc2d14b7d898e 0x279609089e497d3 0x3e7a602c5f1201d) (w 0x27dc80083df11d2 0x18944018a7314b6 0x3cc436c84d5085e 0x20b481c8f650c36)) (q (w 0x2fac58089db0faa 0x2bbc02080eb077e 0x1b662e584d5913e 0x1cf444fc6551a35) (w 0x13fc281865895df 0x10343608b7298b3 0x20ac3ea921f15de 0x2ff438b8aac95df))) (q (q (w 0x3a9440186092302 0x1694216865f2546 0x2bbc41587d50f4e 0x2acc02080eb139e) (w 0x10b636c84d5077e 0x40ec1ef829114c9 0x4c625b9c7d5253a 0x10bc53291810c12)) (q (w 0x27ac2d2909b1466 0xec93c4c79866e 0x24d40aa8b210cda 0x31e446c888718ca) (w 0x2dcc55181d90c62 0x27ac08d842d149e 0x2acc4e7882b15de 0x3ac1df86a50db2)))) (q (q (q (w 0x1e9c02080e501da 0x185c7f6442d89aa 0x3b4c801864f0caa 0x1f5441690391eca) (w 0x291c51a8a410f56 0x28d226ac42d077e 0x290236cc42d0b8a 0x4b6c2404aef885a)) (q (w 0x28bc05783df145a 0x1f5498c8a831006 0x1b6451c863103b2 0x1cc441684d513c6) (w 0x291c5779039085e 0x41825b9c3bf085a 0x2c940d58b21007e 0x161407485371136))) (q (q (w 0x271c32c8939125e 0x186c302900f1ede 0x3d942178b730be2 0x18c4577882d2072) (w 0x46c36c8a3903b2 0x1a942d284d513c6 0x291c3ea8a350082 0x312020c3bf085a)) (q (w 0x16aa015c02b004a 0x135631b83bf8b06 0x84a36cc1f522f1 0x1edc5b842138082) (w 0x84e020821315df 0x374a5b9c09d0189 0xee48ce4c79824e 0x325e45d8e5e9923))))))) (q (q (q (q (q (q (w 0x201c3ec8717235d 0x2e7c86a4ca99006 0x32ae19b90d4973f 0xdca65cc7af2629) (w 0x18145434cc1847e 0x37642308c592302 0x380a543c7d50f5e 0x1efa62cc3570676)) (q (w 0x348e3ce8d1b8d9e 0xe8c3a281b317f5 0x119c3d78d3d1bb2 0x34f61258e008e8b) (w 0xcdc12588d102a1 0xf7c8834d458242 0x2d2c355835b14de 0x2fbc5938b251642))) (q (q (w 0x220443f92e717c2 0x46c31881cf0f7e 0x26ec075879d0b4a 0xfe46f54a6f95ca) (w 0x2c9c7cd909b06fa 0x544440887f17de 0x2f860758121066e 0x29643a292e71df5)) (q (w 0x2b9453789f517c2 0x27640f28aed1012 0x1d164dd8a711e62 0x288c4408bef16b1) (w 0x49b2511c0eb039e 0xdf41ef86ab1642 0x2fbc5938b251f36 0x220443f86c90d96)))) (q (q (q (w 0x3ac0f281510f7e 0xddc4f283370f3a 0x5446628f9a94df 0x1fcc39b876295db) (w 0x373e7b5870f0dd6 0x29bc6e790b113a9 0x43826e7c3271e62 0xfe41f3883f0892)) (q (w 0x2c9c59290011c02 0x73c075887f15da 0x27cc4eb863103a6 0xddc4f2833715c6) (w 0x29bc6e789c4907f 0x1efa41fcf31107e 0x1e7441f8d2317b6 0x16bc3558efa907f))) (q (q (w 0x2f6e4628b251c02 0x2b8c6a986cb15ad 0x1efc5768be107be 0x4843ce80eb03ca) (w 0x37dc923849695db 0x2de45e7882497c3 0x3b3c47392190c9e 0x28025e7c4671ee6)) (q (w 0x1f545bc8d530c0a 0x303c8d54dcf9d9e 0x1b2c8838d9b0e72 0x3bec19388090d92) (w 0x4862607c34f0b4a 0x28445c087af262a 0x303c77d86cf0d96 0x19625c0c8090fc6))))) (q (q (q (q (w 0x209430287fd1502 0x45443d7922e8ffb 0x2a062338d9b2082 0x2fbc592903306b5) (w 0x3ac0a8888110fe 0x303e19b812103ca 0x16ac5a5877106b5 0x220443f8bef164a)) (q (w 0x1b4c7f84dd382a2 0x374a6f5c70f1bb3 0x397e08d8e4f81d6 0x1e563c387950721) (w 0x236269ec1251a79 0x39de092909b2166 0x351607581e51a89 0x26dc4d0812517b5))) (q (q (w 0x295a5edc83f1f36 0x168c0708bdb1702 0x1da43c3862509d2 0x410441287fd015e) (w 0x16946cd8b170e72 0x2f6e20b83df0cbe 0x11ec3a283270dea 0x29bc5c04e898b9a)) (q (w 0x1bd47df895f1ffa 0x181423d8745064e 0x17347448b790c2e 0x267c41f8b8094df) (w 0x27642e68f3113ae 0x2f6a41fcf3114de 0x1e742038ea9203e 0x1264195820a94df)))) (q (q (q (w 0x46043d783c117c2 0x37dc3028717162e 0x3cc41a78a6f16f2 0x11ec3a2865f0b4a) (w 0x26ea3a2c5cd107e 0x296473b883f8b9a 0x48e48c08a87085e 0x27d498c86fd0c0a)) (q (w 0x1d143d5925713b2 0x1bf6798865f0b4a 0x257c8c38d451ff9 0x366c54091510c9e) (w 0x257a3a2c4671ee6 0x1d145bc86051a46 0x3b3c7988bcf0b9a 0x3ff23a2c4671ee6))) (q (q (w 0x193c8c3895f95da 0x11ec6cd8a8122a2 0x3dcc0d087d51012 0x257c4ac4a6f88ce) (w 0x2de481386050fe6 0x11ec2d2831b14de 0x68479887d51012 0x1d142338f731d9e)) (q (w 0x70461a81c88e8b 0x28ca4acc0a12676 0x257e19b812518fa 0x3dac62e92ef0f7d) (w 0x3aa415887390ffa 0x104c20b8407162e 0x1ff62d292570cbe 0x28ce5bb83b11771)))))) (q (q (q (q (q (w 0x13c417e809f04dd 0x15f495f85550dea 0x126c412820b0cb2 0x330204fc3170e72) (w 0x13c66fb871717ae 0x1c2788e1516b9 0x27c15883dd02e2 0x2c5c8c087891466)) (q (w 0x354c2d292570fc6 0xddc6fb87170faa 0x5c41ee46598cbe 0x13c404f80070562) (w 0x495c32c8a33147a 0x2c5c8c087af0f12 0x37dc38b87d51aa6 0x295204fc5a50cbe))) (q (q (w 0x1ebc04f8a571c2a 0x167438b8b172302 0x2de46fb8d530c0a 0x3cc43ea865f0ffa) (w 0x27e2d292571d9e 0x1dcc0b8c7711915 0x4b9c12587bf09e3 0xc9c1d784968cb3)) (q (w 0x3ebc37487608ffb 0x1814487870f0e72 0x1ba43b14a339d9e 0x2dfc3878a3305d6) (w 0x1ce43f18e1514d2 0x28ce5388a2f1892 0x5e40a88b992219 0x226c49781a70cce)))) (q (q (q (w 0x16bc4928b251112 0x422c3b484c70ab6 0x29a47318a130dbe 0x40e496b842f05d6) (w 0x312439c8a3314d6 0x29c473387e30816 0xa3c4e581d30c62 0x5e64f38125145e)) (q (w 0x1f546a98e1514d1 0x1e4c1468286834f 0x1b7c7f283330ed2 0x15342a48e631426) (w 0x1cdc0d38a6b1eca 0x354c3028a69121e 0x3b3c3ea8179170a 0x45420bcca2f14e2))) (q (q (w 0x101c7f682b10c9e 0x119c7b98413082e 0x2f5c7318bce834f 0x2de46e786051fda) (w 0x119c7678f73034e 0xebc7318a24834f 0xa1e20986871b6a 0x4847ac81fb1371)) (q (w 0x1dbc3df428d8226 0x4b9c125828d0edf 0x3de41588f95144a 0x1d0c572828715b6) (w 0x296441287ab0e4e 0x3adc5dd86552476 0x29045c386050c2e 0x328a0d3c467034e))))) (q (q (q (q (w 0x8a41b642878242 0x1684350428d875e 0x2d8c3c7828c8b43 0xc9c1d787fd249e) (w 0xec46d6428d8826 0x49dc11f49b983f6 0x11b47b94a2f9a1a 0x4392487ce99121e)) (q (w 0x11e2519cb27164a 0x355223cc2a90556 0x29be0fd83b10202 0xd047358da5145d) (w 0x104c146839b1c46 0x105c58b9040945f 0x2a1e2c487969503 0x2a0458b87171d49))) (q (q (w 0xb143b34aed8f4a 0x3b625bbc5490e2e 0x227a5bfc33f01a2 0x1dfc62a489f8e6e) (w 0x21fc5928b4a9703 0x794900860c97b7 0x10646544be181d6 0x55a61ac61b03ee)) (q (w 0x38049164c7da4ea 0x3ac4328f509953 0x12fa660c33707de 0x351677791a70fae) (w 0x338c1be877b0d65 0x338e3028ffc8d67 0x1ace3be877f0d65 0x1a8635090d70b45)))) (q (q (q (w 0x101c6cd8ea923a1 0x2bc5bb8c3e8efb 0x3d925bbc7370f5e 0x398c50e4d558c7e) (w 0x4045914a1d958a 0x36d632a91509647 0x3dca6e7cd9b24fd 0x185c5654df788ce)) (q (w 0x292c6cd4e6b8c0a 0x4843594a4b864e 0x1b1a744c24b0d67 0x99e3a0826709b6) (w 0x426a26dc0d30215 0x95c6cd4cbf997e 0x3b663a487669d33 0x3bee21c92b92421))) (q (q (w 0xb6227dc3a309f5 0x131c6e342d98c8e 0x21fc1998b27164a 0x48467081550486) (w 0x3c567ae8dc89b8f 0x3c7e3998735266e 0x48aa3bec5670ef9 0x3f4a7acc7a9074e)) (q (w 0x69c04f4f5d8e2a 0x3dcc6da92829ef3 0x3e7e3278a009f37 0x454a7e3c6552561) (w 0x240c7304fdb8c9e 0x403c0e9899e9fbf 0x7944e44fe58cd2 0x409e7519074a03f)))))))) (q (q (q (q (q (q (q (w 0x120a816c5f90cdd 0x409c21b90338602 0x40ee074909ca04f 0x28ac5e786fd013d) (w 0x1bf204fca130f6e 0x46148a947458e8a 0x3b3c1a78b8702f2 0x46148a8890e979f)) (q (w 0x1f545e781790c0a 0x5e61a78f791d9e 0x1d12487d03b2479 0x1edc5708f7924ae) (w 0x17344da4bcf94d2 0x2d2453d8c18a077 0x244a53dc44d024a 0x244e645822704f2))) (q (q (w 0x1dcc3b886c902b2 0x26d409087bd0f82 0x287c53d89f11372 0x40544da49b98c5e) (w 0x28bc7e280e113e2 0x1f8c4dc8a5521f2 0x36b41d889b49373 0x27544dc81cd03ca)) (q (w 0x2f3c5f58a3b051e 0x26e650e8bdd14d2 0x1f547b98db524d1 0x239c90c8fda943b) (w 0x283c4f08ecf143a 0x2a1c8c048e79456 0x28be3ea87af0682 0x95253ec1df14f9)))) (q (q (q (w 0x1ab417185432596 0x204466f837918aa 0x403421d81271632 0xfcc77141278c5e) (w 0x40ea171cdfd1792 0x3e7c8a9437983e2 0x28cc7c14a87943a 0x2bc52a8a8713e2)) (q (w 0x2e1478a83df0e72 0x24bc53e4a879cce 0x27c452a8b199466 0x280439b8a1d015e) (w 0x275454385f10c0a 0x2fac51d828f1cce 0x2f3e4dc8bdd1d9e 0x2c9c5928b51024d))) (q (q (w 0x1db413b8c40824f 0x39ec3de87c10ee6 0xcca60cc62f0876 0x9943c8813b20aa) (w 0x564732920d0e6a 0x40444f887c10d92 0xd0478a85cd136a 0x287c1bc8c1914aa)) (q (w 0x95266fcbeb1476 0xb9c396804312ae 0x2e2c4078cf71df2 0x1f043b687710d9e) (w 0x24bc29b8b510f7a 0x181430b86691402 0x2b843178cdf0be2 0x2f7450f8379179e))))) (q (q (q (q (w 0x12ec84b42559372 0x26e621f903292af 0x954562cbdd1589 0x104c25c86a084ab) (w 0x2f0c3c5878d082e 0x4972350c70f1dde 0x1b242098b8b24ee 0x1ef43e08a0f0eda)) (q (w 0x32a5e7c70f17d6 0xcac051856b00fa 0x74c4d1898d13c2 0x2f3c0e681e503d2) (w 0x18bc35085f12432 0x284c7b689c5013e 0x1d1204fc2550e1e 0xb3c00f41d38f6e))) (q (q (w 0x104c285401f8192 0x3bbc5e1878b082e 0x3fc451e42cf8e1e 0x2fac7e0870f0826) (w 0x1f0436486cf09be 0x168a04fc255013e 0x137e25c8da706d6 0x3bbc3c6870f141e)) (q (w 0x28f2350cbeb1786 0x2f0c3a2cdeb218a 0x1e3426f86a117d6 0x1a863878eef1786) (w 0x29f45088a33125d 0x28ac473921916ee 0x38a434d48e78be2 0x34004800f095e)))) (q (q (q (w 0x31224c6c70f097e 0xccc97449c58e76 0xbac17485471f5e 0x1b243b187611892) (w 0x1d144c689c50f82 0x239c30b86050e1e 0x4ba22a3c6a117d6 0xac43e086c924f6)) (q (w 0x2bdc52385a1046e 0x3a4c5d2878b0f1e 0x181438785471aa6 0x151e5f586a10c2e) (w 0x1db4364925d1015 0xbfc5a887bd0f82 0x18bc3348b9d125e 0x15ac18c801e8b43))) (q (q (w 0x270c72c8c490152 0x7ac0f989c70fe6 0xf7c2d081cd03be 0x185c30d85f10fc6) (w 0x1f043648f8c803f 0x151c00f8d530f16 0x1c3c04f86a117d6 0x4b8c3dd401f84aa)) (q (w 0x28e404fcdeb0f3a 0x15ae18c82b08a8f 0x95400f834f013d 0x27c26f8a38813f) (w 0x9543878eef0f1a 0x1b24932409f803e 0x312439d87c109bf 0x1c3c04f8e6b0a8e)))))) (q (q (q (q (q (w 0x137a04fc01f04aa 0x39ac3e092e30e66 0x1c3c00f809f1786 0x35943e0401f84aa) (w 0x473212ac01f013f 0x7a44c344df83ca 0x104c5a141e9933e 0x16a22a3c01f14e2)) (q (w 0x44a2253c4a5094e 0x2425f800f095e 0x168630b8605001a 0xcba350c0a3038d) (w 0x19645724745858a 0x35b491c8a590c62 0x3adc0d38cb913ea 0x7c51285a514e2))) (q (q (w 0x181412a8ba50e36 0x2fac2a387d51006 0x244a0d3c01f15fa 0x1966364862f0242) (w 0xe443f9c2691259 0x239e3d9903101f2 0x29641cd8e190682 0x1a0c81792590cb2)) (q (w 0x4b9c3b9877115ca 0x29043e087bd0d92 0x28942e689bb17d6 0x196600f8255034e) (w 0x772489c7050d35 0x48d468491190c36 0x29021d2c1cd074a 0x29ec5f589f514de)))) (q (q (q (w 0xe9631783a514b2 0x266430d85872261 0x7940f789f513b2 0x7341d289bb03b2) (w 0x99e133800c874b 0x69c12a801f0749 0x7c53886590a8e 0xe963a1916e834f)) (q (w 0x7ac4ec8bf71685 0x1eac39f92368a8f 0x1dcc3b88ae50d06 0x1f043de86c925ce) (w 0x1a4c2d145878242 0x46041b38a2f0b12 0x1ebc5fe8d771776 0x2d0c624858714b2))) (q (q (w 0x16945418b4f0e36 0x95457e85cd1376 0x161c52c4367803e 0x10bc91d8c490f5e) (w 0x185c6388eb71686 0x26ec1b385f10c0a 0xf7c57e85470b9a 0xd9e00f8255034e)) (q (w 0x29041098d2315c9 0x4b9c125876e8a8f 0x487c4128ae50e4e 0x4842a38c4908ea) (w 0x18c445489f514b2 0x17344dd83670c4a 0xd9e00f8a2515fa 0x34bc80283651ae9))))) (q (q (q (q (w 0x4b9c57286830f66 0x31241a087c10d92 0x306452c8beb1482 0xa3c5a14547944a) (w 0xd9c2a381eb13b2 0xd9e0d38255003e 0x1b249738f6315c9 0x1c6c3028eb70f82)) (q (w 0x2bf43ea8ba51006 0x34bc3a08eb68a8f 0x161e4018dc90fae 0x411c44187f31245) (w 0x49642c385f10fea 0x1ecc2e689bb0426 0xb3462b8c1914b2 0x12e4341869b2672))) (q (q (w 0x27641478f768b0f 0x2b942c381cd03d6 0x151c3e086c925ce 0x69c12a801f144a) (w 0x7e00f8acd06ce 0x287a0d3c65f1dfa 0x41dc2fe425597ba 0x14a44878dfc86cf)) (q (w 0x41ac336904909fa 0x14a631781e50c52 0x7c4218bdd14d1 0x31644be45478cbe) (w 0x42722c3c21d21aa 0x18c6df45fd80c6 0x1a4e0318c2c8cb3 0x1c6e5a88b252645)))) (q (q (q (w 0x183204fc547013d 0x107c6d745479c06 0x14a23a0c61b020e 0x23b45928b5119de) (w 0x10d421f82e311d2 0x19b46fe830b1cf6 0xb8e0f8862f0c52 0x16ac396909d12b9)) (q (w 0x1ef43b687711016 0x2c945a889b90cb2 0x24e449788f31112 0x1b3c0f8862f05c6) (w 0x247c62a42e38f82 0x19b471b85391302 0x150c40545298c5e 0x24bc5928b510b52))) (q (q (w 0x1ef43b687710a52 0x7c4171c2e30c5e 0x9a411a89068e5b 0x5941cc920d0562) (w 0x6740d781ad02ce 0x37e43d983411b56 0x41c20f874114aa 0x1f040ac82131832)) (q (w 0x27c439689d50c36 0x17344da81f12022 0x27c23d82550f6e 0x20b45708a8515ae) (w 0x1cb65ee865f003e 0x1d061f983070909 0x1ef4367876d194a 0x24bc4798b510f82))))))) (q (q (q (q (q (q (w 0x18bc0f5906b1272 0x4a7c924476f89ea 0xacc08987b30682 0x32942d58a5513e2) (w 0x1dc420f8c191a0a 0x1b240ac86cf0eda 0x2fac3e087bd1476 0x41ac4978b2516a2)) (q (w 0x13d43b789d506f2 0x20b4570862f0e5a 0x27c12a865f003e 0x27e5ee8adb17ba) (w 0x16a42d58043214d 0x1c3c5468a6a8087 0xe6c47342559086 0x13c21bcce050682))) (q (q (w 0x21fc0aa87bd04f2 0xde452c8121044e 0x26ec2099259205e 0x2b942e686830426) (w 0x38cc317825514e2 0x69c3e086c90d9e 0x27c32f801f0fc6 0x162413384ac834f)) (q (w 0x41c2d191930f0e 0x27644fa87f70d72 0x315c209902f24b2 0x84c0f281d90d36) (w 0x2b9425c89bb0d06 0x7c42192e70b9a 0x99e36481cd0cbe 0x284c367825514e1)))) (q (q (q (w 0x69c3e086c904ce 0x69e04f865f003e 0x95626385a719a5 0x17c45c586a71735) (w 0x45f497583691e0e 0x28846be8a111e56 0x8ec11b87910d06 0x1dc425c91250d36)) (q (w 0x1ef44f08a0f0eda 0x28ac0f8901117d6 0x1f0436481a71346 0x197c00f882d0b9a) (w 0xb8a133c09f0e1e 0x26dc4eb8ae30ede 0x1a6c34192e91512 0x4b3c36786c90972))) (q (q (w 0x17343e081a704ce 0x1c3c32f801f105a 0x108411e4267813e 0x41947ba8105020e) (w 0x12e4892869b0f16 0x27c38782670c36 0x3c1a133c7c10d92 0x12b2171c79706c6)) (q (w 0x162c1b1c589001a 0x3d8492c87f705c6 0x4ce41098c570d36 0x12e43ea86830f56) (w 0x99c973884f15ca 0x197c00f87b70b9a 0x1b240d3847b013e 0x2a3497442678f82))))) (q (q (q (q (w 0xde6364882d0e1e 0xd0c1ee816d06c5 0x1fdc15882e308da 0x1a6c7b0823b046e) (w 0x1eac1098c4918ae 0x4ce43ea90570d06 0x17344fa8ae50972 0x18c41bc92e7109e)) (q (w 0x1b2413386250c5e 0x27c0d3847b0f82 0x7e32f801f0f6e 0x17c43b487351b9d) (w 0x210c33686690ab6 0x5b642181d2813f 0x3e820d3c44f1021 0xe464d41d39086))) (q (q (w 0x1f8c719831a84cf 0x4847a742e394e2 0x3b4072886086c7 0x14e42fa8e2686f3) (w 0x19b4334906b0b5e 0x42442af902c8843 0x215c43880670842 0x19e00a80e31936)) (q (w 0xa32210c82d2589 0x366c715444f9086 0x1bd461a81e92496 0x13ca236c1cd1086) (w 0x3122278c6ef0972 0xd041ce841d1dca 0x12e48b444f58f5e 0xe7434c45a78462)))) (q (q (q (w 0x19c2c288de8e5b 0x16ac2d780150076 0x19e253815502a2 0x129e5248bd714b1) (w 0x104c79188430ff9 0x1fce3778c388edf 0x1bf20b6c16d1ef1 0x5b44dd8a4105c6)) (q (w 0x1a943db88091c62 0x17344e0416d803e 0x1bf69448c2285c7 0x49b43878d9b0102) (w 0xc6c5d38a7b13e2 0x1b2c364801f0772 0x338a18dc8430f82 0x74c52591a90ade))) (q (q (w 0x4bdc935870f0972 0x1a943f188430636 0x7c3e086c90d96 0x26a218dc16d05c6) (w 0xc6e41f831b1732 0x26a20b6c16d05c5 0xc6c317816d0b9a 0xb8e10989b682db)) (q (w 0xb8a18dcbeb148d 0x3fb20b6c16d0b9a 0x292c2b78d450c0a 0x4bbc5ae8fc103a6) (w 0x210c36586c90fc6 0x524020801f17d6 0xb8e0b68b430f82 0xb8c3facbeb1479)))))) (q (q (q (q (q (w 0x4c940b681490082 0xb8e2e6901282db 0x41ca3fbcc5d0f79 0x49e35292ed024e) (w 0x3fb495b87852475 0x186c302914f0d36 0x2d748958d530972 0x20b47678beb25de)) (q (w 0x7c3f188090faa 0x1040b6847b0d92 0x1f0436582e30292 0x291c7c98d7c9017) (w 0x5b44058beb145a 0x1043fa8b4305c6 0x5e20b6c2e30292 0x7c40484a7105a))) (q (q (w 0x7c2d3903a82f3 0x49b2253c7c10d96 0x113c421862f14f6 0x169c5348ae10826) (w 0x1fd63e086c9003e 0x41cc71284131f81 0x1f8c0bc87f51492 0x202e3e086cb0d4a)) (q (w 0xbfc318843925b9 0x280450e8fbf13e2 0x1b244ea8a870c0a 0x20b4767828f0f82) (w 0x1cdc2a48c3e9023 0x354c2d0878523a6 0x1f5411891d91ed6 0x204452a4549905a)))) (q (q (q (w 0x1f04365801f0a92 0x19a2d0c80b094e 0x21fc497862f1ea6 0x1b2c56b812715c2) (w 0x9cc3f185a70242 0x202c3e0834f003e 0x49e0b685a1094e 0x1a9409385a720e5)) (q (w 0x49e0b687c1003e 0x4be22d0c5cd136d 0x41644d345a78202 0x27c4978b2516a2) (w 0x113c193862f1342 0x16842d389a9221a 0x7c13987e316c2 0x5b41a787c10d92))) (q (q (w 0x29ec4f945a1824e 0x29ac575844f0c5e 0x1fd65ee87f49023 0x279404f842f1839) (w 0x113c19387fd0c5e 0x389452f8a570826 0x5e42d087f51492 0x1f04364801f0fc6)) (q (w 0x2b5204fc12702da 0x17c440145a197ba 0x24bc240866907be 0xed42d347f591d2) (w 0x26dc8f785a08b4f 0x169c5ee89b48ffb 0x1ff48fa801f10e3 0x1ff6093816d003e))))) (q (q (q (q (w 0x152600f85490b41 0x2d1c5a4887f00cd 0x2bac317843b199e 0x9cc3f18ae30a92) (w 0x1526090834f003e 0x10bc31290010fe9 0x1f5441690391eca 0x21fc37c80668b43)) (q (w 0x89c6348b471692 0x19e090862f0876 0x19c5ee91f515c1 0x9cc3f185490b42) (w 0xd3c3e086c9003e 0x2f748fa8a548a93 0x27c3fe854914ae 0x27e0b6801f024e))) (q (q (w 0x104c1d78d5b0fe5 0x49e97f8a710462 0x29c22a4cbdd15b5 0x7c2a481271e9a) (w 0x27c093c16d0f82 0x380435585ae8b43 0x312c33446ab964a 0x1aac43f892f1ea2)) (q (w 0x1dc496447f58242 0x2c9c59287bd0ee6 0x1fe41b947fd90fe 0x3d4457e80e10e3a) (w 0x18c44fa87fd0c5e 0x47fc35187f50c4a 0x1e443c986c90972 0x1fcc7ee89bb0242)))) (q (q (q (w 0x2b943e0801f0462 0x47e466c471d8a92 0x1b244dd83b50cba 0xd0c59f87968cbb) (w 0x1f543d58caf0816 0x1a7432e806715fa 0x3ea43418b45205e 0x1f8c2a482310e3a)) (q (w 0x1f04364801f04e6 0x27c2d08a59069e 0x1b2c534406782da 0x2fac977409f94d6) (w 0x7722a4c7c102db 0x210c0e98f6d0afa 0x1b242e689a908da 0x7c2a4870f0f82))) (q (q (w 0x3db42be89888b43 0x43a20e9c84303a6 0x279c4c783290afa 0x7640f784b903a6) (w 0x152438785a103ca 0x1f04364801f0b4a 0x202c40841d3839a 0x19c00f81d302f2)) (q (w 0x269c7b6901e82f3 0x38948398ba70e1e 0x1f043f181791492 0x1734109417980ce) (w 0x267a2a4c17903a7 0x169c4d4846d20fe 0x15241398b610d32 0x11b60bc801f00ce))))))))) (q (q (q (q (q (q (q (q (w 0x2f744f8844f14d1 0x52402081d923ea 0x19c00f817908da 0x113e2e692f682f3) (w 0x5e403381f105c5 0x129c8f789b685c7 0x1f0400f844f05c6 0x113e033817903e2)) (q (w 0x113c17191f510e1 0x19c00f817903e2 0x20fa093c12702f3 0x19c0bc812703e2) (w 0x27c3b7816c80cf 0x27e03387c1003e 0x40c41c88e991f81 0x1e4c99283a31086))) (q (q (w 0x453c812869b0f0a 0x7c04f870f0972 0x27e03387c10d92 0x49e78a8313228d) (w 0x3e444184ed20c9 0x1ecc397829d0282 0x5b6810839d04be 0x5b4189875b2515)) (q (w 0x1dbc8c68d13253e 0xe7412f83410722 0x4ec47f416d8f66 0x19a42f8812702da) (w 0x2d9c116892f0ab6 0x29dc08981e50c5e 0x1dbc81089cb1352 0x173410985eb0e5a)))) (q (q (q (w 0x97c3e086c90b4a 0x7c033809f231a 0x45642cb8802813f 0x1f5441684f51c8a) (w 0x6fc6c141278682 0x4d406f92df17f6 0x37e1a0839d01f2 0x4414038901b22f9)) (q (w 0x45b410780df120e 0x1e1c39685eb073a 0x97472192de81bf 0x5b62f5839d04ae) (w 0x5b406f91630729 0xd042f5839d13e2 0x49c976901117ba 0x1a142e692f70fee))) (q (q (w 0x19c3e0801f0cbe 0x12ba06fc09f08f6 0x18145bb800f001a 0x20b47b58ba51d9e) (w 0xa241cc41278e1e 0x5b63c9878525d6 0x40444f1917d12ce 0x5e618d8beb134a)) (q (w 0x419440280e12481 0x49c0bc41bf8f16 0x3cd48a791250d36 0x1f0436484b90b9a) (w 0x37c387809f00ce 0x95c14b4127803e 0x45ec2058c4922ee 0x37c093839d0462))))) (q (q (q (q (w 0x19c3e086c9003e 0x3a32093c1d301bf 0x28c48d0929f0eaa 0x1246898333053a) (w 0x1ecc640813b00aa 0xd047f19021231a 0x4b7a0bcc25f073a 0x1ecc0bc80f923ba)) (q (w 0x1b2409385eb073a 0x37c04f847b0f82 0x2d0a04fc01f00ce 0x7c97f84b9204a) (w 0x27c03387c10d92 0x498c22b926081bf 0xea44dd8a710102 0x97c1bb86c904e6))) (q (q (w 0x1049398a70824f 0x19c00f81270292 0x10604f87c101be 0x423c14b82eb1891) (w 0x2b4c57e4127873a 0x49c114930522fa 0x26ec1ce83411fc6 0x1b2402085cd0426)) (q (w 0x37c12f809f0f82 0x1f0200fc01f00ce 0x1062e2801f25c6 0x3eca033c01f1599) (w 0x3744751409f8242 0x49e2c48cc281bf 0x29ea0bcc13b0731 0x4244b141d38c7a)))) (q (q (q (w 0xb8e0728a9c841f 0xbae2b1856f0011 0x7c3e085c51765 0x47c26685ae8637) (w 0x113e2c290508753 0x45a41188beb1471 0x171400f8acd0972 0x33ca020c0410636)) (q (w 0x10ec5d5431b88ae 0x7e00f8ac488db 0x42f20bcc26902f1 0x129e12f839d0f66) (w 0x19a00fc5c5003d 0x1b5c25c869b0e1e 0x171400f80410d06 0x20ec4218a72803f))) (q (q (w 0xc3442e88bc8083 0x17c2668b1c80cf 0x3d4c77b44f5823e 0x152631781211afa) (w 0x26222cbc263152d 0x1a622d0c1eb03e6 0x30ac14a45a78f86 0x22411780fb0622)) (q (w 0x1ee1da807b0406 0x399435e82ad0561 0x42d43c587db0fba 0x118441c87311de2) (w 0xb343a587208407 0x334475286c10d2e 0x29b2156c3d91aee 0x203232eca3f1dd6)))))) (q (q (q (q (q (w 0x1ccc6cf469797fe 0x1c761fe8c4c8d83 0x22ca390c1e50bf6 0xaa427f856f0e92) (w 0x1d2e1228af28e5b 0x2ac2291c523010d 0x16a23facad10b8a 0x1fde76e853b0ef6)) (q (w 0x1afc35e805704d5 0x1e0c3c48d4a8ffb 0x100e2018ea89017 0x204600f85791559) (w 0x20fe532801f14cd 0x2a92438ceef1559 0x22a63658aad1bc2 0x2a9c10985bd1541))) (q (q (w 0x18045f387c11152 0x2fea45ec5c50fae 0x171455048e78746 0x78486f899291ff) (w 0x19f20f0c9af039a 0x7c0d448119022 0x1e1c2f741a991fe 0x95c5fd8391035a)) (q (w 0x6b61ce834122fa 0x1204236c46d11d1 0x22a43e049078876 0x2acc82b88a9954e) (w 0x2d7a483c01f120e 0x6b450c87c10da2 0xf7c3ff8907149e 0x200c00f8c49083a)))) (q (q (q (w 0x6b63eb86010fc6 0x404455991391151 0x6b440848a9803e 0x31240f088a913d6) (w 0x22f400f89af139e 0x6a44018fab107e 0x16f447f87d70c02 0x262a0d4c65f171e)) (q (w 0x263a0d6c1ed03ae 0x7560d689e703aa 0x201a0f0c0570731 0x27aa20bc717082e) (w 0x171c4d748118b8e 0x174455745c7937a 0x17145528bdd1153 0x354c387877c917b))) (q (q (w 0x22f499b8aad108a 0x171442288bd10e2 0x2ab4754902a8efb 0x22f43be87d90b8a) (w 0x1a74165850a8efb 0x1c060328700908b 0x286c55f86d1156d 0xf263b983c890e3)) (q (w 0x1fb63f6876d0fe1 0x542093c607024d 0x1aca00ac155002a 0x332a359c251099a) (w 0xd401c8edb1132 0x540aa88df1133 0x28cc77d887f16fe 0x19b245ec1210c62))))) (q (q (q (q (w 0x21fc4978155016e 0x55247fc1212002 0x4541bf801504ce 0x34ec49c88db1112) (w 0x22ec47f862d09fa 0xfd41f28305196a 0x4847a084810906 0x34ec01c906e84cf)) (q (w 0xdfc316801502aa 0x40046778935022a 0x23a447688f1164e 0x4560908f4104ce) (w 0x99e7068df11969 0x23fe2be83250199 0x1e9c34186d50d79 0x243e3dc8b70920f))) (q (q (w 0x15e88f80572141 0x325210bc3fb042d 0x10a2491c23b1aba 0x13f21e8c18907a2) (w 0xc146fe495d8be6 0x6a632081a892cf 0x23a24c4c8491ac5 0x1b5434f498d9d02)) (q (w 0x26961f8803c931f 0x5024dbc65b1565 0x7b462849c581a6 0x272e19b8cbe938f) (w 0x301a4eac01f1545 0x31cc8ef49e18de6 0x7c51a49e3875e 0x1b9c60b49e5946e)))) (q (q (q (w 0x28063878f1c93cf 0x47ca507c8c91851 0x1e8c5f7893d1a0e 0x2ed48644a118446) (w 0x287e0f69028943b 0x3dfa515c13d1add 0x1d1a516c33707e2 0x1b0e36186bd05ea)) (q (w 0x168a517c08b0329 0x28c62f885fb1d5e 0x300251cc34115b1 0x1ddc2d64a3b83b6) (w 0xaa42328428947b 0x97414a4429879a 0x4646514a3f873a 0x33f40298d4c9483))) (q (q (w 0xdba523c3410736 0x39442b4a4b8202 0x29560358b7290af 0x23ac52ccb2d0fd9) (w 0x29b60f98c5094bf 0x29be5f78b2d22bd 0x385a22ac2db08a9 0x2e0a53dc6810d9a)) (q (w 0xa12542c0e5043a 0x13643604a8798c2 0xb0c166854a8d83 0x1a046804a898552) (w 0x21247904a8d8496 0x313c6628154958b 0xe9c5624ad38242 0x1c4434d4ac58f52))))))) (q (q (q (q (q (q (w 0xfc459b4ad58dce 0xd1c1584ad78f42 0x496c7604ad9a226 0x1864303800895b7) (w 0x2b967a18b0295c7 0x652579cac3003e 0xd5a57bc0d301ae 0x5d259bc0eb07fa)) (q (w 0x2bcc98341758bce 0x2bca59fce1b1566 0xcca579d3071c36 0x1d2a5a1c73509ce) (w 0x1ac2794b4587d2 0xc325a7c57d09ae 0x217c45f811f22ea 0x120416d88b91162))) (q (q (w 0x14ec2b04b5d890a 0x67a5b0c66f0cd2 0x12125b3c1971862 0x263a5d2c3f703ce) (w 0x339c483498f8d06 0x387a483c6831e92 0x1c649074ba7906e 0x13fc28486229757)) (q (w 0x2ed63178e9a9767 0x16ba5ddcf091715 0x48459290b71a82 0x140c3098f66979f) (w 0x2fde52f8ba497cf 0x2fee800892f201d 0x42a603c2f90561 0x8147584c17800a)))) (q (q (q (w 0x1da41688c069833 0x1ada603c3cd0ed6 0x1d2a60ec7a51aae 0xf7c5da474b867a) (w 0x105439a8c9e9857 0x43445884c2d9a42 0x34d418b8d209863 0x30c2625cc8303ee)) (q (w 0x3bd2628c62f0242 0x366c93b4c598ade 0x1ec43604c5d862e 0x3186388913a8d83) (w 0x1fca1cbc3970cdd 0x1ebc73e47f38466 0x32be41c8f649907 0x45265cd1bd1051))) (q (q (w 0x10ec406411583e2 0x330e389913a997f 0x317266ccb071791 0x1eb47034c5d9086) (w 0x338e195907a99bf 0x337e39b865119bd 0x28aa360c6d30d81 0x20e43a44a2b83ea)) (q (w 0x13c23a4c7650ed6 0x168a673c07109a6 0x340625c858b01ee 0x44745e483f508a1) (w 0x1f244078ec705ce 0x305a407c90311ca 0x348424a48e58016 0x341604e80c8982f))))) (q (q (q (q (w 0xc541908d211961 0x32c63ed8ec2862b 0x4302683c8391c69 0x10cc8648485087a) (w 0x20b4767443d83e2 0x400c17c8c3e9a13 0x30fe41687d51046 0x1c725e6cbcd2129)) (q (w 0x1c763e485fb0f42 0x32da1eac3d511c5 0x1d1a65bc93d165a 0x10ec241474785f2) (w 0xee40fd8a0a9a27 0x215e07688568773 0x1c6a3fbc5390fed 0x4ac486471b8c5e))) (q (q (w 0x2a7c7d14a0b8262 0xb144714d23954a 0x15c452a48e3879a 0xc8422c90fa9a6b) (w 0x2b40e0432183ea 0x2b61a381670732 0x28dc4d880eb13a1 0x28de0f5901693a3)) (q (w 0x1e7c48786cb16e1 0x6600c84b0921f 0x16bc2d4877b04a5 0x443a129cc09164a) (w 0x45126a0c7b309ae 0x14bc39185e51ebe 0x220c34d82370b46 0x12e499c858b01f2)))) (q (q (q (w 0x350492c89110f66 0x14be36b8ab10d06 0x1afa61dc5911875 0xdbc1c18bfd0e8e) (w 0x35161a087b30b26 0xd041b7838710c5 0x34bc17c839890c7 0x3512697c7b304ca)) (q (w 0x153c1e6800f12d2 0x1a0c3d98a4d0732 0x162c3c682ab0682 0x164406c80d50b1e) (w 0xf341c1836e9a8b 0x3d7c00743838682 0x1a7c34e852b0e46 0x360420583651a97))) (q (q (w 0xaac34187b30b26 0x3642c7858b0f1a 0x351435f458f8b22 0x1ecc06a858f0706) (w 0x25a400743838d06 0x293435f854f1a52 0xe0c3cb8c850fbe 0xabc3d986830682)) (q (w 0xda46a5458f8556 0x163c43180d31b02 0x1f641e987df07ae 0xaac1c1879717e6) (w 0xe0e1a086830f66 0xf5e2848f610fc1 0x163e53283f7139d 0x3c3ed84e10d85)))))) (q (q (q (q (q (w 0xdcc06a879707ae 0x1a7429582d10e26 0xac411b902f0d3e 0xd0434187b304ca) (w 0x1c4c3a343d78706 0xac41b4881d0d3a 0x34bc1cc83950f2e 0xe0c1a080d301aa)) (q (w 0xf5c35f8a4d0a9e 0xdca06ac7b30d06 0x14ae11b869d05a2 0x164662b87d7001d) (w 0x1f8428184e1188d 0x34bc06c87970b22 0x14ac15892bb238a 0x293435f854f01aa))) (q (q (w 0x1a0c3d9838307ae 0x1a0c6a040d58682 0x1a0c92c80d5121a 0x1a7c64a84a881b3) (w 0x9a4255823b0707 0x35434186bf0d7a 0x24b21ebc7b301b2 0x1a7a1c1c3830476)) (q (w 0x1e5c11b852b0b32 0xe64694881d17fa 0x9a452680551a5e 0x3541a086830706) (w 0xe0e1eb87b301b2 0xf64281cf43152d 0x1a6c387874d0a5e 0xe0c6a092590972)))) (q (q (q (w 0x35434180d907ae 0x3662ba92b481ab 0x3521c1c1030065 0x1f7437f40d58dae) (w 0x14ae18082a687af 0x37120bcc7b302f1 0x14be8188c73046e 0x35a22a7c1d71385)) (q (w 0x2a6c6c645918262 0x24b22c9c341199a 0x27ba2ccc0f50206 0x1a6a361c99703b6) (w 0x84c55044bf897e 0xe3c1a083c48dff 0xd1c5f647478732 0x83e07c820e903b))) (q (q (w 0x330a431c30b1749 0x14645e449698972 0x121424087f105b6 0x2a7a3f8ce0d1be2) (w 0x344c17f87bd2056 0x2fc47e94a4d83c6 0x31bc20f81f92332 0x27ac52681a9139e)) (q (w 0x210400f901108da 0x2a920d4c1490426 0x28642098f551cc6 0x4912236c01f1ca6) (w 0x3f04968919109a2 0x18042b392cd0dba 0x394c2368611266e 0x84c420841306ee))))) (q (q (q (q (w 0x27aa236c01f0292 0x11b4100856783a6 0x210400f92571566 0x18fc7ae87fe88db) (w 0x1eac16c881f266e 0x29940d48ab30faa 0x5241098f1f08da 0x326a0d4c841003e)) (q (w 0x11b632c82d989ee 0x1472300c6d5120d 0x465c1be4207840e 0xe8c80e451d86f6) (w 0x2c441738ec68c23 0x241e0b381c68fff 0x148a526c8391bed 0x1a9430042c18582))) (q (q (w 0x180622e88e68a47 0x4cd2107c101041d 0x7ec64841ff83fe 0x248e084892291cf) (w 0x278254fc82d1ca1 0x1ba462c49e18776 0x2d3e36e8b4e974b 0x495a297c45d0a5d)) (q (w 0x210c7e048319062 0x2dde4168b7697e3 0xab25f9c8431869 0x1ebc10142ad9056) (w 0x85e3d082168407 0x301a415c00717cd 0x1e2c1eb4be791c6 0x301e37c8c9687af)))) (q (q (q (w 0x18ea13fc33704fd 0x1e0c94f463b8e52 0x311e0fa8d6e986b 0xb3a310c6e90c41) (w 0x1e8453742cf9086 0xc56102831494df 0x2e4262bc30b2555 0x76498b4b918616)) (q (w 0x2e0e0728b8298b3 0x3f92637c1211951 0x145c83c4c918c62 0x1c863d087208a2f) (w 0x2fea152c2a512cd 0x1b3454649678c62 0x2fde1fb8bf6951b 0x24522c3cbef0b0d))) (q (q (w 0x37bc13342a5854a 0x1bee37d880e84cf 0x2b7a3f8cdef0fe1 0x67a407cae90d96) (w 0x24567e58b670592 0x1f7c690816b0635 0xc6e37b865c82d7 0x355232ec4b518c1)) (q (w 0x3eea37bc8370fb6 0x3b1a5fdc6030c82 0x2ff46d14c61a5ea 0x280e5fe8a02992b) (w 0x3b8a38fc3290e3d 0x1ebc64a4c9787ea 0x2b7c3688a28992b 0x2e9e7788ba69953)))))))) (q (q (q (q (q (q (q (w 0x330e55386cf1431 0x344e3e585d90fd5 0x34a66d08bff1f39 0x24c29ac7190a69) (w 0x7c40908ef89a5f 0x352e15a868c9a8b 0x353630a841f033d 0x35561cd90310721)) (q (w 0x2d5e3d083fd16ad 0x1b5e36b84bd0d3d 0x34d26abc0ff2259 0x225c65f4d35811a) (w 0x3ad26b1c1e30876 0x7c5534d658afe 0xd1c8a682b09adb 0x7c50c4d6f8f26))) (q (q (w 0x19748a24d779452 0x7b41414d7d8fb6 0x3b413f428380ca 0x22b44698bef0c1a) (w 0x9fe1be88d71296 0x2ce246bc5cb1561 0x2ac259cc341073a 0x180c2f74d838b6e)) (q (w 0x14c414b4d8d82d2 0x367e1d782311f2a 0x2e826d3c1ef1339 0x8c45224dad8d5a) (w 0x24ca3cec79d17ca 0x24e438d49338496 0xa7a6d7c87f1112 0x138c5fe4db58466)))) (q (q (q (w 0x15461b44e38e62 0x1f6c0b48cb8986f 0x2a3610c8a8c9973 0x307641987311839) (w 0x36fe3ed864f1045 0x1aee35d92d304d9 0x181c12191912289 0x1dcc3b889dd1916)) (q (w 0x21fc0aa87bd03ca 0x484581862f044e 0x29745608ad1223e 0x3c1c2db85c509ce) (w 0x8f42c580f901aa 0x1b2402d80751222 0x2d3c32e89692672 0x2ba457d8ca90972))) (q (q (w 0x42e26e2ca290d9e 0x1eac581862f18f6 0xd144ee8f4703ca 0x24442f886070bca) (w 0x496475f8f1114ba 0x131c25c868301aa 0x455c7244dcf8b12 0x18c431789f91606)) (q (w 0x1ecc1c08f469bc3 0x27e48be92210a22 0x44c090811b14ba 0x7940758de11636) (w 0x181c2f285e113ba 0x291411e802d1e0e 0x2b048a285891b9e 0x13cc2db84c709a2))))) (q (q (q (q (w 0x19745a78dc50fea 0x1b2499c84b912d2 0x15f43678ae91952 0x26fc5588a2915f6) (w 0x14462e68ab08703 0x30441a643818702 0x27e4003864f1236 0x162458f823d1e8e)) (q (w 0x35f48a284c71b9e 0x1eac02b911f0e62 0x25a499c86831ec2 0xe044ce80650cba) (w 0x2ba455885cd137e 0x2bec6548a290d9e 0x89c43f47f58d92 0x16247a34b1f850e))) (q (q (w 0xac48a283470fbe 0x1a0c3d98e651ebe 0x2c0a5a7c65d12d2 0xe044ce87f5163e) (w 0x2d3c52e85cd137e 0x28a43678ae91562 0xe063648afb1952 0x2ac41c085c515a1)) (q (w 0xe046c18ac08703 0x1fd65a78ab08703 0x22d258fc3810f81 0xd046104b4f91e6) (w 0x1dc431785aa9843 0x1e7461c8ab09953 0xa3c2d393288f3b 0x5442fe81568b4f)))) (q (q (q (w 0x1c2452f84848bfb 0x29126bec30707ea 0x14cc3924a459e86 0x18bc3ff472585a6) (w 0x371631790d29b07 0x373e1f2833d1efd 0x15aa6f0cd75215d 0x18d462d456b864a)) (q (w 0x1c026f5c44103be 0x142430f4def9112 0x3e04717461f89fe 0x2c945a889b92206) (w 0x24c449788f3165a 0x37de3e4879f1272 0x2f244c288f31c71 0x2dec8814e079c5e))) (q (q (w 0x2dee3cf83f5060e 0x360a70dcbff1371 0x1c6a70fc9b917fe 0x389647488f1126a) (w 0x2e263188b8914f9 0x36e06e80db0f2d 0x2e6a06ec7190ec9 0x3882713c6270b06)) (q (w 0x1c4c3c04c27984e 0x21a604588688f03 0x2912710c5fb1e95 0x279651a85b713ca) (w 0x120416d81a3054d 0x68e6f88e0d090a 0x1f9a51ac0152429 0x19962fb86650a32)))))) (q (q (q (q (q (w 0x2c8408d844f1469 0x3c1a51ac63103b2 0x1fc2784a458b16 0x15f46b844f18afa) (w 0x2340644d718656 0x18046b783929c1b 0x35be03c8db48c03 0x27965b289e51485)) (q (w 0x2172521c11b0b5d 0x17cc4aa485d886e 0x35861698d6096cb 0x32c26dac04b04e1) (w 0x100c24e4cb18a12 0x3aa2201c8490932 0xc9c2098c5d1a4a 0x2f0e5e18db898bb))) (q (q (w 0x27b26dccf9318b5 0x38c6217846719b6 0x1cc434186d30ff9 0x31cc4f247fd8f56) (w 0x15e436e8ba69c67 0x1940a68e308af3 0x27920a6c46114a2 0x191c55d4ba78826)) (q (w 0x3e45494e318c7e 0x367c14f804b1222 0x14c43df86c91246 0xebc00f82311f2a) (w 0x278c5ea8e4a8a63 0x2d0a4f1c3af18e6 0x1cbc4f18fe104b6 0x1b244078afb064e)))) (q (q (q (w 0x14c4397c7bf075e 0x1bbc6cf47bf803e 0x1efe00f87bf17ca 0x1cbe00f8be50e5d) (w 0x35bc78680f9095d 0x1cbc29886ef0f3a 0xebc00f830f04b2 0x12c8cd45318f7e)) (q (w 0x7c29889e30e5e 0x3e472545318f7e 0x2c7c2e58afe8e5f 0x31cc11b83748f3b) (w 0x1c0a3dfc46316c6 0x1b4c7894703803a 0x2a641ba46d38d06 0x17ec558480f9ab6))) (q (q (w 0x6147684a93939e 0x2a6605081f5038e 0x2a9258fc73121d9 0xe7c2c94b43803e) (w 0xc548b94c738f0e 0x2d2c7bf43159a42 0x367e0f88f530c5e 0x34824bdc60712f5)) (q (w 0x38d60fa81851e0a 0x2a5271bc4631a41 0x2240634a15942a 0x1936328864c9c87) (w 0x2792042c08510fd 0xcfc3a546519516 0x18bc7c080428e97 0x172c4c48aac8087))))) (q (q (q (q (w 0x10445df8a189313 0x236c4e78aa719b6 0x2c4c62d89850bf6 0x2ac44f581d90f92) (w 0x127a545caa313f6 0x2aca5dfc41318ba 0x10bc6998f191516 0x2efc6b5840316c6)) (q (w 0x2dc452783b31092 0x1edc2e885bf0b96 0x1ab635690b88807 0x27944c48403218d) (w 0x184c3018eb68807 0x27841788d1c9313 0xf345f384ef1846 0xeec193849d093e))) (q (q (w 0x2d4a545c6f11092 0x336e3d08b538f92 0x10645278c0f139d 0x2a845de8cdb1562) (w 0xbe44fd87630e0a 0x40c458b82b116c6 0x2ef61ef83cd085e 0x2a825c6ce571719)) (q (w 0x10bc5c68cdb8c5e 0x34762338ab2971b 0x5326b5c63113d5 0x294455c89d10232) (w 0x35ac4ca8a1b13da 0xd3c4fd8f1708c2 0x397c4e7414d83ba 0x7740a68aa113d6)))) (q (q (q (w 0x1d8c3938b8d1a3a 0x15f45de841505a2 0x127c1ef8be70ab6 0x172c54586f1093a) (w 0x28620a6c5bf1092 0x21fc4f589931482 0x2a844fd8a4f2002 0x10bc22b845b08b2)) (q (w 0x18bc0f7871c85a3 0x11665508993139e 0x2a9c3938933149d 0x3c5c41a8aa5215e) (w 0x2acc50c87a50cb6 0xf4c1e78ab108b2 0xb4424c8407080a 0xbfc18b8ea90656))) (q (q (w 0x21242e58a8b029a 0x3e5c752414d8b7e 0xb465768a8119f2 0x3804113824b154d) (w 0x253a202c62f0242 0x1fa4332821721aa 0x10144b788c5125e 0x1e843e48c31088a)) (q (w 0x10646908ab105ae 0x2aa41ef8c0f139e 0x2a843178121066e 0x3a0c6518992842f) (w 0x101421789eb10fe 0x18bc0908c3103a6 0x9fe125827e880b 0x10b45f88aa7154a))))))) (q (q (q (q (q (q (w 0xd3c10b84051562 0x85e5508121066e 0xb463d2884905a1 0x264c1be8b29050d) (w 0x126c553832b0496 0x10160908849183a 0x3840ca808b1325 0x5444e7815d1946)) (q (w 0x18c473b8f99110e 0x426c4f588d903b2 0x10142178b1708ce 0xcdc5458a190de2) (w 0x15f48c144058242 0x328c4e789931a42 0x23645f7888716ae 0x2a9c125837d11a6))) (q (q (w 0x10142468487183a 0x85c55982d11562 0x286452783370242 0x2a2c37888491542) (w 0x199a0a6c14d074e 0x172c0a642d18abe 0x53620190c70baa 0x1d8c3b582f92359)) (q (w 0x16fc0a644038912 0x380443f8286829b 0x30b2202c62f0242 0x1cc42914407891a) (w 0x323c0a68aee88b3 0x116e1788270829b 0x2a9a244ce911bc9 0xcdc216812104fe)))) (q (q (q (w 0x293c50c8aa1154a 0x3d642df85cb069e 0x2fc4247922a8a47 0x148e1a785231fe6) (w 0x3ac1fe844d1395 0x82410089cf13d6 0x1e845518a4f1566 0x293c10b8ab28403)) (q (w 0x21240a685d50402 0x307455142018de2 0x1bc45538ab30af2 0x2a8c1438992842f) (w 0x2d5c4e78209040a 0x82619b887f118a 0x92c10b88090401 0x2c9c84d837d085e))) (q (q (w 0x2a8419b81210412 0x5342ea85231562 0x80650c85bf149e 0x1f12104cd2b180d) (w 0x212410083a70f52 0x2942100c5cb0de2 0x25e45da886b1f22 0xff45518c290bf6)) (q (w 0x85e3d081cd01d6 0x293c4e781f70acd 0x174474282171542 0x85e42485bf0b96) (w 0x14038824113c1 0x221c1b18aa08a47 0x273c0758357119a 0x1da427789e1042a))))) (q (q (q (q (w 0x327417a83df0832 0x34e438b852304e2 0xc9c378834f039a 0x172c2df8a4f0846) (w 0x9c61dd8c331092 0x1dac2a584ef0df9 0x1c3c1384523864e 0x85c55884230a46)) (q (w 0x172c378814d1012 0x85e42482010776 0x85c64983bb140d 0x8062ea8b6f0402) (w 0x85e5da87711df1 0x2ac41ef84111526 0x2c4c6dd42718c5e 0x260c4e78a19050e))) (q (q (w 0x31942fd82311112 0x32a477c8aa5124a 0x4840e687710f3e 0x2cc33644238c5e) (w 0x226c49a814f0356 0x2c4c4c289831112 0x8144f58993089a 0x2862059c1cd03ee)) (q (w 0x22242918d0b050e 0x316c49c8705089a 0x273c2fd8ba31666 0xdb407084230166) (w 0x484317827106de 0x2dbc3e48a4f1546 0xf6450685d1039a 0x1bc47dc87891e32)))) (q (q (q (w 0xecc42485cb1562 0x1bc450685cb1566 0x3be43bb8c5a8167 0x2a8c21782718c5e) (w 0x125c2f881211566 0x104c62e8bdf149e 0xf647dc87830166 0x1bc42e585d1141a)) (q (w 0x27945b783b31092 0x92c63740b3839a 0x53410080b28767 0x16fc64340b38baa) (w 0x431c059c0b3029b 0x108e5078b368403 0x2bea13fc33704fd 0x19046c6444d9e86))) (q (q (w 0x152e00f8abc8a47 0x2ab22bccaad0b6e 0x15e457c4665803e 0x11361008af9089a) (w 0x4a22bcc5cd1559 0x44b411783b911ce 0x206040919a8253 0x4aa21dcc66515f5)) (q (w 0x279237ec4fd2122 0x15540e0483597d6 0xe6c4f24555838a 0xcee19d850e91cf) (w 0x2ac2287c3231755 0x17143be89339e86 0x12c024838e929f 0x3aa438c8ed893a3)))))) (q (q (q (w 0x13fc22b903108ba 0x13fe70589e488af 0x2ac20acc1591a8d 0x39fc4f247199a8e) (w 0x281e3b789e493c3 0x2f0a506d2851b35 0x210c1cd876f0826 0x3aa46908d50941f)) (q (w 0x351a540c1f7062e 0x14c43ce4a8b8d96 0x2ac2298cac11562 0xd045e8861113c6) (w 0x18461cd85310f6a 0x3d0c308879d1561 0x14444df461193ca 0x278e9728d468f3b))) (q (q (w 0x273a549c2351aad 0x17345504aed8bf6 0x2ca67a1879c9627 0x2b425b7c5f11e0d) (w 0x1b7422b4b8d9e86 0x115e230856f1756 0x1c5c22b859d11f5 0x2fc424b818d047e)) (q (w 0x2efc62e8a0f1b4a 0x1dbc2098e231c32 0xe6c1a086111086 0x6364a7844d13ca) (w 0x41ac1b3439b97d6 0x18466b68ab888af 0x2ada3b7c9d51569 0x8fb9686))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1805979735667294212),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,702641815212294172),(10,1261025489527685125),(12,178125984538633),(13,10773132750418941878293),(15,139102516093015),(19,8117414157133615939717),(21,7674732831760427630725),(30,4685909879624235917343),(32,1157564208629350464),(33,520008283728189314039484319294952101789772),(38,4523492377869821477881241731743884),(43,1148550411634647175),(51,32038674262801896899411984),(52,6383334645262242160775),(55,6789122479188201341063),(61,6678482549341814923397),(64,1031430429688012953),(66,1265578019905789974),(75,547233879010451197975512285317),(76,1035950524204638342),(77,9961593115210722435078),(79,93696436884977388666396697),(86,40877939517238254298639882952757133456),(87,9445881522748464226476),(89,16712081601),(106,127008962437301),(108,68009641311112967805321352),(109,619044376919488645341228990619),(110,72846562326909970040619181),(111,2150098845719558013830939430526982),(115,130857387729111),(119,16710811672),(125,6789217066326187810969),(126,86321931657268),(134,954848893111279751),(135,1843320),(136,1144037465621446814),(138,20771337609743961784390301034488209425),(142,3456759802610970293228846808983953707041439748),(145,1396163716931960851),(147,1148538315798208669),(148,594269556464569953976008777876),(155,968373436358566035),(161,963870386419859607),(163,1121500773102297223),(166,2039894),(172,1035953269896093817),(181,8080543201829485658269),(182,8375677594009993519254),(184,35364548603457168262610966),(186,995397782834733202),(188,8523251546600273862791),(189,11806335077677747380245),(192,16107872376),(198,106115153993780),(209,34714232177363793675649271415295248905727386058775),(211,14093884489946221633567),(212,626470506182443339002996514841),(214,711647910324084761),(216,62870636590030026458628232),(220,67405731727066671241920652),(223,6247608626919592062976466960687140),(231,10330568523584068886553),(233,69824827285535),(234,864777999537676313),(238,711654512695975969),(240,74356280566225577106915463),(244,5756068777312087449624),(255,8301967182756440096913),(256,2040001),(257,9408924972660920164535),(259,77077913344508114605678737),(260,2576140869556192473976843096408108),(263,959366236432547864),(264,507587455961990950708201242668),(265,1139537711398584407),(267,2576175533993503016829639077396502),(274,2251609936497299083896645445173292),(275,1022608598670229528097451335705),(278,4706091006520444807941596649881622),(291,2150190453584585897409895756611588),(294,89464348038143194538647559),(297,8377363106487111451337596602859560),(298,5679649156072070306680192903675929),(307,8032775134194596154548934880378912),(312,38386973855493774584840214),(314,8782570580117619737042018246213673),(319,31133566345106709893292054),(321,257511174986999934456344789009),(323,84628386433217748785111057),(326,77380587593311189430771871),(327,1153060607123431581),(328,26296534923593984560586777),(338,2150158271677774314969489882955825),(339,311992928758686608703401328670),(342,9408979025199143248053),(344,12483674284),(350,93091568245876895357747245),(351,21103705478202829551900480125868154935),(352,1207024624592855044),(359,76473450466229845700911272),(360,106389051217826614702506001),(362,16711598134),(364,8052809885368284702762095066890244),(369,3468379728164182761491),(370,703177749932507134316507275276),(373,132505782591621),(374,4868293345967529398097962876371080),(394,4462608014786180301107984052879496),(397,14020390286112150470763),(400,58337201659966613343051918),(408,1080969475564830864),(409,1071984270166769830),(413,126035018222850515277357075),(427,1387141674136010772),(432,1116976830227611700),(433,84628017354219986402648089),(435,307041169708493860410606764060),(444,15089733919008555704326),(448,1134999473396588649),(449,59244043621148172366184581),(455,855785096552431766),(459,29319845686869884097708052),(461,12953510009),(466,9445881505703953555615),(468,12618036868861837647879),(473,255044061059530469761928601620),(476,131949717823575),(479,1540282755714834454),(484,1711436585126035507),(485,126035017979635242799349786),(488,9298154414233064145051),(490,105015240130715),(491,9408970008105223291046),(492,1153058409375260853),(493,9445881518899099820187),(501,14020088509750529450013),(512,307041168527758110209454997532),(513,5192925804921273141655914109460665),(514,314466089639593433929370247185),(515,42540407629094653310382290514216427677),(518,139100905914525),(523,9445872508950931841197),(528,77078356138423477672861853),(529,38388006895661207014055961),(531,1135012671898681500),(532,9408974489714014150812),(534,76473081297118850762317849),(537,11806479192865621934111),(542,3568289390562598732611920067987327424508715033),(547,1720444882952609823),(550,1966273),(551,1540282755445891091),(553,118479379190005248588890142),(554,96114251522628260181975070),(555,479138177808791629520348145693450481958940),(556,9408961006405741748350),(557,1035932929870848134),(566,8052809885368284702762095335383058),(571,5152348602382944499075917903282326),(572,1144019320927789214),(575,63475357754257671850197139),(580,38388006895662307666550809),(592,1491011),(595,1040435979809628329),(596,108311694327940),(597,109411205955716),(598,116008275722372),(599,124804368744580),(600,178125984538628),(607,71335183677961896652873934),(609,8376949633909195151582347344945156),(610,1026937276964839556),(615,1648386740299874350),(618,1540300897656692758),(621,6641530511650326749316),(622,1035945575865442438),(623,84628386433217747979804692),(625,633902378027490739006205272247),(632,8892362084953949020305),(634,31133308234798268361678855),(635,10330568516987066195975),(637,77380661164111953510400169),(638,15053020595190753755202),(639,9408924967160811806772),(640,112709740839044),(641,1116972980930379901),(642,9408668240540165546134),(643,113809252466820),(645,71335183677961894102401192),(646,120406322233476),(647,9445818460806594437293),(648,16912687228),(651,307041169708493862060008423452),(654,767611684168060962188527058950),(657,9224385467181551575197),(659,9445818464106941358256),(660,871548175553122928988525289504),(661,20937491029981659904123799625613516830),(662,7564052382712339865754),(663,1031430430359216309),(664,9298122889584891101305),(666,72845898136035275568423052),(675,6247232244784786599469680049668102),(676,38387195238940657437827097),(677,1139542661483110521),(679,5829873724570430832665),(682,7637807818416556556438),(691,954849990944677943),(693,132503634845841),(700,1966233),(707,1032473428561901739074327486470),(710,9076816018191838306482),(711,954868684588818493),(712,8523224525002509590663),(713,74356022284786947610296468),(715,74960153112659740337406072),(716,1080963426908545158),(720,702640713217089569),(723,76776124679011271070621853),(728,77078356160951919358443701),(733,626470506219255790949660500104),(737,141303956013180),(739,123705259655192),(750,124825870961239459784966194),(751,124826092304153396034289690),(757,959367338091946117),(766,1012719580152844817852717539348),(768,4990069518815370949518593885544598),(774,11363649242107862130708),(776,1139537163924217958),(783,1135030266232471759),(784,9408979020804116873397),(788,12987079838376621506589),(789,12986944727639021322271),(793,14093884496543895789647),(796,1540281106178498585),(797,38387232159456451411697686),(806,9408956492909435781240),(808,77078282130749906077515828),(812,10330361346456203501573),(813,1148554810352246968),(814,132506655170765),(817,940872213290279997007087788065),(818,139104328032343),(826,13208364209366676987945),(834,15436906723),(837,881451091183166767883663024196),(841,10330415394599735599109),(843,1445725307562475582),(844,1139527816062607517),(848,67103020796430335752749201),(853,124825465155388385798840342),(854,6936898554770341732061924385153049),(856,13208337187768711503919),(857,3837386685925652897799),(859,9187550532977523703905),(860,66498779238544706425299091),(861,591805464962388550286618984615),(864,1085494519158989007),(865,8264852992934283845665),(866,1148550411634450625),(873,1085494519158710445),(875,1040457423171911813),(876,76472675441731484377055377),(882,9335052420825128099997),(886,1153058409173934249),(891,1148550411634614491),(893,519972560685161018099072178292426002579486),(894,555406626740433578801424519068819323617297),(895,9335092950472928428184),(896,10330361345906179227665),(897,32039854985043497856811029),(901,1639370194458083372),(902,1837536825003573292),(908,138552693170280),(909,124834577955048838641868832),(910,38388006895683748143300637),(911,72845455409654113286480017),(912,37783433305411991298613273),(913,1135039063399170220),(914,138554371768461),(918,76775681921134051743604901),(919,9298118379386046562428),(928,11806208965891655467037),(930,8855301950424768430248),(931,5030646706240392600735480630411414),(932,4888645092304779248445423617441966),(933,262463237633895815541051154436),(951,1139533865389334624),(954,115465402853036562720612384),(958,16980385985),(960,77380144830940816776470673),(970,950363987329343654),(974,16912449560),(991,69218124476438668184379540),(1001,77380587593332631719485585),(1008,1144052860663316666),(1014,1711436585126035516),(1016,4237577169922017619586524747367021285474795552),(1017,1031448573777354885),(1018,76171219011327288522760316),(1019,108211478896886720404004943),(1022,77077913371533558110601384),(1023,1720444885033271343),(1029,9113547359708362563741),(1031,70126147105804338180038820),(1032,136904298446878),(1033,38387232159450403762200638),(1036,9335169515514951745656),(1038,860288146155643045),(1042,1153061708313116862),(1043,14093884498192089202719),(1045,68009641239055924328562821),(1047,16711483432),(1048,1148557009375518913),(1050,1474681),(1054,15200689127221835259936),(1055,1139528366354800704),(1058,71335183677961894102368397),(1065,1751936540138848260),(1066,62870636653085369849487502),(1067,14499438108649850052614),(1068,15790975927630359339028),(1069,126035128903311657187844116),(1070,117571946960034927953240108),(1071,1823994134176776196),(1072,1842008532686258180),(1073,11806479192864413949969),(1074,10367592619970448998420),(1075,29319919505397767626555414),(1076,72845455256526777952116878),(1077,3547445),(1078,544750442628953971534915158044),(1079,19948751844240868136501252),(1080,9150611998933997396054),(1082,3318031),(1083,3350799),(1084,3481873),(1085,3547409),(1089,9224480046622218576019),(1091,3514649),(1092,3547417),(1093,3219739),(1095,3318043),(1096,2892061),(1097,3514653),(1098,3547421),(1099,1724914395572043808),(1100,232759023920552554471440326663),(1101,3547423),(1103,9408979025202968649887),(1105,1022438075987976340),(1106,252559716987521837668862312452),(1108,15101231224),(1109,2629929),(1110,3481897),(1111,3547433),(1112,1769972931565568044),(1113,8892402627796626940069),(1114,11806353092076256960529),(1115,14499618272979467206722),(1116,1819512527466643500),(1117,1842030525603495980),(1118,16118654181955354913900530910475026457),(1120,1176501089039917271056484411686916),(1121,11252991316006586122306),(1123,959367336615452819),(1124,3121461),(1127,9335174032860353331369),(1128,1265541735216627734),(1130,3137847),(1131,16913473660),(1133,3547447),(1134,14794766178158820032578),(1135,19949194611137382822494212),(1137,12819341489),(1138,810733705035423879),(1139,106115288719412),(1145,3547457),(1146,3252549),(1148,3252551),(1149,1139536064412590180),(1151,8892109854234201129096),(1152,1000352270494106844473351045152),(1153,14942340130748496445506),(1155,67102393593621030745907342),(1156,38386973832963681350451225),(1157,14610298737421724516418),(1158,116558031536260),(1159,68726389776408),(1160,1134987379439861884),(1161,1044961022799544429),(1162,5111711971772587440219856609452180),(1165,9408947493956987871391),(1167,3449175),(1169,8560320691626237665413),(1171,1143994578694602878),(1172,945889557857517472536567668761),(1173,1000352270494106844473351020576),(1174,131951194325124),(1177,16913170553),(1178,3514721),(1179,963850593599782998),(1182,3416421),(1183,3449189),(1184,3481957),(1186,16712016084),(1188,3449191),(1189,3481959),(1193,9408979020804250837151),(1194,274854729019115366590001463342),(1195,990909030104211589),(1196,345764107516461582118808967110381446242440),(1198,1010196854899879905402200621122),(1199,28412966809700322802835487),(1200,5172583969358076896419974768468118),(1201,684627416702812184),(1202,1008886589873487968),(1203,29319845718411576177057817),(1204,1085494519158972589),(1205,657604719426961424),(1206,38386973832971928358608918),(1208,76473745654672370307825840),(1209,126034501659974902867107860),(1213,66196547783641049131622548),(1214,126034354072493372836585513),(1220,1080987620459790493),(1222,1445725307562344510),(1223,1121523316177797284),(1224,51177428023221085793878941840464576518),(1234,4686035998006323879967),(1237,11806353092076257116189),(1238,68915560935102388437680265),(1243,9187564042125862961278),(1244,11806488200064071442464),(1250,7895918115861831000198),(1251,11806208974137992618001),(1253,287228385538451353318900047892),(1254,1117012568181407864),(1256,855785096552194183),(1258,1139533859148005463),(1263,54709649410832983379918876),(1264,959372835784204340),(1265,8486258962215065296920),(1266,1474612),(1267,616566985794377865346520776836),(1268,711649014467035166),(1277,1144031963700273247),(1278,8265145769249180598430),(1279,1148554810352263394),(1280,1139543212379906212),(1281,77078097640791172657283238),(1282,9408961009155191931064),(1283,9335137974922383794228),(1284,14093884498193632993367),(1285,954863736585379972),(1286,5132046379694072084992626099626120),(1287,9335137989766461972661),(1288,126034501659974902866935813),(1290,2031683),(1291,9150409303414520447096),(1294,11474311698749485088793),(1295,10330469437794794242065),(1297,28412966787175725985407001),(1301,67103315912816914783772817),(1302,37781330218940160975044630),(1303,56825896815999337094086801),(1304,527425932573040667241065750621),(1305,15237447501881062907935),(1306,56830176156968597781785874137180528665),(1307,37783433390982036237852701),(1308,9408965501757622247605),(1309,38388006850631808615440401),(1310,1540298698364862486),(1311,55315034761450421757214855),(1312,84628386289094863456772113),(1313,12617996332615759814681),(1314,1031445275242299539),(1315,1148524020133961863),(1317,7859159753297432559769),(1318,1148550410023739551),(1322,7674566198024459092103),(1324,1878069771338743868),(1327,1445724207111176252),(1328,9408979023553700946079),(1329,7342659926432953974919),(1334,11806353092076122742801),(1335,15385147558008749203492),(1341,886471457400942560273295024160),(1342,12986944727638753157151),(1343,1148541615004549255),(1344,72845898068465885511917716),(1345,1153061709319733421),(1346,287232617701125675311106826259),(1347,257506036793989633953746829320),(1348,77380624486820780614983845),(1349,68727597752421),(1350,287234733911821991750637297705),(1351,1040432680335081607),(1352,1031424932129874068),(1353,7121289988699245977733),(1355,1116972980930379896),(1356,4888610422728648514998616997470353),(1357,9408668240540568223894),(1358,3468379716618840866835),(1359,1148557009375166637),(1365,38386973832966430800666646),(1373,981902380337037398),(1378,1121528813735911607),(1381,1008926177124515936),(1385,2352974933726346100123832875687944),(1386,9187564042126802657476),(1387,37781330218939061262123040),(1388,74356059178275094559817878),(1389,609136625549358428175966994583),(1393,995412629462950021),(1394,139654889193593),(1398,954848891298914397),(1399,2039832),(1401,17047396478),(1403,6936696433976968110220),(1410,11474167580812160262173),(1411,12618036870511105556559),(1412,5132068674705623946038599567777845),(1413,828761848849604741),(1414,9076653869361651949718),(1415,6936804533563372576901),(1416,1720444885033271358),(1417,14362550358),(1418,6383316631413488566420),(1419,140200686117036),(1420,3579082729298489434143),(1421,28412966809682178847457300),(1422,28412966809682178847457288),(1423,77077913371531361771774111),(1424,12618009843414641926169),(1425,7859182273494592667801),(1426,3383639),(1427,3383607),(1428,16912424984),(1429,18740379584583234373206036),(1430,3416445),(1431,309520072655047512638869700640),(1432,309521886338974382107604516944),(1433,309521886338974382107604516896),(1434,37783433323428041827393568),(1435,11363757328497979400217),(1436,824258248953725061),(1437,131401304367238),(1438,1071984270166614182),(1439,2080894),(1440,544759509646406076895413289100),(1441,1139536058171293783),(1442,170158797070203461017491916287379673071620),(1443,13023973324872827199510),(1444,12655038443398636167190),(1445,1540282755446104086),(1446,11437373172956055117855),(1447,15975317252734615625745),(1448,3383679),(1449,38388006981259840396443708),(1450,56826191963905616159858828),(1451,11363757328498918924313),(1452,11363568183911840456729),(1453,1148557009912430812),(1454,239478005721006349672821270983615739864671376789094404),(1455,130306355986532),(1456,106397868775004646683181072),(1457,106115691282591),(1458,20771439044079435365527062735395242030),(1459,5111711971772587458231506138464396),(1460,16711680064),(1461,12885884992),(1462,1253496),(1463,1031441426750275677),(1464,983064),(1465,62870046294216368882516103),(1466,8053850136),(1467,9408979020802640289975),(1468,1148557007965921468),(1469,37783433323410446352719904),(1470,1540347084392816662),(1471,28412155085388391460806675),(1472,12618144956902162350131),(1473,35062058741003645136085011),(1474,1148557009375428796),(1475,1148557007965921461),(1476,29319845718415974894657558),(1477,38387896273767753061204000),(1478,138553498476640),(1479,1253472),(1480,2398355975300804952081),(1481,11474397260544529956884),(1482,9408668240540568117398),(1483,5172638443557316751253578446143660),(1484,12886155328),(1485,29319919527919614859722784),(1486,29319919527907518755242016),(1487,250083535267882063511752671273),(1488,115465033918161135642271766),(1489,12987070831177568067609),(1490,1153054011127603376),(1491,139101174472756),(1492,14093884496543291547703),(1494,1396182409099534374),(1495,4686035998005518393373),(1496,1022608598670481767612419940439),(1497,1135030266232430748),(1498,314474553190431071833931874336),(1499,84122639171612),(1500,1112492474403037332),(1501,314470019017617731374681423894),(1503,77380587593311189632196768),(1504,1860020734655873062),(1506,1153060608666992819),(1507,131951664209972),(1508,262470492037476332793191841836),(1509,9408979020804116955332),(1510,77078245457959033134047404),(1511,8377244302933689243461209767206937),(1513,846777897163399315),(1514,959370087072440467),(1515,9408979020801700700329),(1516,77076068480927015890034836),(1517,1265563178176503830),(1518,991333),(1520,250093206342352544623625445398),(1521,63477776521383864298703544457057632288),(1522,138553766912117),(1523,9445818460806795747517),(1524,990909030104408212),(1525,991285),(1526,105015844151461),(1527,3416373),(1528,1139543212245393596),(1529,9335137985918171078813),(1530,117658012811350),(1531,37782916774043986040168465),(1532,9334881264245931221140),(1533,9445746396065931976861),(1534,140200551833772),(1535,3137857),(1536,38388006850631808615448607),(1537,287221736372624968617094840352),(1538,12987503176741325889561),(1539,4095636594410358423596),(1540,3383655),(1541,1720444883154198590),(1542,69521019982603231002017926),(1543,240188780588128432159266676761),(1544,9408965508355497320607),(1545,1121499673590669445),(1546,9335178533710127866013),(1547,58337681387912967446855837),(1548,77380144655277889709908113),(1549,15237582613719651172374),(1550,77078208564476386293039201),(1551,703187724824897537175839735820),(1552,7932928714644005372054),(1553,8892199939422498898056),(1554,215421214167891416914290016281),(1555,115154464449364470780436548),(1557,467979722856854997704817434656),(1559,37783433390982034291671069),(1560,38388006882169101574660118),(1561,1139547611097129129),(1562,76473819441645366543835308),(1563,5152286701149998147341654684713095),(1564,1044961022799683748),(1565,9076816018189959184531),(1566,711652310518341665),(1567,9408979023553701331164),(1568,38387896201690914952200230),(1569,5829855722268025618455),(1570,8449437548707872874653),(1571,67102135271649454511538321),(1572,139100905971886),(1573,9445818439364708130973),(1574,309521886338924840862301519904),(1575,11363716799950899028004),(1576,38388006895679900456771609),(1577,828762948898160788),(1578,12618144956902162448454),(1579,31434469571377318393446417),(1580,3579060207449779937300),(1581,38387896215219308503482400),(1583,74355727132377067642077332),(1584,7748727257969816233773376708730962),(1585,9224480046622017282231),(1586,3514711),(1587,2810167),(1588,38387453493357689371549721),(1589,67704494910301063121977368),(1590,14020097521899197399100),(1591,28412966742131483441569812),(1592,29319919527907518889558048),(1593,63777921358654241313570964),(1594,2576153250165031468994611160285204),(1595,9445602263833815277713),(1596,11437373169107428777991),(1597,1544788004811014176),(1598,18135842811238431282331656),(1599,1544752266052026376),(1600,70126220757662196286144644),(1601,9408924967160811806892),(1602,140204578291884),(1603,16711860310),(1604,8117414155484147056661),(1605,28412966863738020437475350),(1606,28412966809694825110355993),(1607,2039904),(1608,106391228194838840603238431),(1609,17047691390),(1610,9445881516150320717996),(1611,11806479192864682352657),(1612,1585381974309830688),(1613,1787965337157812228),(1615,633901471333153050184327233708),(1616,77077212197062438848536726),(1617,10330613552982870114321),(1618,945824577910268267328631742508),(1619,8892402627796626964589),(1620,12618144967897949855766),(1621,11363649245956488470569),(1622,846777897297813668),(1623,9408965510005369061569),(1624,77380661402831324217852123),(1625,1121496924677243028),(1626,1783483730447679532),(1627,126035128867289459990233148),(1628,42374132432687432042684275709155991709),(1629,103915996954781),(1630,19647258394216945212899336),(1631,14093884496544365289527),(1632,287231407963658335234835030038),(1633,1035944473803038825),(1634,2531609),(1635,1391629878721413128),(1636,89767022219441209998868516),(1637,11437373174605322436639),(1638,828761849185280148),(1639,15237582613718174720022),(1640,1121499673590669476),(1641,693316547372087957579322564630),(1642,29319845686869884097691656),(1643,1121500773102297238),(1644,3813571725788089097428966604677465285943738412),(1645,963886877013450847),(1646,864776896871931929),(1647,1148557009375387855),(1648,18740379517029239962648584),(1649,77380144655278989489971345),(1650,574474000741979680196294533256),(1651,8449568166842706763911),(1652,77078245480485829578571935),(1653,9408947493956786569375),(1654,10330424401798990340103),(1655,3449113),(1656,2629913),(1657,9224227824150620070042),(1658,11437274089914821238809),(1659,38386973855493775927328800),(1660,9445881522749001547966),(1661,136353737015392),(1662,1148524020133961878),(1663,8560320698774472663204),(1664,1031445275242373267),(1665,11806479192864883712025),(1666,62870636594538024132509831),(1667,9408924972110560370878),(1668,1148557009375371469),(1670,9445872477612233072813),(1671,9408771818932743168154),(1672,62870636662092569238446216),(1673,14020088509750731038780),(1674,1121523316177813670),(1675,963857191877664901),(1676,66497856833787026402869393),(1677,66528238952489),(1679,13171538285660035973180),(1680,106115557081245),(1681,125358553636967),(1682,8412562077158187901096),(1683,616568497025452864129841119367),(1684,38388006850631809420746777),(1685,314470321470415540720478142508),(1686,108211478896886720403791879),(1687,72845898136035275568423069),(1688,995397782700515474),(1689,9408924951217289207968),(1690,7563885733583007129735),(1691,4990042272347147856988088550359193),(1693,12987070831176427241489),(1694,124825391327875843876003871),(1695,9335137974922451017888),(1696,1044962122311065735),(1697,8523224525002509770911),(1698,240188780772717484930513690649),(1699,8389599336),(1700,4361173682034490242070852326752391),(1701,881448370804924729788666880045),(1702,76472859940697968619978892),(1703,846777897163235461),(1705,9445872513900143747260),(1706,74356059173770395689255078),(1707,7121289988698641997957),(1708,77380661366797577248817318),(1709,1022420481855627428),(1710,1022418282630906004),(1711,9445818464106740195504),(1712,130302598029444),(1713,314473646274561299195126587417),(1714,72846082454832482526281868),(1715,74355727132375417770549383),(1716,8523224525002509566087),(1717,954849988931477591),(1718,1139537157682937943),(1719,8560320675682782093445),(1720,8892199926227688104071),(1721,8449437547608159715461),(1722,9076874545743393079471),(1723,756672915240050728),(1724,9076626847213997645974),(1725,76473819184913246393303190),(1726,37782658519626953905217568),(1727,8523251547150365376687),(1728,8523251547150365401238),(1729,14093884498192760496175),(1730,9408668240540769550486),(1731,66497856797758229383905413),(1732,38388006850641155605127193),(1733,8855301943827497287845),(1735,9150233644881339097129),(1736,1148518522441425049),(1737,9408879922918536241297),(1738,9408947495607329104049),(1739,16644841592),(1740,6494006103054195196039),(1741,139101174472878),(1742,1135011022027219100),(1743,2576106206327918440218564071989270),(1744,14093884498192089227295),(1745,77380661402831873436532908),(1746,846777897163571333),(1747,9297807599672186118169),(1748,77380661402821424854696095),(1749,125355601207437),(1750,7748727257969004527485739950465046),(1751,10367642179909597126688),(1752,4624934140076169162931527503552660),(1753,126035128867289459990429732),(1754,1035927981531652233),(1755,9445881522749001416894),(1756,38387859321731161084379168),(1758,7822234725107067043972),(1759,9445881518898898518175),(1760,1116968032187777040),(1761,9408654724793481027741),(1762,38388006895679900658098201),(1763,4827787959666002072814074915397640),(1764,9445872497403442348204),(1765,62871780364728738858016908),(1766,1026918033095172228),(1767,37781330218942360132517910),(1768,14942159953224739758086),(1769,232759023736076107084845989908),(1770,19647073881740212246355976),(1771,7674638256169058181253),(1772,72846488535441619373424808),(1773,77077913200374231879385247),(1774,7637744768020833730696),(1775,65893984233300869403254917),(1776,609138741132487128346504085672),(1777,9076667383459068944534),(1779,3137817),(1780,1711506404651393084),(1781,4686022487209253806111),(1782,9445602263833277620257),(1783,15975065032461302022161),(1784,14020088509750529499195),(1785,614081130122138649675026276472),(1786,136353737015382),(1787,264157561987825255281523064071471062194897599242510368),(1788,614076294861681134167680811156),(1789,70126147096801536703266948),(1790,32039854998555396720312336),(1791,4575283464424686755886),(1792,15237433991081509568534),(1793,342311506240749574),(1794,869298094457921684),(1795,1416267478904332752224912299665488697293635616),(1796,9445881522747390484639),(1798,62871706577752443885592718),(1799,9408924951217557463185),(1800,77077913200374231879377053),(1801,59243416400319521383055493),(1802,8121016421),(1803,886471457437845056170932953120),(1804,1139516820879220884),(1805,14130777953351474946080),(1806,178126320082948),(1807,314474552489409746190603722784),(1808,12987070831176628543513),(1810,11843381705806361255968),(1811,3579082731498989207584),(1812,1908857),(1813,76473450466210052343849105),(1814,1540278906014343187),(1815,519972560299795235629690440237428496515116),(1816,9408852910117939150934),(1817,106115557081140),(1818,477902286114173899521553211533),(1819,869299744127836317),(1820,11806488233050628382752),(1821,557121078272726585324201902213),(1822,19949194611138482535448580),(1823,108312969494662),(1824,15301525545),(1825,62870636581019528467644549),(1827,5172638446277990141194655717916862),(1830,257506036793989633953746812936),(1831,232759023736076107085114449942),(1834,72845418376549429549342860),(1837,77078097884006443927199901),(1838,269902968788186869195566759980),(1840,14905446628855839596585),(1841,8120999977),(1842,8892375605650314944687),(1843,1148557009375109293),(1844,77378373745326616365891759),(1846,16644759672),(1847,9408947493957323702462),(1848,2398355975300804935697),(1849,1589840494832894014),(1850,38387453479834795660148768),(1852,129660762420795607546511374),(1853,38387859308204417270284320),(1854,9408947495606255362220),(1857,77380144655278989489987729),(1859,15302557817),(1860,31435871731111196889522201),(1861,5192923330552536312854939442921660),(1863,1117025213370474616),(1865,9445872508951535780027),(1866,981897982156251301),(1867,58337607600936672474423449),(1870,9408961006405741690977),(1871,77078356169959117942071416),(1872,1265545583842869270),(1875,12987070831177568362525),(1876,132504104681649),(1877,29319919473846178935898120),(1878,15348127970173423058976),(1879,959366236432547868),(1881,4624854909797813294788254985568404),(1883,131956026753228),(1884,38385793119740276307787798),(1885,20771540433833348987680678671466864665),(1886,20771540433833349061490185608892751894),(1888,609136625549358428175966994566),(1890,9150242661430939549736),(1891,1720444885033402462),(1892,5192928282312693481398185753829521),(1893,7895918079571503816727),(1894,66498484090639526938181777),(1896,72845455265533977341075596),(1897,77380661420849022000029855),(1898,7859141737249454276765),(1899,14429782056),(1903,7674638256168252850309),(1904,77077913394053208803508400),(1905,11806208974138261053457),(1907,9408947495606859612358),(1908,1148554809681158351),(1909,14020088513050138124341),(1910,981886983952621719),(1911,9445872513900143747292),(1912,1148550411634352305),(1913,940872213290279993158461399100),(1916,29319919527919614859411478),(1917,28412966787176825497002004),(1919,609136019684333933426464112808),(1920,7010591510958125006983),(1921,9408979023553499766974),(1923,1031445275242807444),(1925,2535588431865492539136796390588438),(1927,62870636653085369849487496),(1928,990912328840544404),(1929,8892375604550803300525),(1930,9445872508950931742894),(1931,1148554810352263352),(1932,1153058409979633848),(1933,12986944724889504325663),(1936,9445854497302611009720),(1938,96717644530288697423372305),(1939,1121526065091354820),(1940,52896666541324006669254792),(1942,9187519006128649724039),(1943,9335174032860353700024),(1944,1148557007496159389),(1945,1121527164602982497),(1947,1148557009912316094),(1948,77380661294714143680905388),(1949,1035925232349929606),(1950,8449437547608159789189),(1951,29319919527921814218211350),(1952,4612122917624860639254),(1953,1024121),(1954,12617964804669589348377),(1956,136905774579814),(1960,10330613566177009647636),(1961,103670074941846170930438166),(1963,9445881516150320775343),(1965,7932955736241568268438),(1967,1108018014988288207),(1968,1148545463832297679),(1972,9445881516150522241214),(1973,1148557009375502556),(1975,3579082729299630088217),(1976,9445881514501254660255),(1977,9445881516149314142367),(1978,9335178530960543547549),(1981,45943830283361617287807000),(1982,9335174032860353724600),(1983,19647332235249081641074710),(1986,14093884498192558989367),(1987,96725429056282854917668884),(1988,9335137996365948010660),(1989,9408970018003512787175),(1991,115465033918148489311936534),(1992,11363757332347545362452),(1997,9445881516149313994911),(2002,77380144857966262831538351),(2003,138554573168781),(2004,1040457421158785193),(2006,11806488200064943972400),(2007,1153061706366836926),(2008,8302016734450324963473),(2009,11437553318590417379350),(2010,62871706577752443885592712),(2011,72845344589573134576918664),(2014,77379554490089513927573649),(2015,9445881516150992003248),(2017,1860038328989663302),(2019,9408875428115404546150),(2020,13134545706772720951337),(2021,98967322140813),(2022,9408663734191356371094),(2023,96718677692073663508422681),(2024,84627611588889214233673734),(2025,119860996194508),(2026,77077913146324987896111249),(2027,99516071190662),(2028,8301958157414907936913),(2031,2150158270771006118245676664365097),(2033,8523251547150365376678),(2035,15053034108739421585474),(2036,1031424932129742981),(2037,9408924972660920205478),(2039,10330469431197724491796),(2042,11363716799951167463444),(2043,711647912471830561),(2044,1396180210076278806),(2045,9335137998564367016093),(2046,981897982155882520),(2047,959366236768223379),(2051,6789122479188201341073),(2052,131957436235919),(2053,1468229559052197894),(2055,12986944727638752878617),(2056,4686017978110256078873),(2060,1540340480276619286),(2064,1040432131384615062),(2065,70124486754712069675851909),(2067,1000352269719158940293994381341),(2069,1139543212245655728),(2072,106115691372716),(2074,12618144970096973111318),(2075,9150233644879728287753),(2076,1148557009375518910),(2078,1130524467044843668),(2079,1130507972356915350),(2085,75564874335441879613825181),(2087,9224493560170953719986),(2090,8117526774614909689990),(2091,9408965504507206557855),(2093,77380144799411770892746909),(2095,1720444884026613847),(2097,1013429776952729733),(2098,1022438075987951764),(2099,10330469432297236119560),(2100,10330568530181138620424),(2101,1585320401457225760),(2102,70124486763723117422510215),(2104,8276094660117651752209828521984032),(2105,8486529194685113376822),(2110,1022632168259496368033604354070),(2113,571983915231563073497886507032),(2114,63477573957288180182837350397078986774),(2116,954848886466486293),(2118,9076622342514455814294),(2119,846777347407683748),(2120,119687567288493311217205314),(2121,132506520756388),(2122,9408965508355497320620),(2124,1022421581635739802),(2125,11437373172956055117849),(2126,15089828501747556081668),(2127,945862964699494161091715145790),(2128,1148550411634647206),(2129,9076653868811761819798),(2131,32040297760945562395926534),(2132,1112492474403037317),(2133,11437445230550093045801),(2134,76473745654668521815572648),(2135,609136019573626447386241253544),(2138,9445881521099197178046),(2139,15237433991081509568537),(2140,103367843486942513972305945),(2143,15089914069593136472110),(2145,119688342114800850189107244),(2146,8121016361),(2147,2040048),(2148,11806353092076257017881),(2149,1112492474403037348),(2150,21104030009139818081447655068085469228),(2153,38388006882169101775986713),(2154,11363649245956354228265),(2157,11363757363134139375652),(2158,2150098845719447346883892655210500),(2161,14905541226988472623148),(2163,440756830163169145189180882972),(2165,9408924968811890991249),(2167,114852565098911131977089069),(2169,1648386740299874367),(2170,119687567144357779625852969),(2171,14020088509751603241019),(2174,55617340012335922936791142),(2175,11363487112520337170452),(2176,11363649248705133256724),(2177,114852565098911131977130029),(2178,7010591510957722427527),(2180,1139511323186667673),(2181,633902378359595188227398795423),(2184,115461676867485035196833886),(2186,1148550411634393254),(2189,1040432129908023431),(2190,1720444882952626235),(2192,9408695262138332397718),(2193,9408663734191759081622),(2194,1139543212245418148),(2198,7121289988698641997972),(2199,1035923583082487951),(2201,9445881521099398504638),(2202,9445881521098123124919),(2203,9335183037310225391812),(2205,1085497268072390852),(2206,16643981408),(2207,98530332310453589293457414),(2209,14905446628856175190060),(2210,1135026966690889852),(2212,9408924972108949561510),(2213,72846230123373860933148820),(2215,1085493417432424617),(2216,9445881516150320652447),(2217,77078356138423477673042079),(2218,107598678076772488547999780),(2219,140200551743647),(2221,77077913330979720920457388),(2222,14020088505352482988085),(2224,14905446628856040955950),(2226,67103463518288104782012566),(2227,5756032705080064180249),(2229,107598678058758090038738980),(2230,1085468676608802961),(2232,5608458752490387791896),(2234,10330320810210796642311),(2235,132503634845865),(2237,1031427681043259561),(2238,105015642783903),(2239,633902378359595182179548192902),(2243,981897982155915292),(2244,6678405983748827086872),(2245,77380587377136758250930350),(2247,8264965591174996852832),(2248,132506654990502),(2252,76473450434699699634307231),(2253,1031430429688012936),(2255,6789226074075533926550),(2257,1012738318503120918144163717124),(2258,549700692219197856098387468438),(2259,77380587593330983257538729),(2264,9150409306713055330424),(2266,77380661434362018496241847),(2267,76775866172376166591283348),(2268,9076667382909313130665),(2269,1121528813467394217),(2271,428359293447726618612752400430),(2272,1824030971037630470),(2274,74357830281905344559308966),(2275,9150598491985956544632),(2276,9150598490336890331256),(2277,72846340749790159054110855),(2278,10330568524683647590420),(2279,9150598493085333971064),(2282,9408956492908697215096),(2283,9150337241971252297848),(2285,2576128490155799620174094575067180),(2288,255044968012293734397450125334),(2290,74962182511230070920511590),(2291,77078171670992086292332664),(2292,9408965512752537133215),(2293,631422266376491898638158921885),(2294,74960153085638142573183096),(2297,11363649242107861958661),(2302,74959267587872811111186552),(2303,1112516666678870180),(2305,74356280539203979342659716),(2306,1035927981732978822),(2307,1396207697397170198),(2308,28317999314527931696611639795903146108757618139158),(2310,8523220018653901873302),(2312,10330568530181138620436),(2313,8523413676736950698153),(2314,262474421489161483201370275844),(2317,172881056005580874663032708443925809012742),(2318,314470018906806646047871598609),(2320,596757225156310956348273844374),(2321,5192923331154859071525899773665367),(2333,9445881522749001294014),(2334,10330613552982870097937),(2336,1387212592636002324),(2342,1391626030229389320),(2344,851279296895164548),(2348,1044961022799421573),(2351,8412724196295184293984),(2355,8412471985919958523928),(2359,9150454360302924267574),(2360,9150296695277598482455),(2366,9408979020801432281245),(2370,72845455265533977341075592),(2371,41210530509533317509903960959219826808),(2374,77380144848956864553672879),(2375,9445872508950931685533),(2376,633902378470284639525328380024),(2377,633900564638779330363789836456),(2378,8264843959344669401113),(2379,71335183677961894102442152),(2380,1139540462795194525),(2381,63473212966837899587181743815665393708),(2384,60147527905544420282515464),(2388,12986944728737727643665),(2393,2150158270771006118239079124811820),(2398,631416521838774196876183052438),(2399,9445818460806728515759),(2400,8560226112736332939399),(2401,614073573708567749238702841976),(2403,1139540463332327612),(2407,702645111263600673),(2410,42540468493656437207782447438632296568),(2414,240188780588150954005828599833),(2416,8412471989218493407262),(2427,8486529178192438960152),(2429,65894058146376852752597022),(2430,124809201172684),(2436,16711942240),(2439,15033368672),(2440,96717939678192776861974537),(2445,9445818464106941120657),(2454,66498779238544706290983045),(2455,3763563672035219521540),(2457,67103020796430335752716433),(2460,127008962683044),(2463,10201333784),(2466,1153058409308151977)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2728372 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11424a7c5f72199 0xd62228c8b111c2 0x2604435891f1702 0x2e063d08a09130a) (w 0x24ae4dc91611255 0x484a3fac6d50fe9 0x1a0c1d586ed0eaa 0x9a45318f2c8ddb)) (q (w 0xd2456b8e3f085e 0x85406a89e5066a 0x298e3d38d2684d3 0x27ac51b859b10d9) (w 0x34c09a80d713f6 0x1a5c7e7459b8272 0x12a42cd8393085e 0x1f244d2826914c6))) (q (q (w 0x37644228031167e 0x1d343e1869b0d3a 0x1e844ff87270f4e 0x1b5434186b70dda) (w 0x9a606a89e503e2 0x1adc06a86ed2525 0x3a2cdc6d50d06 0x12f425446979876)) (q (w 0x1c4c38882b10d2e 0x1ccc73287a70b36 0x350436a86830d6e 0x166e13486d50d06) (w 0x16245a88a091541 0x1f7c775879712de 0x2415887c90b1a 0x2b543828713167e)))) (q (q (q (w 0x1e9c2cd8f2713ce 0x1ccc73289ff0e4e 0x1b5434186b70dda 0x4a4a2cdc0d513ca) (w 0x166c1a382b10e26 0x1adc3768e6504d2 0x9a606a86d50d06 0x1a6c34e859f1229)) (q (w 0x261c38285f103ea 0x267c5368eeb0fd6 0x25fc51b88f3165a 0x282431789a1130a) (w 0x268c4e087c9134a 0xfc43d0847b0b9e 0x17544d7459b93ca 0x9a4077859b0b3f))) (q (q (w 0x1b5435b87270dda 0x3543fa868313fe 0x9a6391850a81df 0x142e3348a6f1261) (w 0x2af2077c0ef218d 0x16e406a80ef0426 0x166e16a8aad0b9e 0x3bc2cd8c332159)) (q (w 0x2da2077c2d501aa 0x3be07782d5158a 0x431a2cdc64f22c9 0x1de477540ef81de) (w 0x1ade4648eea8b73 0x323a2f1c5e3209d 0xb2414b40ef81de 0x31ec2d742c5858a))))) (q (q (q (q (w 0x1c8e227846c8ddb 0xd6a3e1c3f51175 0x1e843bf87770d6e 0x16e41ad46b787e2) (w 0x1ddc51b88de8b73 0x222477c801502a2 0x24bc592844f1272 0x35fa3efc1f10cd2)) (q (w 0x32ec1b747f588e2 0x117622e8d7e908b 0x1832436c44d14e1 0x5d40ca4915998e) (w 0x184c30180089347 0x26963cf8aa48c07 0x27fc398878b2169 0x27fe65d819e93cf))) (q (q (w 0x2d92294cdf70a51 0x360c38d8669166a 0x2d443e4862f1412 0x298e4bb893512de) (w 0x3f4a56ad34505a9 0x2ac2304c6090c3a 0xf642e585bf0dfe 0x431c78c83ad0db6)) (q (w 0x25fc5f143ad85aa 0x132c42f461d9262 0xc6c45c8bc901da 0x2fbc59690db06ae) (w 0x387c59a85f30c3a 0x7c45428c4d16f6 0x18bc3e487a107e2 0xc6e25289e5043a)))) (q (q (q (w 0x301c3bf84f90a51 0x18745f790db21aa 0x2e045bd8b350df2 0x17cc70f821d0636) (w 0x1f241f881f1189a 0xc6e31789e50f42 0x2dac18d85cb1549 0x2bbc07786a50f6e)) (q (w 0x3c641d383ad029a 0x1b6c64782d507b2 0x2b54417431ba18e 0x307218dcc930636) (w 0x323c36d831b09c6 0xc6e16a90c71e32 0x29921d3c2e7180d 0x172c863831b1092))) (q (q (w 0x12962e7859e875b 0x28dc3b88ef91541 0x44c66d85fb03d6 0x2ac43e483ad191e) (w 0x431c18d883b0b96 0x10bc66d8c5a8997 0x7ac2fd84cb161a 0x1f241d68c8f0f4e)) (q (w 0xb541d085cb1562 0x132e863831b1076 0x138e4e781031b79 0xd0442485931ad2) (w 0xc6c2df87a70996 0xb541d085cb218e 0x35fc271884489f3 0x273c1a083a1028e)))))) (q (q (q (q (q (w 0xec078814e8a53 0x2374853887d0002 0x247c22785af0a72 0x2ec4116898110fe) (w 0x14a4217838b1622 0x18bc0f88b351e82 0x167c5548a79154a 0x132c27c81131542)) (q (w 0x16fc2e58ab10f92 0x1b6c07786a5069e 0xc6c41d82d5191e 0x2c42000c3ad218e) (w 0x18bc01dcfcf17fe 0x217c27b8b5c81e3 0x2642116c0ed01ca 0x8b40ab8dd3006e))) (q (q (w 0x438c7038e251b5e 0x2fbc078843f086a 0x313488185f30c3a 0x18bc0f88b3514c6) (w 0x167c5548a79154a 0xfc44d287c91542 0x3bc35285bf1562 0x431c18d883b191e)) (q (w 0x172c00089e5075a 0x431c18d88331926 0x154c33986568003 0xd1407c8372806f) (w 0x3c631383be81df 0x20a2116c93510b1 0xad45ae431b9f16 0x23a41ac8de9090a)))) (q (q (q (w 0x2c9c5f78b2d110e 0x3940f888d311b2 0xeb63d083f101da 0x22ec7758fe70fd5) (w 0x2cb45928de9147a 0x220443f82b50c5a 0x5545698cbd163a 0xdf44528039008a)) (q (w 0x309421b8431075a 0xddc25083f10f42 0x39419b81f10242 0x307457d43ad81da) (w 0x3094265c42f077f 0x2da41d681f10dc6 0x1a9400082731926 0x13e60a4834f085a))) (q (q (w 0xc6a294ca1d2135 0xc6e3d3873d0caa 0x10b400084cb0a51 0x672265c149069e) (w 0x1864049819f035e 0x195474e8afa835f 0xefc8ab81af228a 0x14e428b41af824e)) (q (w 0x18c44af8f1b0c72 0x24d40d789f91632 0x11f484d88d918ca 0x128427c83df0996) (w 0x2bd407086e306ee 0x2da41d689dd1562 0x1a9400082731926 0x5241a7842d01d6))))) (q (q (q (q (w 0x144c0939144835f 0x189c5ac890313ba 0x11458d8f450c5a 0x22c418d88a10a3a) (w 0x2bd455889f92286 0x9cc1bb84a10d4a 0xd3c21681f10dc6 0x2c944408bef0292)) (q (w 0x10bc19b837d1466 0x2c9c84d8431086e 0x40908f5110fe 0xc6c1f88f908637) (w 0x221c5f788f11f0e 0x4840d78f511102 0x2da40f88c930002 0x1fb415c8484835f))) (q (q (w 0x22044438b2d11e2 0x3c5c863431b87ea 0x373a1d6c9e5076e 0x6bc1d643bf8862) (w 0x3c5c22641af9926 0x6be64981af0776 0x72a1d6c231101d 0x406468a41cb81b6)) (q (w 0x132e21c8f7e8777 0xdfa27cc5cf1545 0xddc250837b0e96 0x9d619b827486f7) (w 0xa841808b9f0e15 0x1514481895512a2 0x3e1440685d90a42 0x26146368de91dd6)))) (q (q (q (w 0x12843e4827512f2 0x1e841f8833706ee 0x12841fd8b4484eb 0x14761ac82a186ee) (w 0x4a5a268c4d11b25 0x10ec13a42c7858e 0x148667f898e84eb 0x9d2294c7c91bd5)) (q (w 0x11d40e342758fc6 0x32ec51744758142 0x1f6c0b490571b86 0x6540458dc28a8b) (w 0x48476545cf88ea 0x187600484ac8bb3 0x20f232bc43b04e1 0x195440f4673844e))) (q (q (w 0x1bfe0f189d88dc7 0x195e09081f10cad 0x1482385c11920cd 0x32fa290c6d50d06) (w 0x279c64946d591aa 0x1d2e000842f0876 0x3cfa30ec00d0c39 0x542406c6270bea)) (q (w 0x3714550482f82f6 0x172c55885bf107b 0xedc78b88cf1926 0x279457780010f4e) (w 0xbfc98d4845991e 0x189408a92dd1326 0x30744198e9d085e 0x12846e28c930e62))))))) (q (q (q (q (q (q (w 0x2bbc0008c8f06ee 0x16fc5508aa90db6 0x189417f92dc9093 0x43988e9d12e2) (w 0x21f636d8c8f15de 0x17c426383df1d15 0x324c3398aab1b3e 0x2e444c9857d10fa)) (q (w 0x212455885c30e96 0x28642df8aa10242 0x323c0f880010f4e 0x431c42286db15de) (w 0x172c3db820116d6 0x1b6e73986688ce7 0x19cc1a7842d0299 0x18323a5caef0292))) (q (q (w 0xd2c34b4845a49a 0x1f2436a8fb28697 0x1a3438380188d2f 0xdf447b82790d1e) (w 0x18c593894110a6 0x211446288cb00be 0xcdc1bb84a10c1a 0x3bca13cc21d0f42)) (q (w 0x8045b5460d8bee 0x1a4438491430d1f 0xa8447b860d0962 0x31e41be885f10a6) (w 0x2c9c4a089792136 0x1edc46288cb10d6 0x1e8419b83770942 0x2aa42e88aa3043a)))) (q (q (q (w 0x9e407687770b96 0x534090877b0b0a 0x19cc000874b11ae 0xfc4347427995de) (w 0xcdc3db827906b2 0x8743a588d70f42 0x2ab213cc0010ce6 0x18943178c931d3a)) (q (w 0x2a8c33983371916 0x53409085d10b96 0x12c613c800115de 0x2c942d6932f0b55) (w 0x9241508cab118a 0x3b403188448493 0x2a140f8868e8543 0x9e425882a10492))) (q (q (w 0x5345518aa90242 0x419b86a50f6e 0x1e842e585d115de 0x926339874b11ae) (w 0x28640d78dc50d1d 0x1edc124814d1546 0x172c2e88aef0002 0xeea124c74b11ae)) (q (w 0x236c48f837d0486 0x18bc50489851302 0x286479981af0e4e 0x19cc19b8aa3154a) (w 0x1d2c46b85cb0ba2 0x457781210492 0x6be2df85cb1542 0x2dac065832113d5))))) (q (q (q (q (w 0x3d444c981cd03b2 0x2364443828702a2 0x2b6c121804f06fa 0x13842768d151d82) (w 0xddc3d387b709d2 0x9cc3708673066e 0x2bbc0a68121035e 0x273c2e88aa30002)) (q (w 0x9242e58aa50d06 0x54451e866284f3 0x2f3c4438979098e 0x23344358ec1164a) (w 0x8f41ae8005118a 0x263c38282cd042a 0xddc3d382791e4e 0x1e843708337069e))) (q (q (w 0x9cc339874b11ae 0x2bbc0a68121035e 0x1a0c2e88aa30002 0x9e612485cb154a) (w 0x324c0fa873f2579 0x16bc85c89eb0c4a 0x2bbc0a681211642 0x2a8c79989cf0002)) (q (w 0x9242e58aa50ba2 0x21ac28e837c8543 0xc863d0833711b6 0x1cfc8ab8c850395) (w 0x27ac3128c931676 0x2c842d790b90542 0x140a28ec1098e 0xddc3d3823d000e)))) (q (q (q (w 0x16fc370834f0292 0x17445518f3304e6 0x24941248aa50d06 0x39407682150642) (w 0x4842e58aa904f2 0x1d2c46b81af029a 0x516000867315de 0x36c1a685e30339)) (q (w 0x3a5476087db0016 0x3c9c77484b509c2 0xaac16682c91926 0xc844c281451412) (w 0xddc3d382151f96 0x235c2df86e1069e 0x4840d782730e96 0x273c5548001029a))) (q (q (w 0x2a8c79987270d06 0x9242e58aa50ba2 0x9e407680e501c2 0x31a06dcaef0ce6) (w 0x11641348fa7058e 0xa1c50489931926 0x236446d8887130a 0x3b04121804f06fa)) (q (w 0x13a427084ed1a2a 0x36c4c785210d3a 0x2a9479986830e4e 0x9cc0a681211546) (w 0xd3c1bb87a7035e 0x2bbc0008673066e 0x235c2e585d10dc2 0x2a8a06dc2490e96)))))) (q (q (q (q (q (w 0x3ac2e585d109be 0x36c5ab88cd110e 0x19cc3a588d7066e 0x16fc5508aef0002) (w 0x33147c840018b96 0xff44e540db82a2 0xaf43f4414581d6 0x27920d7c7a107f6)) (q (w 0x10ec51641cb876e 0x9a60f191668493 0x9e65928b5118c1 0x67a150c43110b9) (w 0x28405187451312 0xbc012802b019a 0x3b7a012c08903ea 0x10444f2402b8ad6))) (q (q (w 0xaf61e987e0805f 0x2eea163c0b31449 0xb36317812103ca 0x286c190cf431aed) (w 0x8141958fb4869b 0xeee51889e4876f 0x38421e9cda513c9 0x195499944119d52)) (q (w 0x289c76b834c88b3 0x1c9c65342c7858e 0x12c668987f0869b 0x2792274c5cb144d) (w 0x3e94410451d820e 0x1e8442d45218e72 0xce416d8cd88bc7 0x17cc7e784850efe)))) (q (q (q (w 0x2c94478835b1f0e 0x21fc4438bef0bc6 0x7c43d083f11102 0x183666b89e48673) (w 0x220419c85f70bc5 0xd161a289e48cc7 0xce60f8833902ad 0xb6c7c392b306b5)) (q (w 0x3132339c481090a 0x1f7a36ac7cb0be6 0x3dbc3768771099a 0x2cba370c63103be) (w 0x3dca3a2c7070abe 0x304c4f2474b9066 0x41e08389fe8f4f 0x105a3efc4731b7d))) (q (q (w 0x159c55944179086 0x2fac4f28bd7051a 0x102c41a428d9086 0x210481591771d26) (w 0x102e2d285490ede 0x23ec205828d14c9 0x1f0466186cb155a 0x2ab2205c5a5154e)) (q (w 0x2ab20d4c76f0352 0x84c2098e8717e2 0x6a2209c1490816 0x236c63289851252) (w 0x10ec3de8ff911b2 0x4842d2841314ca 0xec44f241a98816 0x102e82d8fd28763))))) (q (q (q (q (w 0x273c271809d10a9 0x159e2ba8fb08827 0x279220dc41b13c9 0x8a44f24235846a) (w 0xdb61b689e48453 0x27921b8c37113c9 0x2c344f247e19616 0xdbe1b789e4906b)) (q (w 0x27921d0c3a113c9 0x4044f2440f881e 0xdce1b989e48203 0x27921bac37513c9) (w 0x2c3c4f2484596aa 0x42e1a7810a9093 0x2792081c10313c9 0x3cc4f240f581ea))) (q (q (w 0x3e607c89e481e7 0x279207fc0ff13c9 0xda44f241098212 0xebe1d789e486d3) (w 0x27921dac3b513c9 0xe744f2422f845e 0xe7e1cf89e4873b 0x10aa1a0c34113c9)) (q (w 0xd0c4f2442b869e 0x102620489e48687 0x2792118c23113c9 0x8ec4f24237846e) (w 0xf161a783c48477 0xef21e0c34f0781 0xd3c11e43bd869e 0x9061a78240847b)))) (q (q (q (w 0x1092213c34f084d 0xd944f24425869e 0xdae1b589e486cb 0x279220fc41f13c9) (w 0x2fe44f2441d883a 0x216e65689e490a7 0x279242eccd113c9 0x32ec4f2487d98be)) (q (w 0x233e65989e4914b 0x27921ecc3d913c9 0x353c4f248d599fa 0x23de6c889e491bb) (w 0x27924a8cd0d13c9 0x31244f24971999a 0x279e6c289e4931f 0x27924ffcd7913c9))) (q (q (w 0x356c4f24a1d9ae6 0x28be6ae89e4944b 0x2792518c34f1b39 0x34944f24137826e) (w 0x26b64d689e494c7 0x2792542cde313c9 0x399c4f24aab9c32 0x2b5e6fc89e495ab)) (q (w 0x279256dce0513c9 0x3b544f24b0b970e 0x2c3e75789e4961b 0x27922d8c5b113c9) (w 0x11dc4f24147828e 0x2cee6d889e488ef 0x27925a2ceb313c9 0x31144f24b559a66)))))))) (q (q (q (q (q (q (q (w 0x2d6679e89e496af 0x27925b2cfd713c9 0x3ffc4f24b69a046 0x2e461a78dfa970f) (w 0x2792548ca9113c9 0x3f544f24b9f98a6 0x2eee82a89e49757 0x2792147c28f13c9)) (q (w 0x3bfc4f245eb8bd6 0x2f0e84789e4977b 0x27925e7d0cb13c9 0x42344f24bd1a152) (w 0x2f8e7f489e497bf 0x27925fcd0a313c9 0x44244f24bff9af6 0x305660a89e49827))) (q (q (w 0x279260ed1b713c9 0x456c4f24c299b02 0x30ce8a989e4985b 0x279261dd1b913c9) (w 0x46244f24c45a336 0x314e81089e49893 0x279262ecfa913c9 0x370c4f24c5fa296)) (q (w 0x2f4e5e989e498c3 0x2792636d17b13c9 0x277c4f24bd997b2 0x2ee65dc89e493bf) (w 0x27925ebcbd713c9 0x3a7c4f240fb81f6 0x1a6634c89e498f3 0x279263dd2d513c9)))) (q (q (q (w 0x49644f2495392a6 0x2c8e59189e49917 0x2792216c34f0859 0x37244f246218c42) (w 0x129e25389e4993b 0x2792655cf1513c9 0x248c4f2407b80f6 0xab615689e49247)) (q (w 0x136a109c34f0425 0x44b44f244db869e 0x292e52589e4995b 0x27925b3c34f16cd) (w 0xd3c9284a399472 0x28fe51f89e49967 0x3f2a5eacbd513c9 0x291c4f24cbb869e))) (q (q (w 0x14be29789e4948f 0x27922c9c59313c9 0x3c4c4f243838706 0x83e10789e4997f) (w 0x23922ccc59913c9 0x3544f2434f869e 0x23966aa89e481ab 0x2792662cd4d13c9)) (q (w 0x355c4f24c219842 0x2ce659c89e4998f 0x27922d3c5a713c9 0x2efc4f241298252) (w 0x14c629889e4977f 0x2792639cc7313c9 0x203c4f247bf8f7e 0x3be07789e4901f))))) (q (q (q (q (w 0x2792549ca9313c9 0x1cbc4f2495792ae 0x138e27189e48e5f 0x2792507ca0f13c9) (w 0x2044f243ad875a 0x1b4e36989e48103 0x27922a2c54513c9 0x41c4f245cf8b9e)) (q (w 0x104e20989e4820f 0x27965578001154d 0x1b5a3fec7fd1571 0x44dc6a946d78d06) (w 0x2497d4ccd8dce 0x34646304cd1801a 0x1d40624cd7914a 0x336e5ec84a699b3))) (q (q (w 0x33f61a1840906e5 0x1f0a34fca2f0d3d 0x11d445247c387ca 0x14944e645cf8b9e) (w 0x238c14b45258bc2 0x8c412e8c6d220a 0x48f2517c6eb073a 0x23cc44489b901be)) (q (w 0x78c3348b9d1272 0x36bc8ed40df8616 0xfcc0be8a1f1ce2 0x5f62fc85f503c6) (w 0x23b45928cef0e45 0x1d04871472391d2 0x240c48587231356 0x17e42fa862f03d6)))) (q (q (q (w 0x326c6e88a9c99ff 0x10d48718cb509ee 0x26ac3a089b90cb2 0x7ac67f8e251b5e) (w 0x41ac7174cff8c5e 0x36bc5a889390c52 0x26e43a0887f1112 0x34360718a9c9a17)) (q (w 0x10bc53d903915cd 0xf7c4e389ab1bfa 0x2be47b58b8515ba 0x17c42fa8a9515e2) (w 0x2bfc334866d20d6 0x302449c8b011d4e 0x11b443f88891a16 0x343454a8af10e46))) (q (q (w 0x31e458c8a5a8e47 0x3c2c3b88f6e98f3 0x46c63c8aff07ee 0x28da63cc1e31446) (w 0x32d2685c7710eee 0xc0443982c105ca 0x1c8c3a088630cb2 0x2fe45138b9d18e2)) (q (w 0x222447981e315e2 0x2cb43f68939112a 0x16ac08983f71262 0x1ebc753892f164a) (w 0x342c6a28a5b08e6 0xb9407585e285cb 0xb961fb8ea71262 0x30cc56a8f9b1031)))))) (q (q (q (q (q (w 0x38244448a5b06c6 0x20b433491d51272 0xb9457f8aaf1a12 0xd8e0f18c7913ee) (w 0x44c8d88f8f13ed 0x16e244acb51164a 0x16e63d08bef165a 0x2ac20fcc1f920b5)) (q (w 0x2a847a18c798352 0x380484285ae9a2b 0x24b268ccb51164a 0xb1446e4d1d82ca) (w 0x4ec8be8ce51902 0xe7462984a7026a 0x192c20542c584be 0x352a205c83717f6))) (q (q (w 0xa3455642b98572 0x6a44d785d5155e 0x8045598a4f155e 0x2a845568bd7140e) (w 0x2e9c5f88e868353 0x281e3678d46851b 0x52c64d906b1215 0x1e241b8414b81da)) (q (w 0x268e4d1819e8f13 0x1a6a432c86502a1 0x2fc625a87110dd2 0x13ee193883909f5) (w 0x314e19b83ef1efd 0x1a8a640cb131361 0x125a377c6ef0462 0x2af2672c839062e)))) (q (q (q (w 0x1edc36788710ffa 0xd141b747fd9436 0x349636e820290e3 0x2f5c693cf431581) (w 0x2f5e5338beb157a 0x34ce41c8e290ed1 0x27b449c88891481 0x2aec0f7864f0cda)) (q (w 0x156c2be856f132a 0x38c24f6cfaf0c4a 0x20944f68ab50ae6 0x1ff63fe87c093db) (w 0x294441c89ed08ca 0x1ff24f6ca1b1362 0x27b46994a41862e 0x1ce43fe49ed9482))) (q (q (w 0x2af45338bd713da 0x2fac5de47fd9626 0x27b63d784610e62 0x1e6450d8d1b1571) (w 0x3c0c520cac11a4a 0x27b63d7846113da 0xaa439c80af1481 0x299c55e883913da)) (q (w 0x2fac61d49ed8ffa 0x1ff43d789ed09f6 0x2afa27dcabd14ce 0x2af453384fb0166) (w 0xff42fd85e28167 0x4bf438784be89f7 0x1ebc58044bf8c46 0x136c30047fd94b6))))) (q (q (q (q (w 0x17341d190311ade 0xc9c25c914f0dd2 0x12b42b18ce68c03 0x12e42c5861d1722) (w 0x3d0c1c049ed8dd2 0x18bc75543818f82 0x26f40328cd49483 0x2b3c4cd8a2703ca)) (q (w 0x3372533c9db137a 0x26fa24fc1cd093e 0x431450d4ab59e86 0x2aee1c0801f0c22) (w 0x1c3c1c04bd78b6e 0x12e45eb913b1877 0x33765f5823099ab 0xd5c53780e116dd))) (q (q (w 0x339e6d389be96df 0x12fe30d8605097d 0x7c4d881ef1329 0x2fac377499599ce) (w 0x346e25c870f19cf 0x2fac7ab87590ddd 0x455c2f7816f0562 0x18c458189f90fb6)) (q (w 0x346c56091450c5e 0x19bc33685f10c4a 0x453c2b1856f0ab6 0x3d0c4ca84b919aa) (w 0x17be2e685b70afa 0x26fc14c8121240d 0x44943ae8a5d1582 0x8c4377839d0ee6)))) (q (q (q (w 0x24e446d8beb0f7a 0x1ba42e684b90bde 0x3d0c2db8cd509de 0x34ce355887e9a4b) (w 0x473452e8a2f0e5d 0x317c0708c5913f2 0x17bc49c888917d6 0x156c25c8ac1137e)) (q (w 0x15f47a1899519aa 0x346c69285cd0b6e 0x162430e45ef99aa 0x1dbc5c649958b16) (w 0x26542f78b8d8b6e 0x17be2e2856f0ac6 0x317e30380f71e0d 0x2e3266ac12101b5))) (q (q (w 0x1c49604b8d8b8a 0x2e92692c5071a37 0xe4269cc3271072 0x189473e44938926) (w 0x36fc3a68ce89a83 0x12c024839899d3 0x2a41584d4b89e6 0x1cdc32a85591236)) (q (w 0x78602a81e09a9b 0x353e38982370d45 0x354638785b71a4d 0x2ba42a4853114e9) (w 0x3d0c4df8beb18ba 0x12e43878c3b1aa2 0x30ee5c685b70b9a 0x42dc85c8dad0985))))))) (q (q (q (q (q (q (w 0x2d44592862f0242 0x12e461d8ce68987 0x286c8628ab898bb 0x43147a18ae89573) (w 0x28842a48a1299cf 0xb1e00f8ce7058e 0x26fa509c51d20c9 0x2ae400f82c713c6)) (q (w 0x12e461d913b18ba 0xb1e5c685b70b9a 0x20a24f1c01f0701 0x12fa3a6d10b0e9a) (w 0x20b47b587610aa6 0x12e43878d091796 0x39ba25fc5c50dd2 0x12fc69345538f0a))) (q (q (w 0x16dc1638ac30bde 0x154a4f1c9e31443 0x3d0c4fc4ab98caa 0x2e1c1e890649797) (w 0x141c5f580f901de 0x20e40a184f300f2 0x154c41086550132 0x453c1bb85b70b9a)) (q (w 0x1e2c3c28a21003e 0x17bc4f18d1b0d06 0x50e39b84b90dd2 0x13cc1498beb0759) (w 0x206c04c8fbf17ce 0x1ba42f78d1b0b6e 0x2aa149c4b913c6 0x346c278855905ee)))) (q (q (q (w 0x139c14984b90dd2 0x453c8ab87370bde 0x45fa055c4b913c6 0x2ac27982990eb6) (w 0x16dc68d814308b6 0x1e144f183770bde 0x12e435186830f16 0x176462140ab8dd2)) (q (w 0x3842f890648287 0xa4e0ec815112ce 0x50c0428bcb156a 0xbde00f842f22ae) (w 0x288400f85cd1569 0x54469987c0875b 0x2c6473e8a7488b7 0x38483285f10bc2))) (q (q (w 0x7647a18ae908b6 0x50c341801f075a 0x278c8a782f719d2 0x12e435187850f16) (w 0x424c05592fd0dd2 0x288431885cd0b6e 0x4bf46748bcb171a 0x1ba484986a30156)) (q (w 0xbdc3c58785003e 0x2e344f1914f1442 0x337425c85cd0b6e 0x7c1638ae513c6) (w 0x16244f640ab9442 0x1ba466e8c388287 0x33ca055c0ab13c6 0x179c6418bcd084e))))) (q (q (q (q (w 0x2ff43ed86070bc2 0x2e2c1a68b32858f 0x3d0c52e42f78f92 0x21348188492869b) (w 0x1d843c287931e76 0xd321d6c69b0eca 0x2ac2db8a51003e 0x3545488aba8157)) (q (w 0x2fac2ce85b70156 0x181c8f492fc869b 0x116e3c58c610c32 0x1cdc33486250aa5) (w 0xf740b786228927 0xac47198c6117e2 0x30b48a887830f0a 0x1ba46a785c51cfa))) (q (q (w 0x125a0b7c8390972 0x154a1eec3690ea2 0x13c604c84e78e6e 0x13722ecc1e11a95) (w 0x5f467f44f189e2 0x29d44ce89dd02fb 0x26fc5608af51452 0x1c9c0ee8f430db6)) (q (w 0x25410685591682 0x27ec088806b008e 0x2ff48be84f3167e 0x17642698a15085e) (w 0x162c4ca870f095a 0x1a6c5f88c8b0f0e 0x41947838f111522 0x17bc2e285cb0b9a)))) (q (q (q (w 0x1ba46a7834d171a 0x2fac1a0818d0972 0xe02023c5b70156 0x4465f580ab145e) (w 0x2c0c3d78bfd0bb1 0x29d408889f92022 0x17344df8ac10e5e 0x1ba46a785ef0b6e)) (q (w 0x2fac1a0818d0972 0x4b1a055c0470156 0x1c3c892869b06d6 0x2fac1a686e90972) (w 0x427c59f4047808e 0x4462178bfd22fa 0x11e0238f430155 0x17dc444891f1469))) (q (q (w 0x14a44c289810bb6 0x27dc4fd8b111b12 0x40c48be8b0116d6 0x2dc42ec842f17fa) (w 0x353c2e28acf15e2 0x4ce457384b923fe 0x172c2db8047157e 0x2ae3748c390f26)) (q (w 0x27dc519887f0525 0x4846e28b0122ae 0x27ec61841dd885e 0x29cc58b8b631602) (w 0x1714567842f03ba 0x48425c86e91a9e 0x16dc2e58abf14b6 0x3112149c04716e2)))))) (q (q (q (q (q (w 0x350485b434d80e2 0xa1c202887f1602 0x32c1028d608703 0x1ac2798051018e) (w 0x92c1c0899b0656 0x2b3c5b8834d144e 0x353c2db8abf0b8a 0x1ba425c86a323fe)) (q (w 0x296c002933915ce 0x2962028c0470b96 0x3d444ed88810bf6 0x203c070851d07be) (w 0x31e35187050d3e 0x2e24202c5fb1179 0x13cc67484c713ee 0xf0c6928071001a))) (q (q (w 0x37140f88b01018e 0x484149805116d6 0x2c00280ab14b6 0x2b3c54a8b710b9a) (w 0x172c0238abf0b8a 0x1a8c84991ff0b6e 0x1ba461c878b0972 0x33a46a689cc80a3)) (q (w 0x1b8458089f709e2 0x2a540908dc503ba 0xeec3c58ae7157e 0x3e454b40ab8f22) (w 0x27da063ca910bd6 0x2e1c49a91b114fa 0x41943f683d112ee 0x2a5c07780f907be)))) (q (q (q (w 0x7763c883bb0fc6 0x37cc5808ce90c45 0xbfc4cd862f13ee 0x29b43348a7d085e) (w 0x23cc49a8481090a 0xf7c3f6897912ee 0x1c084895706e6 0x296c0638a2703ba)) (q (w 0x2dc45b581f10156 0x1f8c6a785b7157e 0x1e2c849933923fe 0xeec35187050f26) (w 0x172c0238acf00a2 0x30e43c884b90b8a 0x46c44e240078dd2 0x239c5428b9f1246))) (q (q (w 0x1c9c16640ab8a5e 0x17846d187691602 0x276c31184870922 0xbc8328371062e) (w 0x2b3c07780f91c66 0x3b7c4cd40c78f26 0x92c3b4838105f6 0x38cc248848f091a)) (q (w 0x4241d78373144e 0x296c0638a971246 0x1441dd80070156 0x17145678b710b9a) (w 0x12e48ff87e31a9e 0x2afc99c8ae72126 0x1e4c2e585b7008e 0x1e3748c390f22))))) (q (q (q (q (w 0x1464ab8ae3012d 0x207c580862f042d 0x3e41ef90650a4a 0x1e2c1dd8a9701de) (w 0xa1c51340978f22 0x29cc49c834d1112 0x2c043178dc50cda 0x48404b82931042)) (q (w 0x16dc55f91ff14b6 0x1d643a7855b0f16 0x2dc44cd81ef0d46 0x17142e58047159e) (w 0x15f42b184ef00a2 0x353c61c8791000e 0x276a04bc4b90dd2 0xac443180e119fa))) (q (q (w 0x2a141318b6b247a 0x10bc0aa81130732 0x23cc4448b511622 0x18bc3368939125e) (w 0x31e5b8806503de 0x289a10bcbfd1041 0x2daa063ca3f018e 0x2c0406380ab03ba)) (q (w 0x266c0288097042e 0x13bc3ae874f0eb2 0x1c2ad857d0ac6 0x1e2c3c987910e0a) (w 0x17348ff8c390d46 0x11c55f85c5159e 0x1ba46a785b70b96 0xf7c78540078972)))) (q (q (q (w 0x29cc0898adb1952 0x276c2f380df170e 0x2a5c07c8c5f20ca 0x2bc454a84b90776) (w 0x1c1188a270476 0x15bc2b189951d1e 0x19b44978b250752 0x156c2be899b03de)) (q (w 0x1714567862f16e2 0x35457385b7157e 0x2392028c0470b96 0x25e1a08bbd04c6) (w 0xc2c14286a904f9 0x3b1c028809716d6 0x24bc4578b510222 0x353c317866d1272))) (q (q (w 0x2b9c10a84b90dd2 0x156c2db8abf01aa 0x1942e28acf03de 0x8c4513857d1336) (w 0x11c5b885cb000e 0x181c50940518f0a 0x42543a98c94812f 0x29cc1b48b548157)) (q (w 0x47541b190650416 0x17ec05586250a4a 0x144580809713b6 0x2b3c5b885cd0f16) (w 0x12e43748d4f0b8a 0x15f42db8abf000e 0x11c74785630ade 0x17ec53340518b96))))))))) (q (q (q (q (q (q (q (q (w 0x2b3c070851d13b6 0xfdc56d8a72812f 0x24c459687ed07be 0x181c4ed866f0157) (w 0x1c1404b8f070be2 0x26540f780510d36 0x15bc2b18e8f1336 0x2dc42e6855b0afa)) (q (w 0x172c02385c5159e 0x1c11884b90dd2 0x18bc0558ba280a3 0x17944ed8a391602) (w 0xa1204bc5f10c0e 0x217c3b8806304f2 0x438c599844f08fa 0x22bc3e4862f18b6))) (q (q (w 0x222427b892f164a 0x1fb41fa81f11272 0x27da055c931165a 0x1f9c46387711ede) (w 0x28e42ec87c7152e 0x4440558b010f5e 0x24c44978b2d16a2 0x85455f8af1152a)) (q (w 0x165c89040c78682 0x45f48d888c718c2 0x29f431789f71602 0x2dac0f880c70cd2) (w 0x167404b862313c2 0x2b3c5b885f10b2a 0x16dc2e58abf0b8a 0x2a5a04bc3410fc6)))) (q (q (q (w 0x279c2ec8369148a 0x2c048be91b10f5e 0x19a453e862f13ee 0x1ba46a785b7157e) (w 0x7c41a0823b0972 0x172c0238acf16e2 0x162c06340df8b8a 0xfdc2ec89db152e)) (q (w 0x2c043f681110f5e 0x24bc0558b2d16a2 0x2a545b880df1262 0x25c1a0821515e2) (w 0x1445f8869b0e0a 0x35457385b7157e 0x1c11d8231144e 0x2b3c25c86e91a9e))) (q (q (w 0x2ae2e285cb008e 0x45f45808d8913ed 0x162c54b85d917fa 0x147478387870b02) (w 0x2dc405585fb13b6 0x25c1a085c5159e 0x1445f8869b0e0a 0x35457385b7157e)) (q (w 0x8ec2e58231144e 0x1ba40238d4f000e 0x2f548eb40978972 0x131c1ef838f09e6) (w 0x3be467b87ed0226 0x2ccc4988771165a 0x7943e4862f1746 0x36543b440ab8bf6))))) (q (q (q (q (w 0x2c043d788391bc2 0x14bc47389db0156 0x1c1404b8a7313c2 0x2dc437484b90d36) (w 0x8ec11885c5159e 0x2afc06a8341000e 0x1442e585b7008e 0x378418b8764812f)) (q (w 0x35429788e7177a 0x3cec3b240ab8682 0x652063cde10722 0x30406b89db017a) (w 0x13cc3a383630106 0x42542788f3b0c4a 0x173425c83ad0eca 0x17145678b710dd2))) (q (q (w 0x1e2c3c285b7157e 0x11c2e58a9716d6 0x1d1c06b90988107 0xbbc79d82b1017b) (w 0x9b405e40c18f0a 0x213440b8739179a 0xd9404180c10ed6 0xeec54b80f9018e)) (q (w 0x11c56785cd0bb2 0x12e46a785c50b96 0xd0406a823b0fc6 0x1a5405587910f16) (w 0x8c402880970f0a 0x3002041c6e9000e 0x21344fb876b05fe 0x20c5fe917d1602)))) (q (q (q (w 0x1a540558b6b03e2 0x2dc402880970f0a 0x16dc55f85c5159e 0x1f8c25c86e91a9e) (w 0x11c2e580070462 0x20e2028b1880a3 0x455c5b589f7187a 0x10bc6288b01162e)) (q (w 0x20a04bca9516e2 0x4754414408383e2 0x1ce45f887870f1a 0x147463090651e0e) (w 0x25c2f885fb13b6 0x2c0425c86e91a9e 0x173404189f71b8a 0x16dc55f805114b6))) (q (q (w 0x2dc454a85c5159e 0x9ba055c0470b96 0x1d6c17e855909a6 0x273463d8f610152) (w 0x25c34d8bf123aa 0x27dc6308739024e 0x1c11885cd0106 0x12e43748d4f152a)) (q (w 0x14452d8dc51602 0x2b3c5b885b7157e 0x2f602385cb0b8a 0x2f43c2845b20c9) (w 0x12e43748d4f0a3a 0x20c4fb8dc51602 0x16dc55f805114b6 0x2dc454a85c5159e)))))) (q (q (q (q (q (w 0x19ba05ec0470b96 0x24e45e487ed0a32 0x222418d8437165a 0x7c40aa8ce11102) (w 0x25344798d028183 0x131c74486b504f6 0x92c060805b09e6 0x1a0c2a98ae70e4e)) (q (w 0xefc5788a950cfe 0x2c0409081f11e82 0x217a060c3f71b8a 0x33b400a82551c5a) (w 0x23cc4448b25204e 0x1c143f6897912de 0x189431680c10d36 0x2f44ed82e507ee))) (q (q (w 0x2c0404189f70156 0x2bc454a81f11b8a 0x289c04b8b710242 0x14452d80070462) (w 0x2afc25c86e91a9e 0x11c2e28acf0b6e 0xf72041c5cd0b96 0x209434d8f071c66)) (q (w 0x20e43c2878722a2 0x27dc580816f1cfa 0x1f8c31286310c5e 0x14452d8007012e) (w 0x2afc25c86e91a9e 0x11c2e28acf0b6e 0x334a055c5cd0b96 0x24e426380bd9112)))) (q (q (q (w 0x17ec060c6690dda 0x2afc09086e903ca 0x249426980bc818f 0x2fc42d58a970c3a) (w 0x419478885810b16 0x48406085f11e0e 0x8ec06389db0a3a 0x1ba40418a730156)) (q (w 0x1c0288a5b0972 0x171456785b7157e 0x2f62e5804716e2 0x37e121824b23c9) (w 0x25bc1e481710fcd 0x1d9438280df216e 0x28c0e380370a9a 0x1f241dd8619139a))) (q (q (w 0x2c042c586b902ca 0x35c4707897b1be6 0x266c4fb832b19c6 0x2f40e681ef03b2) (w 0x31c4ed851d005e 0x4840418a730156 0x8c4513809716e2 0x353c0288a5b000e)) (q (w 0x16dc55f84b90dd2 0x172c02385c5159e 0x7bc64c40378b9a 0x266c65188891272) (w 0x8c451380370afa 0x14452d8121000e 0x172c56785b7157e 0x1e0238b710b8a))))) (q (q (q (q (w 0x17ec783851d13b5 0x158c4ca80070be2 0x11c56780370ade 0x2012003c5c50b96) (w 0x263a01bcf0706d6 0x26aa028c7fb251a 0x26e465a8435223a 0x354c02087410e46)) (q (w 0x24bc4798b5100a2 0x2c0431786691272 0x158c4ed84bf03ca 0xdc2f888190c36) (w 0x1bbc3c58791144e 0x2bfc38791250d36 0x2dc437484b9000e 0x2afc2e28acf15e2))) (q (q (w 0x1e2db85cb008e 0x3ac6a990ff0081 0x19a449c886b2482 0x7940758b010c5e) (w 0x158c4ed878b097e 0x206430d869b042a 0x1ba425c870f224a 0x2afc2e28acf16e2)) (q (w 0x1c2db85cb008e 0x12346f040378be2 0x4754410876b1a72 0x320c41c852513fa) (w 0x33541e68b0114b6 0x2ecc213842b176a 0x1ba40bb81e501d6 0x1e842f88abf159e)))) (q (q (q (w 0x1d92028c3df15fe 0x20e69083170e76 0x2ed431284e71601 0x10940f883cd0a16) (w 0x3a3c4e6808316d6 0x1444ed86070c32 0x1e143c986830d2a 0x17145678b710dd2)) (q (w 0x1e842f885b7157e 0x172c023803715fe 0xb2410a83df000e 0x1ebc6278a5a80a3) (w 0x25e43cb8b0110d6 0x7c48ae83cf176a 0x1e845b88b6b084a 0xb2410a83df15fe))) (q (q (w 0x266c6e589f68107 0x2c045da81ef03b2 0x348418b92bf1072 0x63c0c98e8f139a) (w 0x25e1ef85f10c0e 0x2ed466a87fd0f2d 0x10ac0f280eb079e 0x1c14041809713b6)) (q (w 0x12e4028869b17e2 0x17145678b710dd2 0x16542f885b7157e 0x11c01b8aff0f42) (w 0xb241ef80070b96 0x188c04b842480a3 0x179415e87dd17e2 0x1ba416480510f16))))))) (q (q (q (q (q (q (w 0x2afc2e28acf16e2 0xdc57f87a10b6e 0x14600385cb008e 0x17845da8e7d1601) (w 0x25c4ed862303ca 0xf7c57f85f1159e 0x2c0449a84928107 0xf345da8977139a)) (q (w 0x10940f8915d0c0e 0x1c4c0418b6b084e 0x424c61c86a30e0a 0x12e41ef805123fe) (w 0x17145678b710dd2 0x1e842f885b7157e 0x172c023803715fe 0x18943a64051800e))) (q (q (w 0x403c334842f13ee 0x2c0447989351f9e 0x45745da897912ee 0x1c143d083f103e2) (w 0x20842f091e68107 0x25e58b88391cfa 0x2d8c24a88c70781 0x273438f832b1be6)) (q (w 0x764303899b13ee 0x156c4ed81cd03de 0x18bc59887211666 0x29cc04b8b010f92) (w 0x1e2c38287130106 0x47fc8498c390d46 0x2dc437485cd0972 0x16dc55f85c5159e)))) (q (q (q (w 0xdc57f87a10be2 0x14400385cb008e 0xcac6ef823c80a3 0x7644cd89f70e3e) (w 0x273474781cd03de 0xea45c191c0812f 0x301c45c823d164a 0xfec193892f05ce)) (q (w 0x19a462d8b8b07d2 0x2a5404b8bb505ee 0x276c10a87a115e2 0x3a3c31787c90e42) (w 0x266a055c9cd0a6e 0x155c0e681ef0192 0xb0c45982cb05ee 0x186474789cd0156))) (q (q (w 0x18bc39089db0c0e 0x1e842f88b010f92 0x10bc0a28a5a817b 0x181c411913513b6) (w 0x1e143c58e8f0a4a 0xb0c34d876b1f7e 0x20e43d084b90e26 0xdc57f8051017a)) (q (w 0x2b3c2db8abf000e 0x172c0238b710b8a 0x3ac66a40c78dd2 0x296c06fc1e507fa) (w 0x2bfc30382c713b6 0xcac81b8c7c8223 0x3ac69c8ba5144e 0x276c31181e507fa))))) (q (q (q (q (w 0x51641c8aff159e 0x27dc312811b0181 0x273439b8a4d104a 0x3a3c0a28619012e) (w 0x20e40638b170222 0x2dc437484b9017a 0x16dc55f85c5159e 0xdc57f85f1000e)) (q (w 0x14410a85cb008e 0x231c6f9899a817b 0x276c1528a5b1a76 0x21ac59b90db189e) (w 0xbfc2ad87f112f2 0x18c4242866f13ee 0x23ac498862d0c4e 0xfc40f88a6f0a16))) (q (q (w 0x14410a80bd16d6 0x17c401b8aff0f42 0x2b3c5788a9516e2 0x172c0238abf0b8a) (w 0xa9201bc0070b6e 0x21ac4cd90db1a76 0x1fc446389791be6 0x18c4242866f13ee)) (q (w 0x23ac498862d0c4e 0x2bc454a8a6f0a16 0x1212028c3f10f42 0xfc40f88fcf08aa) (w 0x160407691a2817b 0x33bc5b7835704aa 0x23ac4768b2517de 0x2a5437484b911d2)))) (q (q (q (w 0x2dc40f885b7157e 0xfc42e285cb159e 0x3060238b6b000e 0x397487b88c921b5) (w 0x266c0608ee3017a 0x27dc47088c71be6 0x18c431788b709fa 0x2bc454a86870c5a)) (q (w 0x17cc1bb83f10f42 0x2dc40f880510bee 0x16dc55f800716d6 0x17142e58047159e) (w 0x43dc2ae8e5c817b 0x21ac49a89790cda 0x1e8415190db119a 0x31e15284848183))) (q (q (w 0x2fbc49a88eb0cda 0x17463f4111919a 0x3b484e88610b56 0x4441ac83570efe) (w 0x1e845c183f109fa 0x3b45ae411183e2 0x21ac4e38ee306ae 0x19b449c88f31112)) (q (w 0xfc406081110aba 0x3060f887a11706 0x3c1c8328bf11329 0x49c2088c0370972) (w 0x38407b8dd31be6 0x345c1e28c0c828b 0x37cc0a180050fe6 0x1e1c2c58bf11ebe)))))) (q (q (q (q (q (w 0x51478390650222 0x17dc05e80c11336 0x12e434380510be6 0x2afc5788a950b9a) (w 0x2dc40f880370b6e 0xfc42e285cb159e 0x1460238b6b000e 0x326c3368d3b2121)) (q (w 0x233402e8061126a 0x444070835718fa 0x156c2be85631336 0x2e0c1f88af1152a) (w 0x2dc45b581f10f42 0x11c55f85c5159e 0x2f600385b70b96 0x3c1c2798b2516f9))) (q (q (w 0x313c070805b118a 0x296c09080db15a6 0x16dc55f86e90972 0x2b3c5b881f1006e) (w 0xfc43d085c50b96 0x2f40238b6b000e 0x1e4448987e88183 0x2cb41ac8b6f0ef2)) (q (w 0x1e8437484b917de 0x25e40d14145800e 0x2cdc7f78ea710d6 0x276c2fd80eb0846) (w 0x24c424282ff00a2 0xddc0a288eb1102 0x1e841f880bd0182 0x2dac0f8800715e2)))) (q (q (q (w 0x172c0238acf16e2 0x10bc0b640518b8a 0x296c65988950902 0x2014584802d11d6) (w 0x41944628bef0a92 0x6fc5738b010f16 0x1c3c2168f6b0d36 0x2dac0f8805115fe)) (q (w 0x2dc437485cd0972 0x11c55f85c5159e 0xdc00385b70b96 0x210c8d340bd842a) (w 0x141458040c1859e 0x62c4ed84db0846 0x40c41d18497093a 0x27dc0c88314828b))) (q (q (w 0x276c02d849b1336 0x7340f781d9085e 0x33544e584df02a6 0x1e841ab88cd110e) (w 0x5420b6c12101c2 0x2c9c443909b1bda 0xd741ef88c5119a 0x296c090833702da)) (q (w 0x3c1c07087a1028a 0x2dc42e68ba50286 0x16dc55f85c5159e 0xdc0608aff042a) (w 0x1c2e580470dd2 0xc9c11984b9229e 0x3b148364143817a 0x5161d18273152e))))) (q (q (q (q (w 0x5b619391cb182d 0x66c84c8bf10129 0x30dc279409582ce 0xac405282fd0ea6) (w 0x5b41448491012a 0x10bc4fb81f71ae2 0x51452d8c5103a6 0x276c6808a971d8a)) (q (w 0x2c043e4862f0e42 0x8cc19381431072 0x2b3c5b88273229e 0x1c2db8abf0b8a) (w 0xdc05e80c115fe 0x172c02384b90dd2 0x5a462c89f6812b 0x46c5a541438336))) (q (q (w 0x50c0fb89f70c62 0x21fc5f78b2506ba 0x3a3c4cd923d1102 0x50e2ec855b0afa) (w 0x50c230848b0805 0x5420a1ca270782 0x46c0ec88271bce 0x118422f8b0113ee)) (q (w 0x2e4c8554145885e 0x10bc0a28a5b066e 0x74c4fb41458f42 0x20e452d81f71602) (w 0x50c24b90af092a 0x32ec3d08d01152e 0x1e1416182a91966 0x514389869b0f26)))) (q (q (q (w 0x38411e896915ce 0x2545138b911e0e 0xdc0608aff0b9a 0x85405e84b90dd2) (w 0x2b3c2db8abf000e 0x172c0238b710b8a 0x33541cc8a5a8287 0x136c0f283fd04da)) (q (w 0x5140a189db069e 0x2b9c34d87850f26 0xaa44b4871301c2 0x2dc45c8823d1e0e) (w 0x16dc55f85c5159e 0x2f40608aff042a 0x173425c86e9006e 0x172c04a8a27000e))) (q (q (w 0x2e0c16c4143808e 0x249404b890b1112 0x31544ed85f30bee 0x39f458084230156) (w 0x3d7c27984c70132 0x16245f885370ac6 0x419408887870b02 0xb411c80231e0e)) (q (w 0x289c0a180050026 0x30457f87a1012a 0x1ba425c8215017a 0x2b3c5788a9516e2) (w 0x172c0238abf0b8a 0x1601b80070b6e 0x176469083c1092d 0x20843a787390ea2)))))))) (q (q (q (q (q (q (q (w 0x40dc755402d9072 0x296c2ec855b0afa 0x34046f940958766 0x27dc4ed857d0656) (w 0x7bc0ec81e51336 0x172c0238acf16e2 0x1aea04bc0370b8a 0x2c5c41091230e72)) (q (w 0x33545808a5b1072 0x276c2fd83fd176a 0x3843d080f701a6 0x2c0441c917e8133) (w 0xff40108bb509e6 0x276c1a7810b0bf6 0xb2010c7a1157e 0xecc937402d962e))) (q (q (w 0xb4580862f012a 0x2640108105152e 0x289c0708ae7157e 0x2c0458b88208043) (w 0x1d3c4cd80651482 0x842ad857d0eb2 0x17145678b71012e 0x4ce48ff85b7157e)) (q (w 0x1e4c3c5912515fe 0x419407086a30e26 0x12e437480051872 0x289c00385cd006e) (w 0x13f2010c0470b96 0x198c48e8b070bfa 0x16e435b85f30bee 0x2dac0f8808307e2)))) (q (q (q (w 0x2a545b88a270042 0x2afc2e28acf15e2 0x2b9c8ff80070b6e 0x11c8928aff2672) (w 0x1c4c382878b0b96 0x30e483280e10d46 0xdc25c86e9000a 0x13f400b909c8043)) (q (w 0x2474583833902a2 0x1adc2f985f70cc6 0x14404183f10b72 0x2bc454a8b7116d6) (w 0x16dc55f85c5159e 0x4ce457391ff000e 0x172c023912515fe 0x1a8c38987050f16))) (q (q (w 0x1461c906501c2 0xb601b84b90dd2 0xe446b78d0123d9 0x172c81883a30c02) (w 0x1e4c8ff8007008e 0x1c4c01b8c3920ca 0x1ba425c80050d46 0x2342028c021064e)) (q (w 0x3b1414c81510486 0xff44ed8d01020a 0x296c090833719aa 0x2dc4016832700a2) (w 0x2bfc2db8abf000e 0x3842e58047224a 0x1ba40028c3920ca 0x8413980370972))))) (q (q (q (q (w 0x7c404b8a72800b 0x11c5b88acf000a 0x2be4002c5cb0b8a 0x865ca8a5a800f) (w 0xb62fe84f706f1 0x2e8201bc6391469 0x1465a88b250c5e 0x20e3ea881b2369)) (q (w 0x147204ac3a10559 0x1e3c5f48b95078a 0x3da204bc6190f1a 0x52c1ad4099906e) (w 0x2f611a83728157 0x3952060c23706e5 0x286a082cbab0112 0x111a085c3210b6e))) (q (q (w 0x186476641118c6a 0x42e08584e88287 0x5166d08441112d 0x5b60448103033d) (w 0x1620b7c2a50879 0xfc425840a7814e 0x107c40341718a76 0x2dc242418b9082)) (q (w 0x21cc16040b5816a 0x42e0858a18831f 0x389a0c8c6491f79 0x110c5a641938bea) (w 0x1a4c42f892a8347 0x2f4c1e98a96837f 0x44141a0919f114a 0x40c59c41dd873a)))) (q (q (q (w 0x420a0eec1dd2362 0x51417f83df17aa 0x261c4d781db1476 0x97c16289a122da) (w 0x351c3649267073a 0x5164dd89a901aa 0x1e6402392f70f75 0x26fc0a289bb137e)) (q (w 0x26ba023c9c1135e 0x11e0238145803e 0x76e02385b71361 0x2002119cc6d0215) (w 0x1b9c41d869d0f16 0x18c63e42398e1e 0x9340df425581da 0x9364798889115e))) (q (q (w 0x41466b88510749 0x2ce0598ac284c7 0xdd2137c29f0215 0x1e4c1b74279805e) (w 0x8c6118810a84f7 0xdc2142c5c11625 0x2a4a149c0f3068a 0x210c5df429f881e)) (q (w 0xab611d8cc68547 0x3182160c0f310e1 0xb169428bab1e1e 0x2434037c12d00dd) (w 0xa7c1a285cd025b 0x2c8c1d88e9703f6 0xec40fd8dcd025a 0xc9c74b412d995a)))))) (q (q (q (q (q (w 0x32b41d882290252 0x1d7c3ad869a8253 0x24b42548e970932 0x4b403782370f7e) (w 0x4a41d8827b03f6 0x1be1d882c1195a 0x17345318ea91559 0xa7c1568e970762)) (q (w 0x1be09483b100de 0x2aba094c78f06dd 0x3d0c288412d9496 0xec45dc85b103f7) (w 0x2a8a11bc57916da 0x3d0c557427b9ad6 0xab63e48c5a853f 0x17344f581d3149d))) (q (q (w 0x8dc59f828500de 0xd040c6812c80df 0x1be2ea83b100de 0x7ea096cd470a21) (w 0x2aba037c06f174e 0x1bc5b6418d8b3e 0x330c146812c80df 0x11ec2ea886d06c2)) (q (w 0x8de352806f0202 0x6a45528a8b0a21 0x40414285a506c2 0x8dc03785d50102) (w 0x1b6036810a8103 0x7ea0d4c3410b21 0x4044f28bc7051a 0x42a037c08100de)))) (q (q (q (w 0x308c08540818536 0x8de0928e0083f7 0x7240e2809d23f9 0x49473c88d8850b) (w 0x126a092c631169a 0x229214dc839162e 0xe741a0839104ae 0x22403980c28583)) (q (w 0x4c409582f313d2 0x279c1608d370722 0xd0420d88a517fa 0xb1e1cf88f70f5e) (w 0xd041638a4b13d5 0x277c47b898b073e 0x3ca2163c80906ee 0x258c63080890046))) (q (q (w 0x312409a88cf12e2 0xe840a3860d0722 0xb2623987af0682 0xb3617489ad0185) (w 0x22463080a104ae 0x31244b187e116b2 0x2e541c8813b026a 0xb3e23987af0682)) (q (w 0x724154809d04d9 0xb6623986531456 0x324410857710a1 0x41c05082f505d2) (w 0x7c04bc619012e 0x23416c89b1135e 0xe642cd84591ffa 0x26f423987af0682))))) (q (q (q (q (w 0x30e03a80c28193 0x6e2172c0a10112 0x384a0dcc65515c6 0x67c260807506ca) (w 0xbde0448ae31ffa 0x3ebc1b980230189 0x41413188510312 0x6e42e781b705ee)) (q (w 0x2244d7801f024e 0x4d44d88c4912c6 0xe74064813d0276 0x11cc16489bd059e) (w 0xb1c61e8987259e 0x197c0f581df03e6 0x32623d81cd0682 0x15d47064189a67e))) (q (q (w 0x3433d8cb084c7 0x32c53f85690afe 0x17b484a40d981b2 0x2d0453f82a905de) (w 0x2fc2ba8107032e 0x2e28e860f0016 0x156484a87db0019 0x29fc103832f05de)) (q (w 0x2c062808b011a 0x2e3d7860f01b2 0x106c0458af71345 0x1ec4f440bf8556) (w 0x1ec4e740d99386 0x17244f5407b8bd6 0x6240648b8e858f 0x626050912e8193)))) (q (q (q (w 0x192c23981c917f2 0xddc13489c321ce 0x1ebc40481cd0682 0xb2606481e303ae) (w 0xb3e412883713e9 0x18fc323826319a1 0x11c417982f5059e 0xd044b0826d1e76)) (q (w 0xb3e08389ea84c7 0x18fc3238cd10c26 0x2ff40458471039a 0x166217ac1ad03ae) (w 0x27aa103c19f040e 0xbd410382f78c1e 0x44845fe841b0116 0x25840d681cd04c6))) (q (q (w 0x3240eb83410592 0x22c17b82ce840f 0xd044b08bfd08e2 0x13c00589ea84c7) (w 0x98c1cc81e10096 0xd044b081ad040e 0x75c3d781cd08f6 0x27a2005c2c90192)) (q (w 0x2f6412e87e101ea 0x2fe45ca839513ce 0xd04164800b073a 0x2e06481d70f5e) (w 0x1dbc04680971545 0x2fe416c8acf1596 0x3f342cd860d08b2 0x274c4cb89ef08e6))))))) (w 0x73423d83410016 0x7c40f681490f5e 0x2e06481e303ae 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2040039),(1,1805979735667294212),(2,16175112405),(3,136354811519096),(4,119860593524869),(5,77077507326947715824648225),(6,119860593524871),(7,119860593524883),(8,702641815212294172),(10,1261025489527685125),(12,178125984538633),(13,10773132750418941878293),(15,139102516093015),(16,631424380225563594487413801014),(18,39881403930750900836600231248417398917),(19,8117414157133615939717),(21,72845455315073572302602373),(22,1012719580152844824450391343129),(23,106115556941876),(27,6937277362911205783907758458003481),(29,314474552489441271389002047513),(30,4685909879624235917343),(32,1157564208629350464),(33,520008283728189314039484319294952101789772),(35,628931575148507626496489586712),(38,4523492377869821477881241731743884),(40,15237582622516415488022),(43,1148550411634647175),(51,32038674262801896899411984),(52,6383334645262242160775),(54,84121834545192),(55,12953264180),(61,55314591935996665077858332),(64,8560118003803140194344),(65,9408979010907908071607),(66,1265578019905789974),(74,1148557009911996468),(76,1148550411231813822),(77,9961593115210722435078),(79,93696436884977388666396697),(83,62569216823395208158838919),(85,17678206608166428580453487103171225987714671777838073498451974),(86,40877939517238254298639882952757133456),(87,9445881522748464226476),(89,117656200593472),(90,11806281034482084618249),(94,6936777507566152359988),(95,428375616455404435738861903924),(96,8449455560357066211380),(97,6493974569610265067653),(99,435579043755362817560307727573784619073568),(100,77077507326900985707896856),(106,127008962437172),(108,3428118458316346184438659449864220),(109,309503145738019844644566908948),(110,72846562326909970040619181),(111,37782510923150869070585881),(115,130857387729111),(119,959370085729984564),(120,1540284404982276118),(121,84122639949876),(122,86321663205428),(124,117107988783156),(125,6789185535630768283700),(126,86321931657268),(127,84122639835188),(128,117108257234996),(129,86321663090740),(130,5172611198597926350718359449935924),(131,66498779175494311507755060),(132,117107988668468),(133,1376296),(134,954848893111279751),(135,1843320),(136,1720444883153936415),(138,20771337609743961784390301034488209425),(142,3456759802610970293228846808983953707041439748),(145,1396163716931960851),(146,240186664045584383773675610126),(147,1148538315798208669),(148,1130506872912248884),(150,138548733747304),(155,968361341596360756),(161,64382863906313925882445969),(162,1139494276729331736),(163,1121500773101920308),(165,32154218092820564943392167222132992806042644660230),(166,2039894),(172,1035953269896093817),(181,8080543201829485658269),(182,66497856775238581174181940),(183,29231426687488808817564277442019747744960854876185),(184,517282369375246292360201348380745422774304),(186,995397782834733202),(188,8523251546600273862791),(189,11806335077677747380245),(190,172881056634404904272801227465333502320657),(192,16107872376),(196,8486258970463684403343),(197,76473450484242045186842676),(198,14228062232),(199,1783485376896278532),(200,77379554481075164693127313),(201,3579078225699197419549),(209,11437373171306787676191),(211,14093884489946221633567),(212,8523224525000831721524),(214,711647910324084761),(215,114859316620756203868667949),(216,62870636590030026458628232),(220,5172566634569863903951761836179589),(223,3568500369119495685656052648375407914512433158),(229,136901614182452),(231,10330568523584068886553),(233,69824827285535),(234,864777999537676313),(237,628937922341241625259589140504),(238,614075690214249837972197146676),(244,5756068777312087449624),(252,77380144799411770892738717),(253,8892199939422297325608),(255,8301967182756440096913),(256,2040001),(257,9408924972660920164535),(260,2576140869556192473976843096408108),(263,959348643239198744),(264,507587455961990950708201242668),(265,1139537709519003701),(267,77380661420849021798768812),(274,2251609936497299083896645445173292),(275,1022608598670229528097451335705),(276,95119098552372),(278,13023964316573926596628),(279,92919806599220),(280,125905154768936),(281,1031427681042202664),(282,95118829854772),(283,15237433991081509568543),(284,9335174030110768988324),(285,125905155432500),(286,774711505958502453),(288,1026915284114505781),(291,2150190453584585897409895756611588),(292,38388006751547119590703126),(294,39553304301884672546131437626621137573016617820178),(297,8377363106487111451337596602859560),(298,18135842833758628912242693),(307,8032775134194596154548934880378912),(308,702640711069343769),(311,8560118009300698333224),(312,38386973855493774584840214),(314,38388006918185803495940137),(316,7121271964953813876788),(317,1008922875367514199),(319,31133566345106709893292054),(321,257511174986999934456344789009),(322,41210571034729980558852987841370161272),(323,84628386433217748785111057),(326,9335137985368414953524),(327,1153060607123234868),(328,26296534923593984560586777),(329,828752501658509364),(333,77077913200374231879483552),(335,16644735101),(336,14352044306644888641580),(337,9335137974922450829364),(338,2150158271677774314969489882955825),(339,311992928758686608703401328670),(342,38388006895683750760792096),(344,12483674284),(348,107598678058756990325628973),(350,1144052860663316669),(351,21103705478202829551900480125868154935),(352,74355948520328650103693364),(354,5172611198900157805622016743637044),(355,123705662578718),(358,2542535430033417592737529897708280043478810676),(360,106389051217826614702506001),(362,16711598134),(369,3468379728164182761491),(370,53199193144132844121104517),(373,132505782591621),(374,4868293345967529398097962876371080),(408,1080969475564830864),(409,1071984270166769830),(413,126035018222850515277357075),(416,12282388532),(417,12550823988),(418,12013690932),(421,9076816011044274528403),(427,1387141674136010772),(434,103916265316404),(435,307041169708493860410606764060),(438,846777896962129972),(439,846777896961998900),(440,828760198978109492),(441,846774597487591476),(442,846777896022474804),(444,15089733919008555704326),(445,767554863178799545422083964932),(449,59243416400315122732539956),(455,855785096552431766),(459,29319845686869884097708052),(461,12953510009),(462,101717107875892),(463,101717107744820),(464,136901614297140),(467,4095636594410694066220),(468,12618036868861837647879),(471,106115288604724),(474,101716168220724),(475,72845455400660107969831048),(476,131949717823575),(477,527425932572828993108897931316),(478,7084382990302365024309),(479,4611978784842451255318),(480,9150418326557834805301),(482,9150449853404493840437),(485,126035017979635242799349786),(489,846777896961876020),(490,105015240130715),(491,9408970008105223291046),(492,1153058409375260724),(493,9445881518899099820187),(501,14020088509750529450013),(512,307041168527758110209454997532),(515,42540407629094653310382290514216427677),(516,103916399468596),(517,5172611204040011221071177312362653),(518,139100905914525),(519,106115557072948),(520,77077913200374232550465693),(521,35228761065305015953225515453150298140),(523,1139543211641413805),(525,103915459944500),(526,139100905906228),(527,139100905775156),(528,77078356138423477672861853),(532,9408974489714014150812),(537,11806479192865621934111),(550,1966273),(551,1540282755445891091),(552,262462633466165444101101944862),(553,118479379190005248588890142),(555,479138177808791629520348145693450481958940),(556,77076658808251026444042385),(558,8523265057949247488175),(566,8052809885368284702762095335383058),(570,77077212143019243320066193),(571,5152348602382944499068770406547508),(572,1144019320927789214),(575,63475357754257671850197139),(580,38388006895662307666550809),(591,633882126416831126747511791641),(592,1491011),(594,16711360536),(595,1040435979809529908),(596,108311694327940),(597,109411205955716),(598,116008275722372),(599,124804368744580),(609,1022576859423557065249462099972),(610,1026937276964839556),(613,19647258425752038678978582),(615,1648386740299874350),(616,1148544912465322129),(618,1540300897656692758),(622,1035945575865442438),(623,84628386433217747979804692),(625,954845043611828252),(634,31133308234798268361678855),(635,10330568516987066195975),(636,136904231297120),(637,15385147560757058314260),(638,15053020595190753755202),(639,9408924967160811806772),(640,112709740839044),(641,1116972980930379901),(643,113809252466820),(645,309514329740872973494287368224),(646,120406322233476),(647,9445818460806594437293),(651,307041169708493862060008423452),(654,117108525670452),(656,633902378359595188228338614447),(657,9224385467181551575197),(659,9445818464106941358256),(661,20937491029981659904123799625613516830),(662,7564052382712339865754),(664,9298122889581065871412),(666,72845898136035275568423052),(674,42373828151974209019683787113413877812),(675,6247232244784786599469680049668102),(676,38387195238940657437827097),(677,1139542661483110521),(679,5829873724570430832665),(681,1148548762098712766),(682,7637807818416556556438),(691,1013429777154580625),(693,132503634845841),(707,1032473428561901739074327486470),(710,9076816018191838306482),(711,954868684588818493),(712,8523224525002509590663),(713,74356022284786945529905204),(716,1080950232232017972),(717,77077101530108795473338518),(719,16711843864),(720,702640713217089569),(723,76776124679011271070425140),(733,626470506219255790949660500104),(737,141303956013180),(739,123705259655192),(743,5172564142671518223299024740556852),(750,124825870961239459784966194),(751,124826092304153396034289690),(753,15385147558008749203476),(757,959367337286344756),(769,1013431426018943109),(772,1139532215988371613),(774,1121500773102043188),(776,1139537163924217958),(782,981900731069595794),(783,1135030266232471759),(784,9408979020804116873268),(788,12987079838376621506589),(789,12986944727639021322271),(793,14093884496543895789647),(796,1540281106178498585),(797,38387232159456451411697686),(806,9408956492909435781240),(808,77078282130749906077515828),(811,38386973855493774786355225),(812,10330361346456203501573),(813,1148554810352246968),(814,132506655170765),(817,3133424859191373293143475735843297000618663956),(818,139104328032343),(825,29233467219287264427907096284066134673465280823316),(826,13208364209366676987945),(834,15436906723),(837,881451091183166767883663024196),(839,16711090240),(843,38388006954214600514904086),(844,1139527816062410804),(848,67103020796430335752749201),(853,124825465155388385798840342),(854,6936898554770341732061924385153049),(856,13208337187768711503919),(857,3837386685925652897799),(860,66498779238544706425299091),(864,1085494519158989007),(865,8264852992934283845665),(866,1148550411634450625),(873,1085494519158644788),(874,37783211944483109334384672),(875,127008962281605),(876,76472675441731484377055377),(877,38387453493361539474243616),(881,77380661420849021798965407),(882,9335052420825128099997),(886,29319919527919614054105110),(891,1148550411634614491),(893,519972560685161018099072178292426002579486),(894,555406626740433578801424519068819323617297),(895,1080949676838232089),(896,10330361345906179227665),(897,32039854985043497856811029),(901,10330469445491778330632),(902,1837536825003573292),(908,138552693170280),(909,124834577955048838641868832),(910,38388006895683748143300637),(912,37783433305411991298613273),(913,540409607172448953590687496436646177644569),(914,138554371768461),(918,76775681921134051743604901),(930,2535588433074529039210370264465425),(932,4888645092304779248445423617441966),(933,9408961006404130816159),(951,1139533865389334624),(954,115465402853036562720612384),(958,16980385985),(960,77380144830940816776470673),(964,1112490274037334068),(970,950363987329343654),(974,16912449560),(979,1121499673590276148),(993,15089999660526313381934),(1001,77380587593332631719485585),(1007,9445881518898898460831),(1008,828757449729155124),(1014,1711436585126035516),(1018,9408879910273146044591),(1019,108211478896886720404004943),(1023,1720444885033271343),(1029,9113547359708362563741),(1030,3579078225696647258134),(1032,136904298446878),(1033,38387232159450403762200638),(1036,9335169515514951745656),(1038,860288146155643045),(1042,1153061708313116862),(1043,14093884498192089202719),(1045,68009641239055924328562821),(1047,6491064347700458010627545504096278),(1048,1148557009375518913),(1050,9076653869361651695668),(1054,529902414568618331009408491545),(1055,1139528366354800704),(1058,56825417196149820548546612),(1060,6936804526965497307188),(1065,9334881264244320534580),(1066,62870636653085369849487502),(1067,14499438108649850052614),(1068,15790975927630359339028),(1069,846777897297674292),(1070,1121499673590530100),(1071,1823994134176776196),(1072,1842008532686258180),(1073,11806479192864413949969),(1074,287220224957082512602662354964),(1075,29319919505397767626555414),(1076,72845455256526777952116878),(1077,3547445),(1078,1966144),(1079,19948751844240868136501252),(1082,3318031),(1083,3350799),(1084,3481873),(1085,3547409),(1086,74355727132364972410175540),(1089,9224480046622218576019),(1091,3514649),(1092,3547417),(1093,3219739),(1095,3318043),(1096,2892061),(1097,3514653),(1098,8377249239881553192331087629180993),(1100,232759023920552554471440326663),(1101,3547423),(1103,9408979025202968649887),(1105,1022438075987976340),(1106,103915527053364),(1108,15101231224),(1109,2629929),(1110,3481897),(1111,3547433),(1112,1769972931565568044),(1113,8892402627796626940069),(1114,11806353092076256960529),(1116,1819512527466643500),(1117,1842030525603495980),(1120,1176501089039917271056484411686916),(1121,11252991316006586122306),(1123,959367336615452819),(1130,1148524020133707828),(1131,16913473660),(1133,3547447),(1134,846777894210412596),(1135,19949194611137382822494212),(1137,12819341489),(1139,106115288719412),(1145,3547457),(1146,3252549),(1147,1148518520964980788),(1148,3252551),(1149,1139536064412590180),(1151,8892109854234201129096),(1152,1000352270494106844473351045152),(1153,14942340130748496445506),(1155,67102393593621030745907342),(1156,38386973832963681350451225),(1157,14610298737421724516418),(1158,116558031536260),(1159,68726389776408),(1160,1134987379439861884),(1162,250079908047615781915729231880),(1165,9408947493956987871391),(1167,3449175),(1171,1143994578694602878),(1172,945889557857517472536567668761),(1173,1000352270494106844472881258528),(1174,131951194325124),(1177,16913170553),(1178,3514721),(1179,963850593599782998),(1182,3416421),(1183,3449189),(1184,3481957),(1186,16712016084),(1188,3449191),(1189,3481959),(1191,2576175538225075449395465035399212),(1192,9445872477611964604468),(1193,9408979020804250656820),(1194,274854729019115366590001463342),(1195,990909030103818292),(1196,345764107516461582118808967110381446242440),(1198,1010196854899879905402200621122),(1199,28412966809700322802835487),(1201,684627416702812184),(1202,1008886589873487968),(1203,29319845718411576177057817),(1205,657604719426961424),(1206,38386973832971928358608918),(1208,828760199582089268),(1209,126034501659974902867107860),(1213,66196547783641049131622548),(1214,126034354072493372836585513),(1220,1080987620459790493),(1222,1445725307562344510),(1223,139100905914420),(1224,51177428023221085793878941840464576518),(1226,117112150016204),(1234,125358553669749),(1237,11806353092076257116189),(1238,68915560921586090655162420),(1243,9187564042125862961278),(1244,11806488200064071442464),(1251,11806208974137992618001),(1253,287228385538451353318900047892),(1254,1117012568181407864),(1256,855785096552194183),(1258,1139533859148005463),(1264,959372835784204340),(1266,14228062310),(1268,711649014467035166),(1278,8265145769249180598430),(1279,9076626847213594787892),(1280,1139543212379906212),(1281,77078097640791172657283238),(1282,9408961009155191931064),(1283,68727597752361),(1284,14093884498193632993367),(1285,954863736585379972),(1286,5132046379694072084992626099626120),(1287,9335137989766461972532),(1288,126034501659974902866935813),(1291,9150409303414520447096),(1294,8449437545956878884916),(1295,10330469437794794242065),(1297,28412966787175725985407001),(1298,1022420481855488052),(1302,37781330218940160975044630),(1304,1135011021691519029),(1305,15237447501881062907935),(1307,37783433390982036237852701),(1310,1540298698364862486),(1313,12617996332615759814681),(1315,1148524020133584948),(1318,1148550410023739551),(1322,7674566198024459092103),(1327,1445724207111176252),(1328,9408979023553700946079),(1334,11806353092076122742801),(1335,15385147558008749203492),(1341,886471457400942560273295024160),(1343,1148541615004549255),(1344,72845898068465885511917716),(1345,1153061709319733421),(1347,257506036793989633953746829320),(1348,77380624486820780614983845),(1350,287234733911821991750637297705),(1351,1040432680335081607),(1355,1116972980930379896),(1356,4888610422728648514998616997470353),(1357,9408668240540568223894),(1358,3468379716618840866835),(1359,1148557009375166637),(1365,1139516820878950452),(1372,9408911459111648346271),(1378,1121528813735911607),(1381,1008926177124515936),(1385,2352974933726346100123832875687944),(1386,1148557009375043636),(1387,614076294861622585172696399924),(1388,74356059178275094559817878),(1393,995412629462950021),(1398,954848891298914397),(1399,2039832),(1401,17047396478),(1403,6936696433976968110220),(1410,11474167580812160262173),(1413,1148557007965921332),(1414,7859141735599918260276),(1415,959348643239198748),(1416,1720444885033271358),(1418,6383316631413488566420),(1419,140200686117036),(1421,28412966809682178847457300),(1422,28412966809682178847457288),(1423,77077913371531361771774111),(1424,12618009843414641926169),(1426,3383639),(1427,3383607),(1428,16912424984),(1429,18740379584583234373206036),(1430,3416445),(1431,309520072655047512638869700640),(1433,309521886338974382107604516896),(1434,37783433323428041827393568),(1435,11363757328497979400217),(1436,824251650474549300),(1437,4624934140076169104380334099824692),(1438,1071984270166614182),(1439,2080894),(1441,1139536058171293783),(1442,4624854908890749959165362425724980),(1443,13023973324872827199510),(1444,12655038443398636167190),(1445,1540282755446104086),(1447,15975317252734615625745),(1448,3383679),(1449,38388006981259840396443708),(1450,9408924951217289035828),(1451,8449437548707335872564),(1452,8449437545957482864692),(1453,1148557009912430812),(1454,239478005721006349672821270983615739864671376789094404),(1455,130306355986532),(1456,106397868775004646683181072),(1457,106115691282591),(1458,84122639843380),(1459,5111711971772292256281481385705525),(1460,70124486700667223738982452),(1462,1253496),(1464,983064),(1465,62870046294216368882516103),(1466,8053850136),(1467,9408979020802640289975),(1468,1148557007965921468),(1469,37783433323410446352719904),(1471,28412155085388391460806675),(1472,2576175537922622588514282166984740),(1473,35062058741003645136085011),(1474,1148557009375428796),(1475,959351393092788276),(1476,29319845718415974894657558),(1477,38387896273767753061204000),(1478,14295179360),(1479,1253472),(1482,9408668240540568117398),(1483,5172638443557316751253578446143660),(1484,12886155328),(1485,29319919527919614859722784),(1486,29319919527907518755242016),(1487,828762947757178932),(1489,12987070831177568067609),(1490,1153054011127603376),(1491,139101174472756),(1492,14093884496543291547703),(1493,77077913128300693647663156),(1494,1396182409099534374),(1495,4686035998005518393373),(1496,1022608598670481767612419940439),(1498,314474553190431071833931874336),(1499,84122639171612),(1501,8117526774614909304884),(1504,1860020734655873062),(1505,846777346602336308),(1506,1153060608666992819),(1508,262470492037476332793191841836),(1511,1112492474402897972),(1512,1112492474402644020),(1513,846777895552704564),(1514,959370087072161844),(1515,126458132758649),(1516,77076068480920418014887988),(1517,1265563178176503830),(1518,991333),(1519,9076622339214444511284),(1520,250093206342352544623625445398),(1521,1031424930250530868),(1522,138553766912117),(1524,990909030104408212),(1525,991285),(1526,105015844151461),(1527,3416373),(1528,132506520928461),(1529,9335137985918171078813),(1530,117658012811350),(1531,37782916774043986040168465),(1533,9445746396065931976861),(1534,140200551833772),(1535,76473819184913245789143092),(1537,287221736372624968617094840352),(1538,12987503176741325889561),(1540,3383655),(1541,1720444883154198590),(1543,240188780588128432159266676761),(1544,9408965508355497320607),(1545,1139511321576022068),(1546,9335178533710127669300),(1547,58337681387912967446855837),(1548,77380144655277889709908113),(1549,15237582613719651172374),(1550,76775866172376164510892084),(1551,703187724824897537175839735820),(1552,7932928714642998607924),(1554,215421214167891416914290016281),(1555,115154464449364470780436548),(1556,8523251547150365147188),(1557,467979722856854997704817434656),(1559,37783433390982034291671069),(1560,38388006882169101574660118),(1561,77078356138423477672861748),(1562,76473819441645366543835308),(1566,711652310518341665),(1567,9408979023553701331164),(1568,38387896201690914952200230),(1571,67102135271649454511538321),(1572,5608481308422950846488),(1573,9445818439364708130973),(1574,309521886338924840862301519904),(1575,11363716799950899028004),(1576,38388006895679900456771609),(1577,19647332212729982784610326),(1578,12618144956902162448454),(1579,31434469571377318393446417),(1580,3579060207449779937300),(1581,38387896215219308503482400),(1584,9408623198495705374772),(1585,9224480046622017282231),(1586,3514711),(1587,2810167),(1588,38387453493357689371549721),(1589,67704494910301063121977368),(1591,28412966742131483441569812),(1592,29319919527907518889558048),(1593,63777921358638847949439028),(1594,2576153250165031468994611160285204),(1595,9445602263833815277713),(1596,64077754471082948571881497),(1598,18135842811238431282331656),(1600,14362001432),(1602,140204578291884),(1603,16711860310),(1604,8117414155484147056661),(1606,28412966809694825110355993),(1607,2039904),(1608,106391228194838840603238431),(1609,17047691390),(1611,11806479192864682352657),(1613,1787965337157812228),(1614,9445872497402972569652),(1615,633901471333153050184327233708),(1616,77077212197062438848536726),(1617,10330613552982870114321),(1618,945824577910268267328631742508),(1619,8892402627796626964589),(1621,9445872508950931685428),(1623,9408965510005369061569),(1626,1783483730447679532),(1627,126035128867289459990233148),(1628,42374132432687432042684275709155991709),(1630,19647258394216945212899336),(1631,8892375604550803234868),(1632,287231407963658335234835030038),(1634,76472859846120726573711412),(1636,89767022219441209998868516),(1637,11437373174605322436639),(1638,77380587629366377950249148),(1639,15237582613718174720022),(1642,309511306171778702873188311060),(1643,5172559195142638352926123196817460),(1644,7674566190327676371077),(1645,77077544220446314779017268),(1647,1148557009375387855),(1649,77380144655278989489971345),(1650,77077913200375332196516015),(1653,9408947493956786569375),(1654,10330424401798990340103),(1655,3449113),(1656,2629913),(1658,11437274089914821238809),(1660,9445881522749001547966),(1661,136353737015392),(1662,842263300809064500),(1663,172881056634404904272801227475779668123673),(1666,62870636594538024132509831),(1667,9408924972110560370878),(1668,1148557009375371469),(1669,4612122919273859915805),(1670,3468379716619109343251),(1671,9408771818932743168154),(1672,62870636662092569238446216),(1673,14020088509750731038780),(1674,7896161296495799623705),(1675,963857191877664901),(1676,1022608598670229526448183894038),(1678,8855153314043402436740),(1679,13171538285660035973180),(1680,106115557081245),(1681,125358553636967),(1684,38388006850631809420746777),(1685,314470321470415540720478142508),(1686,108211478896886720403791879),(1687,72845898136035275568423069),(1688,995397782700515474),(1690,7563885733583007129735),(1693,12987070831176427241489),(1694,124825391327875843876003871),(1695,9335137974922451017888),(1697,8523224525002509770911),(1698,240188780772717484930513690649),(1699,8389599336),(1700,4361173682034490242070852326752391),(1703,8892375604548789968948),(1708,77380661366797577248817318),(1711,9445818464106740195504),(1713,314473646274561299195126587417),(1714,72846082454832482526281868),(1715,74355727132375417770549383),(1718,1139537157682937943),(1720,8892199926227688104071),(1722,9076874545743393079471),(1726,37782658519626953905217568),(1729,14093884498192760496175),(1731,66497856797758229383905413),(1733,8855301943827497287845),(1735,9150233644881339097129),(1739,16644841592),(1740,6494006103054195196039),(1741,139101174472878),(1743,2576106206327918440218564071989270),(1745,77380661402831873436532908),(1748,77380661402821424854696095),(1749,125355601207437),(1751,10367642179909597126688),(1753,126035128867289459990429732),(1754,1035927981531652233),(1755,9445881522749001416894),(1756,38387859321731161084379168),(1759,9445881518898898518175),(1760,1116968032187777040),(1762,38388006895679900658098201),(1763,4827787959666002072814074915397640),(1766,1026918033095172228),(1769,232759023736076107084845989908),(1770,19647073881740212246355976),(1771,7674638256169058181253),(1773,77077913200374231879385247),(1774,7637744768020833730696),(1783,15975065032461302022161),(1784,14020088509750529499195),(1785,614081130122138649675026276472),(1786,136353737015382),(1790,32039854998555396720312336),(1791,4575283464424686755886),(1792,15237433991081509568534),(1793,342311506240749574),(1796,9445881522747390484639),(1799,9408924951217557463185),(1802,8121016421),(1803,886471457437845056170932953120),(1805,14130777953351474946080),(1806,178126320082948),(1808,12987070831176628543513),(1810,11843381705806361255968),(1813,76473450466210052343849105),(1814,1540278906014343187),(1817,106115557081140),(1818,477902286114173899521553211533),(1819,869299744127836317),(1820,11806488233050628382752),(1821,557121078272726585324201902213),(1822,19949194611138482535448580),(1823,108312969494662),(1824,15301525545),(1825,62870636581019528467644549),(1827,5172638446277990141194655717916862),(1830,257506036793989633953746812936),(1831,232759023736076107085114449942),(1834,72845418376549429549342860),(1837,77078097884006443927199901),(1840,14905446628855839596585),(1841,8120999977),(1844,77378373745326616365891759),(1846,16644759672),(1850,38387453479834795660148768),(1853,38387859308204417270284320),(1857,77380144655278989489987729),(1859,15302557817),(1860,31435871731111196889522201),(1863,1117025213370474616),(1872,1265545583842869270),(1875,12987070831177568362525),(1876,132504104681649),(1877,29319919473846178935898120),(1878,15348127970173423058976),(1883,131956026753228),(1884,38385793119740276307787798),(1885,20771540433833348987680678671466864665),(1886,20771540433833349061490185608892751894),(1890,9150242661430939549736),(1891,1720444885033402462),(1892,5192928282312693481398185753829521),(1896,72845455265533977341075596),(1897,77380661420849022000029855),(1903,7674638256168252850309),(1904,77077913394053208803508400),(1905,11806208974138261053457),(1907,9408947495606859612358),(1909,14020088513050138124341),(1910,981886983952621719),(1911,9445872513900143747292),(1912,1148550411634352305),(1916,29319919527919614859411478),(1917,28412966787176825497002004),(1920,7010591510958125006983),(1925,2535588431865492539136796390588438),(1928,990912328840544404),(1933,12986944724889504325663),(1936,9445854497302611009720),(1938,96717644530288697423372305),(1940,52896666541324006669254792),(1943,9335174032860353700024),(1944,1148557007496159389),(1947,1148557009912316094),(1948,77380661294714143680905388),(1949,1035925232349929606),(1952,4612122917624860639254),(1953,1024121),(1956,136905774579814),(1960,10330613566177009647636),(1961,103670074941846170930438166),(1963,9445881516150320775343),(1965,7932955736241568268438),(1967,1108018014988288207),(1968,1148545463832297679),(1973,1148557009375502556),(1975,3579082729299630088217),(1976,9445881514501254660255),(1978,9335178530960543547549),(1981,45943830283361617287807000),(1982,9335174032860353724600),(1987,96725429056282854917668884),(1988,9335137996365948010660),(1992,11363757332347545362452),(1997,9445881516149313994911),(2006,11806488200064943972400),(2011,72845344589573134576918664),(2015,9445881516150992003248),(2017,1860038328989663302),(2019,9408875428115404546150),(2020,13134545706772720951337),(2022,9408663734191356371094),(2023,96718677692073663508422681),(2024,84627611588889214233673734),(2025,119860996194508),(2028,8301958157414907936913),(2031,2150158270771006118245676664365097),(2033,8523251547150365376678),(2037,9408924972660920205478),(2042,11363716799951167463444),(2043,711647912471830561),(2045,9335137998564367016093),(2046,981897982155882520),(2051,6789122479188201341073),(2052,131957436235919),(2053,1468229559052197894),(2056,4686017978110256078873),(2067,1000352269719158940293994381341),(2072,106115691372716),(2074,12618144970096973111318),(2076,1148557009375518910),(2078,1130524467044843668),(2079,1130507972356915350),(2085,75564874335441879613825181),(2091,9408965504507206557855),(2095,1720444884026613847),(2097,1013429776952729733),(2098,1022438075987951764),(2100,10330568530181138620424),(2101,1585320401457225760),(2104,8276094660117651752209828521984032),(2105,8486529194685113376822),(2110,1022632168259496368033604354070),(2116,954848886466486293),(2120,119687567288493311217205314),(2121,132506520756388),(2124,1022421581635739802),(2125,11437373172956055117849),(2126,15089828501747556081668),(2128,1148550411634647206),(2135,609136019573626447386241253544),(2139,15237433991081509568537),(2143,15089914069593136472110),(2145,119688342114800850189107244),(2146,8121016361),(2147,2040048),(2148,11806353092076257017881),(2153,38388006882169101775986713),(2154,11363649245956354228265),(2157,11363757363134139375652),(2158,2150098845719447346883892655210500),(2161,14905541226988472623148),(2165,9408924968811890991249),(2167,114852565098911131977089069),(2169,1648386740299874367),(2170,119687567144357779625852969),(2171,14020088509751603241019),(2174,55617340012335922936791142),(2176,11363649248705133256724),(2177,114852565098911131977130029),(2181,633902378359595188227398795423),(2184,115461676867485035196833886),(2186,1148550411634393254),(2189,1040432129908023431),(2201,9445881521099398504638),(2206,16643981408),(2207,98530332310453589293457414),(2209,14905446628856175190060),(2212,9408924972108949561510),(2218,107598678076772488547999780),(2219,140200551743647),(2229,107598678058758090038738980),(2232,5608458752490387791896),(2234,10330320810210796642311),(2238,105015642783903),(2243,981897982155915292),(2245,77380587377136758250930350),(2247,8264965591174996852832),(2248,132506654990502),(2252,76473450434699699634307231),(2258,549700692219197856098387468438),(2264,9150409306713055330424),(2269,1121528813467394217),(2271,428359293447726618612752400430),(2274,74357830281905344559308966),(2275,9150598491985956544632),(2276,9150598490336890331256),(2279,9150598493085333971064),(2282,9408956492908697215096),(2288,255044968012293734397450125334),(2292,9408965512752537133215),(2293,631422266376491898638158921885),(2297,11363649242107861958661),(2305,74356280539203979342659716),(2306,1035927981732978822),(2308,28317999314527931696611639795903146108757618139158),(2310,8523220018653901873302),(2312,10330568530181138620436),(2314,262474421489161483201370275844),(2317,172881056005580874663032708443925809012742),(2318,314470018906806646047871598609),(2320,596757225156310956348273844374),(2321,5192923331154859071525899773665367),(2333,9445881522749001294014),(2334,10330613552982870097937),(2351,8412724196295184293984),(2355,8412471985919958523928),(2366,9408979020801432281245),(2370,72845455265533977341075592),(2371,41210530509533317509903960959219826808),(2375,9445872508950931685533),(2376,633902378470284639525328380024),(2378,8264843959344669401113),(2380,1139540462795194525),(2381,63473212966837899587181743815665393708),(2384,60147527905544420282515464),(2388,12986944728737727643665),(2401,614073573708567749238702841976),(2407,702645111263600673),(2414,240188780588150954005828599833),(2416,8412471989218493407262),(2427,8486529178192438960152),(2430,124809201172684),(2436,16711942240),(2439,15033368672),(2440,96717939678192776861974537),(2454,66498779238544706290983045)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2728372 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3cec13680a10185 0x25e8c780890276 0x2eac17788511049 0xd041c883a105ca) (w 0x2f2061c4730f5e 0x30c0f0cc61114a 0x2b3c3b78aa30372 0xd0404b83910742)) (q (w 0x22408184730f5e 0x212204bc13d231e 0x11cc04b839d0582 0x274c4cb89ef231e) (w 0x8a45e140978f5e 0xb041c8825718c2 0x11cc3d78341073a 0x15fc307840a8187))) (q (q (w 0x25ac496809921d6 0x36fc004420788e6 0x192c41b809903f2 0x180c2b6867c8133) (w 0x1d0c0f041f98012 0x40c3258f7103f2 0xbf471d833083c3 0x8ec6308b450152)) (q (w 0x40c1b982350046 0xcc403a8e3a83f3 0x229405482fd1a1e 0x67a054c81503f2) (w 0x3184452808f0cee 0x11ec08180a923d2 0x192c04c8cb903c2 0x1d44cc408f839a)))) (q (q (q (w 0x67c1b284b70066 0x23c00486030122 0x40c0618341070e 0x4d410380991972) (w 0x25c32587af0276 0x7c40eb81e30016 0x11ec0e680c903da 0x38ec4cc403388e6)) (q (w 0x2d6417981c7135a 0x2640198391215e 0x4d406182070206 0xd0432584730276) (w 0x78c00580970f5e 0x3240f681f103ae 0x27aa019c47b039a 0x25c019808f8b8a))) (q (q (w 0x7c40eb81e30016 0x11ec0e680c903da 0x3b7c2f5832e8067 0x20dc33c9009139e) (w 0x1ebc1588da91236 0x5cc35040918c96 0x273c30585ff230e 0x34c423a40998556)) (q (w 0x2c3c27140a9855e 0x2a404c80908187 0x24600884730c96 0x4d404890eb13b1) (w 0xcc13489c30276 0x75c0f1800b012e 0x11ec06481ed03e2 0x2c7c37f400b839a))))) (q (q (q (q (w 0x2c7c4dd800b0c96 0x24600580338c96 0x183c083903d20ad 0x2248318025155a) (w 0x166432589990a8a 0x11cc253834102f2 0x7b423d864b163e 0x2c7c49680911376)) (q (w 0x192c2398179026a 0x2c0e68341025e 0x940eb89f4804b 0x19dc1ed40919376) (w 0x2cec0ca82b10ce2 0x3ec45287e10052 0x164407e87f5125a 0x7341a08091073e))) (q (q (w 0x24600580d50f5e 0x4a477682ab042d 0x3ec4528dab032a 0xd041cf80fd0fea) (w 0x14d204bc0d50f5e 0x14b430980930ae6 0x207c20d8eed14fe 0x35643c58bfd08d6)) (q (w 0x50402980550d8e 0x1cc437b8837012e 0x2c3d781cd0122 0x2da459c4055804a) (w 0xd048a486df2406 0x24612f839d0f5e 0x2ff42cc8229151d 0xe74253809117b2)))) (q (q (q (w 0xdd202ac00b00aa 0x11c45fe88a5162a 0x36ac1ba4091870a 0xd043fa88a515ee) (w 0x24e0698cdb01aa 0x154c1eb84e50d7d 0x45c44d040979052 0x191c0078fd903aa)) (q (w 0x229439f80970c7e 0x24c1c38b450836 0x4ac06b8cdb0122 0x11ec1a0805501a6) (w 0x2c06a87af039a 0x7444d04055804a 0x153c4cf409183c6 0x17244e740938122))) (q (q (w 0x9402a809303a2 0x25c1638092812f 0xbb202ac02500aa 0x20dc59d88dd0cf2) (w 0xd043fa8f39114a 0x25e0448cdb01aa 0x5d439e87dd1051 0x2240b681950c06)) (q (w 0x20dc26c8eb68133 0x20a441287db07ae 0xe1c04c88a50e7e 0x3d0c7bd4097812e) (w 0x20240eb8099937a 0x24432f800b0002 0x24601280550266 0x20ac05f8bfd012d)))))) (q (q (q (q (q (w 0x26844f481ad0206 0x4e409f80930122 0x9402a81330c86 0x2c3d781cd08f6) (w 0x27bc0eb89b2804b 0x4cc09e8055987a 0xac2bb8aca8123 0x2b343ee81b7020a)) (q (w 0x49c0dc8e470b9e 0x2243b781031546 0x7c44cb8acf231e 0x40e6847b03da) (w 0x9402a84730122 0x499c3e040978016 0x11cc2538097137a 0x2c06a800100aa))) (q (q (w 0x11ac0ba4097804a 0x36ac4fe81951c8e 0x3ec0948b3b0c3e 0x1fd466d88a5161a) (w 0xe7c0958c1301fa 0x11ec1a0809711ee 0x2c06a8001039a 0x270a048c0250122)) (q (w 0x274a04bc1eb03be 0x23dc04b8c6b03a2 0x9440483770292 0x4a544d940978122) (w 0x24404b80a9a59e 0xcc0544025804a 0x24b2019c00b0126 0x22942cc8165017a)))) (q (q (q (w 0x192c58f81c5234a 0xd042398179241a 0x2440eb808e8123 0x2640e6800b004a) (w 0x2c00088090cbe 0x26ba048c03302ee 0x116466b8ffd0c32 0x26cc62481f3130e)) (q (w 0x1540e6859b02ee 0x40c0a18aa28127 0x22c565884512ca 0x7b40f8899708b2) (w 0x166c63088a50126 0x1542398179241a 0x7341a080330122 0x164a019c00b004a))) (q (q (w 0x2461cf87af01fa 0xcc1cf87af0b25 0x27a2049c47b004a 0x3fc079801103a2) (w 0xe7c2c880910126 0x2c012803311ee 0x45f2005c47b0682 0x461a089d112e2)) (q (w 0x174c0ef84f9159d 0x9425289f6804b 0x27a2012c12f0292 0x1b0a019c96503be) (w 0x497c09640919fee 0x7440ef807b0ede 0x2440128be30266 0x4bc098812b0066))))) (q (q (q (q (w 0x4b843dc407b8ba6 0x27c40f5879b01b2 0x244012807b13de 0x4c4095803317c6) (w 0x274a012c5d3025e 0x3ec2d0899703ce 0x1cc011878917be 0xe7c0e680ff02b6)) (q (w 0x2592019c0250ba6 0x56c639801108fe 0x3072039c39f01fa 0xe7c803407b8f52) (w 0x274c0f389970127 0x734012803300e6 0x2a8a039c5d308f6 0x174c4f780730202))) (q (q (w 0x25e0f58bb680e7 0x7340ad807d0b41 0xe7c0128073012e 0x4423f896a80fb) (w 0x31cc03e80930122 0x1cc0f9809702b6 0x174c23d839f039a 0x401a008c033004a)) (q (w 0x77c04889d301fa 0x9400881a103a2 0x460e6839f0ba6 0x9602385bd1361) (w 0x68402a847b0016 0xce04781d70022 0x11bc71f813b1e01 0x2c3446385a30f12)))) (q (q (q (w 0x1e1c1a0860f0a3a 0x1cc429893280e7 0x4ec271407d8066 0x11e02389b08123) (w 0x340c1857516e5 0xe3402581ff0382 0x2743c387830a46 0x2fb42b384128127)) (q (w 0x45f4234841b179e 0x7b44c98093071e 0x1f404884e3008e 0x1e1c3da852300e6) (w 0x2c0e6847b0f06 0x1ce01981770022 0x243409d8d6716e5 0x1f8420d808b108a))) (q (q (w 0x38ec0ca407d8682 0x2ab2049c08911ba 0x22404988a51da2 0x4ec09a84e3121a) (w 0x5dc03e917d106a 0x25e0258b7280fb 0x7344c9857b00f9 0x11c0f680730066)) (q (w 0x1f623d800b0022 0x350c23782c117ad 0x1f428e8b0d06de 0x1f603980330682) (w 0x20d48be8b571d0d 0x1cc03e813d0b6a 0x7c44cb40338066 0x7cc4d94073930e))))))) (q (q (q (q (q (q (w 0x213c4a8407d83da 0x3d0c6a4879d064a 0x2663db834112c6 0x22c04c81f11545) (w 0x27fc8be8b0d0fc2 0x1ed409e8137106a 0x2c0e6847b0682 0xcc03e807300aa)) (q (w 0x2c3455140998022 0xb3205ec34113fe 0x2a8c58685eb0142 0x1f84044917d0722) (w 0x2f48c78103143a 0x2ce40ac40bd8682 0xd048c78103143a 0xba44ac40bf8f66))) (q (q (w 0x45f445289ad071e 0x28743f08bd11672 0x2562064c3410206 0xc64237896513a2) (w 0x2a8c5668b0d118e 0x2b4405f80c90682 0x11c0f880bd0ede 0x1f4039809908f6)) (q (w 0x2c019801100aa 0x2fb46cc4033839a 0x2294045896510ba 0x45f4234810301ea) (w 0x183403d839513fe 0x11e1a08acf0f52 0x1a46cc8dcd10b9 0x31244528b570116)))) (q (q (q (w 0xe544ff917d0206 0x26f43d4860d00f6 0x7341a0804703e2 0x15401981770016) (w 0x11e008807d00e6 0x22940118f290721 0xdbc1b8808922fa 0x258c3d4806992e2)) (q (w 0x5dc1a089bd1892 0x1ea408180688133 0x2640f88acf231e 0x1cc023813b026a) (w 0x7341a0805500fa 0x3b7a023c0330022 0x46c2034c0a10af6 0x26617480690ba2))) (q (q (w 0x287404489ad0189 0x46c48e481dd0206 0x1e543c187a90a46 0x11bc05080990722) (w 0x40c04940998682 0xd0458688a5121a 0x24e04c81350276 0x2664fb81d71379)) (q (w 0x24c04c81d71021 0x4401981cd008e 0x24c32f8b748127 0x171a049c033008e) (w 0x26602380330022 0x2640f685d11335 0x24e02380330126 0x266c03d851d1325))))) (q (q (q (q (w 0x24c019800b03da 0x1ec28e859e817b 0x4400580bd137a 0x32a05ec0930066) (w 0x13c12e8d8b0af6 0x73423d892d0096 0x229442e80f50206 0x11dc6d580968097)) (q (w 0x211c8dd8f2104da 0x229442e804b0afe 0x1ea403d839513fe 0x73423d83410002) (w 0x2f404980470016 0x473c0468b728097 0x21a48be8c4713a2 0x2732027c57f013a))) (q (q (w 0x9b42918ed1011a 0x7fc0ee87830f0e 0x15fc41a8c29071e 0x2f4c54b407b809e) (w 0x11bc8be88a50fc2 0x27dc57c804f00f6 0x2f404c81d70096 0x73401980470126)) (q (w 0x276c0f189bc8067 0x2a42e289ce808f 0xcc025c1e30022 0x2a4005847b004a) (w 0x11a027c0110066 0xcc054804f0ba2 0x6240e440338022 0x92027c13d1eb6)))) (q (q (q (w 0x11ec05480470096 0xcc1d080110016 0x185438b818a804b 0x26f40ed89ae8097) (w 0xe84008800b08f6 0x169c556407b8066 0x11ec00580250096 0x2664322804e8097)) (q (w 0x5e457c8665157a 0x3472027d17d0682 0x331456b81990052 0x13c30a841f0b32) (w 0x1c541478fd28053 0x62c42091990fae 0x11ec0258029182a 0xe841ce8011039a))) (q (q (w 0x185403d81ed0066 0x106c0b64029804a 0x2a5a025c285188e 0x3b44452816d012e) (w 0x471c02591cf011a 0x15fc1a0839903fe 0x6ec8e3819a8097 0x22c19288691caa)) (q (w 0x15fc237917d114a 0x23476882b0809f 0x12c8e788691016 0x2a5c8d88285013a) (w 0x12e027857f02da 0x2846b2808d239d 0x24e2bf88a51532 0x28c8d889070055)))))) (q (q (q (q (q (w 0x184c8e391cf03fe 0x3d40cc402b8afe 0xac025809782ca 0xae4cd804f0126) (w 0x138c048809d0381 0x12e0bb81990a3a 0x147427181831a09 0x7fc006404f82ee)) (q (w 0x168c48640918276 0x23404884a9095a 0x59c2b5804f033e 0x5b42bf804b02d2) (w 0x13c0cd404b812e 0x45f40458325033e 0x1e5a025c57f0096 0x70400784ad0712))) (q (q (w 0x23400692fd057a 0x1a43248641030a 0xc6454c80a11aca 0xd0420d88a522fa) (w 0xe140e1404f8afe 0x183c4994069838e 0xac014804f0096 0xe84012807b03da)) (q (w 0xae00581cd0066 0x7b401585c51325 0x1d4283402b80f6 0x5940c380c514aa) (w 0x1924051819100d2 0x3364280404b8af6 0x16640cb8165037a 0x3adc33e808d1a6a)))) (q (q (q (w 0x15ec5fd804b1312 0xac4258025039a 0x2c01480330742 0x7b4015899908f6) (w 0x2e34567400b80f6 0xcc0058aa30742 0x152005c07b03e2 0x2c03d81d7011e)) (q (w 0x7c527400b8022 0x186c304401194a2 0xa668986d4804b 0x2732015c5b7126d) (w 0x141c286801f0b96 0x3f4c01589110a02 0xae28385010a1a 0x1872019c6f50215))) (q (q (w 0x18444f2404b801e 0x1a63d787de809f 0x1ca03dc39f0351 0x7f46b8407380fa) (w 0x2360fa8d3480fb 0xeda047c7a121b5 0x20ec66640918aee 0x2662328ce48127)) (q (w 0x440a04ec0050c41 0x472340a18f3e 0x2fe37c8954817b 0x1c0a062c43b1b3d) (w 0x38dc71a40c98946 0x2b623480ac81a7 0x42a06cc491080d 0xc7408540f38de6))))) (q (q (q (q (w 0x3f618f810a81f7 0x42a07fc22b0215 0xc3c08541018452 0x41e193810a820b) (w 0x42a094c6eb0215 0xeac085412b8dbe 0x4be1d1810a825b 0x42a098c3af0215)) (q (w 0xc4c08541338652 0x4f6188810a826f 0x42a03fc07f0215 0x1c4085407780ee) (w 0x506117810a80e3 0x42a0a1c39d0215 0x964085415984ae 0x5a612d810a82b7))) (q (q (w 0x42a0b6c2610215 0x1e4085417384be 0x5d6144810a80f3 0x42a0c1c28b0215) (w 0xed4085418584ba 0x6260e5810a830f 0x42a0c5c2970215 0xa740854191852a)) (q (w 0x42e14c810a832b 0x9b20cdc27304d5 0x9cc11f41a984e6 0x6de139823c835b) (w 0xf0a0dcc2730659 0x9cc1e241bb84e6 0x70613983c0837b 0x1c8a0e1c2730779)))) (q (q (q (w 0xfc433141c583e2 0x7262f9862a838f 0x3b9a0e5c1070329 0xbc40cd41d18f56) (w 0x1cc425586bc8337 0x75649384af125a 0x75e0b9812f071d 0x756496812b03a9)) (q (w 0x76e083812f0939 0x7760f68c971201 0x1bf20efc7a51409 0x22fc133830d0bee) (w 0x39442b8c9b10c2 0xfc4014899101da 0x3f3c16d87a103e2 0x7563d581d48053))) (q (q (w 0x243401585cb0a05 0x7560ea89268057 0xd720f0d06b2429 0x5e0768153002e) (w 0x54e57d80051561 0x54c0f3cbe50f79 0x72e09781ca82a7 0x125a0f9c4e10b65)) (q (w 0x4dc15841f98262 0x147413c41ff81fa 0x85e68a8ab2840f 0xcca0a2c145137d) (w 0x9fa114c4d702da 0x4814040422b8242 0x20740ca422f84de 0xac211ac38f072a)))))))) (q (q (q (q (q (q (q (w 0xd1c1c7823b82b2 0x9ba11eca9b17fa 0x8c45cf423f81fa 0x5cc095819484af) (w 0x96e458845284b3 0x16aa12ec3e91fe9 0x280a12fc5ad0a82 0x3cc7be42618f5e)) (q (w 0x1c411a808084c7 0x3cc0ef4235830a 0xe44471818a83bf 0x1c24110868c84cf) (w 0x1c2468f82698f42 0xea2135c7a107f6 0xd543f7426d8c5e 0x1dc449e8b2d0d1a))) (q (q (w 0x6a2139c77b0eee 0xc8c1308ad900a6 0x125c04c81071d52 0x3fc085405388c2) (w 0xcc0c281ca8133 0x1cc411440ff80e2 0x18c411b410b8066 0x986080818a8453)) (q (w 0x9e609581692389 0x1a8a142c031036d 0xaa144c1290462 0x26007800d0012) (w 0x3082006c10110b5 0x3e0a18185027e 0x360a1841d0019 0x2209fc5db0bb9)))) (q (q (q (w 0x28c004428b9b7e 0x1f3419e83ca852b 0x22fc44588b102c2 0x40411f4161861a) (w 0xa5e09b826e847f 0x6461c588e30321 0x1b2c552809d1265 0x2ab45538beb0f82)) (q (w 0x15f4327820a8533 0x149c3b48d5f0012 0x10a439c8f57193e 0x20e47df8b551c66) (w 0x103c0178ba700de 0x1c403c81d4853b 0x22c07d80cc8557 0x1e2c82b40fb83ea))) (q (q (w 0x652157c7ab04f2 0xaf6095813702d2 0x3d84158834b03a9 0x8c432e86d704f2) (w 0x1eac40486830da6 0x9820eac10b0256 0x3f8c2358bfd03fe 0x4ac1a0814302e6)) (q (w 0x2ab40ea8e8684c3 0xdca0eac29917d6 0x32d214cc1031b0e 0xb061bd84430892) (w 0x1632060c41b0181 0xcf412d42c78686 0x269a12dc37f06fa 0xdf2164ca4900de))))) (q (q (q (q (w 0x66a067c33f019e 0x26d202bd0a100ae 0x4aa20cdca6900de 0x2fac06a42cd8c5a) (w 0x1b3c55386d1154a 0x24ca167c1d50f82 0x2a9416780572072 0x1b3c5538aad0da2)) (q (w 0x2a9a02bc1d50f82 0x181400441d5a18a 0x154c13c8c84859f 0x3b8205ec731017a) (w 0x5cc7f542798256 0xb962db805685b3 0x7d47db82950195 0x210c20c8ce2852b))) (q (q (w 0xbb6099829485d3 0x2f22177c1591b35 0x11420d3cd2b034e 0xd1c11d42e785ce) (w 0x8ee1c9838f0566 0x221c5f788f10ce5 0x1dd470b42f39102 0xbd649c894d130a)) (q (w 0x3a3c6e082ed1335 0xbde7508f5085db 0x1eb461f8d090c99 0xc3e2df8e6c85fb) (w 0x438a188c1190995 0xe4a11dc42f0476 0xc4e8be82b1068e 0x1a6a18ac65b1549)))) (q (q (q (w 0x3bbc3c58f89050a 0xa1641d86e70e1e 0xc5e50f8cf1138d 0x2f2218dc98d0901) (w 0x4bc734431d87f6 0x34c0cb4105820a 0x7dc07b81650d72 0xfa42248bc881a7)) (q (w 0x13f41bc80db1656 0xfec06d41658232 0x46427e816506f2 0xe3c177849681b7) (w 0x40c48c54119825e 0x1fc0e587d302b2 0x4bc08380330afa 0x1864303800882cb))) (q (q (w 0x26603c8098832f 0xbbe66f881905f9 0x24e433481710cdd 0x221c4448b2d11e2) (w 0x19aa0b8c7a11102 0x117c0e042fd8aba 0x283218fcc771d06 0x9ba18fc31f03fa)) (q (w 0xc42190c18b1b6a 0x7c455889eb07e2 0x3f404c4323866e 0x295c13a8ae88133) (w 0x9d63178cfa81fb 0x18e458887ff08a1 0xc9e31b8b2516a2 0x301409083372411)))))) (q (q (q (q (q (w 0xfe4593893916f2 0x219443f888907be 0x3ac0f284df0f46 0x1c4ed8acf15ba) (w 0x2bfc5578f310efa 0xcdc539880915e2 0xca61878abf0242 0x393a0e3c1c702a1)) (q (w 0x462196c1f107de 0x305a08cc1070082 0x5ac158432f83ee 0x59c2aa80ac82d7) (w 0x7dc22f832b1d52 0x2fbc8f984c2815b 0xca4440887f1602 0xcdc07580df09be))) (q (q (w 0xcc61878abf14b6 0xcec00b81af0239 0x25bc43f88c511b6 0x2824028898512fe) (w 0x1c9c3e48c51088a 0x47ac16b8c9f1602 0x2a5424d8d21082a 0x48419b8af915e2)) (q (w 0xc3c55f89bd14b6 0x2bfc56e86810f46 0x3d0459a831c8667 0x14dc17681ef19aa) (w 0x2be45788a950a12 0x2afc4de8a5b0242 0x36bc5e4431d861e 0x5447a08b3507f6)))) (q (q (q (w 0x18bc3e4812119aa 0xce662884450896 0x266c2be80d31be5 0xc740cb833903de) (w 0x2b740838af1152a 0x112c31787c9000a 0x20e45808c51088a 0x2afc57c8bf315fe)) (q (w 0x34e52d89bd061e 0x217c46c8c650751 0x23140d788b9023a 0x3b407284c312de) (w 0x112c31787c9066e 0x1d2219dcc51088a 0x15f40d892850e4a 0x34c0f7899b1b82))) (q (q (w 0x111419d831d0672 0x1f24628862f0896 0x2bc454a88391602 0x26f452d830f157e) (w 0x2b74083803315ce 0x2fcc57f81f7000a 0x314458040d395f2 0x34c199842f08ce)) (q (w 0x276c5f981f715fe 0x2afc0028add0662 0x2b9c4de8a5b061e 0x2be453981070066) (w 0x34c13f8adc81a7 0x48457c8aaf000a 0xc3c55f89bd14b6 0x3142069d13d15ce))))) (q (q (q (q (w 0x376c24d8b01085e 0x7dc57f8c4b01b2 0xcc62be8df28363 0x7bc0cb899b0d72) (w 0x3e4419c831d07be 0x37c4ed8af1152a 0x2be4557800515ba 0x1114225862f0f92)) (q (w 0x26f41878abf18a2 0x7bc8ba431d94b6 0x25ec9428d208667 0x266c1768dc10afa) (w 0x384072885f0666 0x5c0d788b9063a 0x89c4b7887f118a 0x1f24628844b088a))) (q (q (w 0x41c0d888391602 0x48419b8af1152a 0x2abc00287a10dba 0x37c4ed81f715f2) (w 0x26f41098aff14b6 0x125200bc30f157e 0x43544cd83df0656 0x10bc43f88c51946)) (q (w 0x20e45808c51044e 0x2b7400b81c11896 0x2abc4ed800503ee 0x296c090833701be) (w 0x2bfc57c86dd137a 0x44f41878abf0426 0x72a00bca7301a6 0x46c4069c15900f2)))) (q (q (q (w 0x29cc22f81191b36 0x4d402641198066 0x143c299823d1b52 0x36fc74789cd0e92) (w 0x2ed45808a4d0f5e 0x46457f8a310bf6 0x2afc0ed849707be 0x41c019845f061e)) (q (w 0x2b743d18a73025e 0x1c72026c9db000a 0x210c5808aff0c5e 0x276c0f2804d1072) (w 0x26f400b8a7315f2 0xaa026c30f157e 0x134463832f01a6 0x4bc083803308be))) (q (q (w 0x5c5398af901fe 0x37fc4b9404d955e 0x22042af830307ce 0x48f47558e4d18fa) (w 0x794075821d00ca 0xf7c02d8c7c81a7 0x4662be8e83063e 0x4644cd922301a5)) (q (w 0x2afc22f8af915fe 0x794075821d061e 0x63c60f40d3937a 0x224c032915508da) (w 0x31f412a8941110e 0x2cdc1fe88cb119a 0x8740f28b8301d6 0x10406941198f46))))))) (q (q (q (q (q (q (w 0x2afc54a811915fe 0x29cc57c89bd061e 0x13457386cd002e 0x266c2be876681a7) (w 0x455491e87270e0a 0x2d444a088871412 0xd5c46288cb119a 0xc3c55f89bd15f2)) (q (w 0x13f208cc21d0f46 0x2c745c0909d0e52 0x19459a86d5242a 0x1f2410e87a303de) (w 0xcc44cd418f8c5e 0x3b4072818f0363 0x2a5424d83df0232 0x7dc57c89bd15e2))) (q (q (w 0x2a1a08cc30f157e 0x7bc03280ad0226 0x3aa4246899b1016 0x72e22f82ff0656) (w 0x3840f7806518f9 0x12cc6f9903d1336 0x475441081971d1e 0x1ce452687af1b7e)) (q (w 0xf7c6908b011eae 0x312c0e5849b0232 0x87436689bd08be 0x231c0fb800515ba) (w 0x46657c8bf315fe 0xfa418183271791 0x31f4726887f1b5e 0x72e03281ef247a)))) (q (q (q (w 0x2d4419382f50df5 0x91c14088a7115e 0x72c076818f07d2 0x7bc0328b83166a) (w 0x9ac317821d0f46 0x63e34086cd0f92 0x266c2be832b1be5 0x46441c8b01031e)) (q (w 0x276c5f988c715fe 0x2a540028add01a6 0x29cc57c89bd15e2 0x2b9c00b83770342) (w 0x2abc026830f157e 0x96403c91b0809b 0x117c083812f03ae 0x3d7c571802681a7))) (q (q (w 0x2b40b390992362 0x312c06c849b1d52 0x7dc3d986dd08be 0xc9c0214027800a) (w 0xfec3bf8b2516a2 0x31f448a887f07d2 0x2cd4032821d247a 0x10e31787c903de)) (q (w 0x1ccc39a92870561 0x3a3c0b387250eca 0x1b744bd8199033e 0x2cf422e40d9800a) (w 0x1244690873504ca 0xfa41fd83a68233 0x2ed41568b8b0a6e 0x38406c85f1032e))))) (q (q (q (q (w 0xddc57881ef0086 0x34c0fb87a10d4a 0x9c08c800515ba 0x1f24317872113b6) (w 0x84c57f82031602 0x1b741878abf137a 0x2be45398017009a 0x1c844ed88c70362)) (q (w 0x80c58087c90c5e 0x2be453980170dba 0x26f4026821315fe 0x4a82021c30f157e) (w 0x1af408981ef00ca 0x2b44cd81672132 0x10c1958ea90eaa 0x1ecc22f80270232))) (q (q (w 0x1f24317872113b6 0x2bfc36e82031602 0xc3c55f89bd0426 0x29cc00b804d01a6) (w 0x5e89e8aaf15f2 0x106430d8105251d 0x74c58040278082 0x10e1878abf0652)) (q (w 0x47438380ed1421 0x93c13484c901b6 0x2c846968639089e 0x302411b86ab0346) (w 0x21fc49e8b27164a 0x18c40ec811b1102 0x3ab2026c681066e 0x1c1c43782730abe)))) (q (q (q (w 0xdc69685ab0bee 0x18c45928c090d56 0x544072801502aa 0x2b60ec811b009a) (w 0xea42fb82d110dd 0x540aa8631006e 0x313a069c1d90236 0x112408e83fb0442)) (q (w 0x249446d81a32136 0x2b4462892f01a6 0x1340a8801501ca 0x1456e87a30086) (w 0x2bc454a8337155e 0x26f40ec811b15f2 0x2afc573801713ee 0x5941054043861e))) (q (q (w 0x2abc02080271a7e 0x9e539812f15fe 0xf7c24b84611601 0x88c393835f1412) (w 0x41ac2ad92150ed2 0xc3c55f8af10cda 0xfec0d340418f42 0x20e4580835f0222)) (q (w 0x13243d08a950082 0x18c483592150446 0x3b41878abf15e2 0x18e4227906b242a) (w 0x2d4449c8b211696 0x21fc4448bef164a 0x76408d8af11102 0xcc4fb8631137a)))))) (q (q (q (q (q (w 0x4bc55f8ae7020e 0x10c52d802714e6 0xc3c57c80170cbe 0x1c844ed404195ba) (w 0x2afc4fb8631137a 0xc3c00b865f004e 0xb2c47f404d95f2 0x9bc4cd8241040a)) (q (w 0x3b40a7805b00c2 0x13459a92150026 0x18e422785ab0eee 0x76408d8af11642) (w 0xcc4fb8631137a 0x4bc55f8ae7020e 0x10c52d802714e6 0x2b7418780170cbe))) (q (q (w 0x10657c80050082 0x18c44de8ba313b5 0x197c0138abf13ee 0x1361878af9002e) (w 0x44469583fb21dd 0x2b63d087c91412 0x20e43d791eb00a5 0x3d0483580ad1602)) (q (w 0x2cb44978983009a 0x10448e8b2518ca 0x46c54a800515ba 0x27dc31889bd03b2) (w 0x2afc57381070066 0x296c0138a73025e 0x2be400b865f0086 0x2caa013caaf061e)))) (q (q (q (w 0x32bc21785e91912 0x65c16987db2266 0x2e5c8f589cd0ec6 0x20e436287311f7e) (w 0x2abc58089db000a 0x46c52d848901be 0x5c4fb89bd03b2 0x2be453981070066)) (q (w 0x2afc013821315fe 0xb2c0ce4041861e 0x65c690903101ae 0x11747f1839501ee) (w 0x2ebc1a48aaf13b6 0x62c58080791d8a 0x5cc10182592322 0x2bfc020812f0f66))) (q (q (w 0xcc08380270426 0xc3c55f8a7315f2 0x73a013c01713ee 0x18c408d8be117b6) (w 0x250c6f7899a8083 0x1c14818915505d2 0x10e30d8ffb082e 0xea45a587070a8d)) (q (w 0x24f45928fc922aa 0x1e8c440887f17de 0xbec690404d843a 0x14e1958ce30ece) (w 0x1f2431d8b3509f9 0x14c41c8f411602 0x32c04587252062 0x15f41958205019a))))) (q (q (q (q (w 0x1c04016805b1336 0x10c57f804d02aa 0x296c5c1804113b6 0x9fc34086cd043a) (w 0x2abc0028add0f46 0x2be45788a9515ce 0x26f40ec811b14e6 0x2afc00b89f70c62)) (q (w 0x371a020c027061e 0x125c4cd842f00ca 0x3bc439891eb1832 0x2c044ed80051072) (w 0x70424480df155e 0x26f40ec8a7314b6 0x1b74013801713ee 0x1041098aff15f2))) (q (q (w 0x2fa021c30f157e 0x36bc5a880511b06 0x1cd40b5404d90fe 0x273404587250eca) (w 0x8140488537019a 0x266c27e857d0656 0x554380802d00b6 0x1456e8b35009a)) (q (w 0x2ebc7a08aaf13b6 0x10c1018b010f92 0x1a9410986dd15fe 0x76431880270082) (w 0x29cc57c8af1152a 0x2afc00b89f70236 0x5e89e89bd061e 0x2c044168d092521)))) (q (q (q (w 0x106234904a804f 0x71a021d1d50841 0x17dc0b8405383e2 0x28b48a181551206) (w 0x2bc454a8a5b0242 0x26f40f8830f157e 0x154c35f4091802e 0xacc048817308e6)) (q (w 0x18b4157891b0562 0x2bfc09586250c4e 0x1cc41878abf0426 0x55a056c7ab15f2) (w 0x7c407585fb02e2 0x4841838cbc817f 0x26f40f88a5b0122 0x18b4313801707e2))) (q (q (w 0x582048c30f157e 0x2fbc59680e5035e 0x1a5c46989cb05be 0x48404f843b1d72) (w 0x1f241f887a1066e 0x33621a90dc8197 0xc3c55f862f2279 0x35e0b9922081a7)) (q (w 0x382452d81211981 0x2b7431887a313ee 0x365c4168005159e 0x26f41878abf155e) (w 0x276c312801715f2 0x37f206dc0d31602 0x307c71080b50a36 0x178c449893511d6))))))))) (q (q (q (q (q (q (q (q (w 0x18b42fd80bf10b2 0x2fe07583ef0c4e 0x11c06d8aff227a 0x2afc5788a9513b6) (w 0x36e4de8017061e 0x2c04318842113ed 0x365c30d8275159e 0x189455f8aff155e)) (q (w 0xfc43d082f281bf 0x34ea07bc1710bee 0x326c84885f7045a 0x32842b5410580c2) (w 0x4144cd81f51be6 0x544089811f022e 0x296c46380f702ae 0x18945788a9519aa))) (q (q (w 0x18b431381f107e2 0x5c55781271d1e 0x34c58089bd01be 0x2afc31889f701b6) (w 0x1aba082caf9061e 0x133c775808f0d12 0x256c84e8a3d054e 0x13f490a83052286)) (q (w 0x3f3c2428ee31206 0x2c9460488f10bee 0x221c0b88bef165a 0x7c41f8888110fe) (w 0x17dc3a241118d02 0x427408ec4fd0233 0x2b4573811102aa 0x1e845788a9505da)))) (q (q (q (w 0x18b431381f107e2 0x27dc0698b01024e 0x1456e8abf0c62 0x36c06f8017155e) (w 0x3940768af9061e 0x1212056c9bd020a 0x23c42fb808f1fbe 0x2204443817117de)) (q (w 0x1cdc608412f87e2 0x2e54289878f139a 0x554016811309fa 0x6f410e8091025e) (w 0x11ec5788a95015a 0x18b431381f10c4a 0x27dc0698b01024e 0x1456e8abf0c62))) (q (q (w 0x36c06f8017155e 0x24657c89bd061e 0x1e8402e83790239 0x23ac2fb8a6e815b) (w 0xbfc1bc848509fa 0xbb414a805f043a 0x24402d80ad1336 0x49c56e8e8f020a)) (q (w 0x18c44fb8aaf000a 0x2a540f886270c5a 0xfc44de8abf15e2 0xc3c57c80db01be) (w 0x44f40698b01002e 0x1c6c31480c680bf 0x24d4475866d20d6 0x264446288cd17de))))) (q (q (q (q (w 0xfbc63a843f086a 0x1456e80270f46 0x2be45788a95155e 0x296c08f80eb008e) (w 0x46c4fb83ef181e 0x5c4ed805f065a 0x9e4de830f157e 0x2bfc2fd822d1d4d)) (q (w 0x5c1f7805f004e 0x44f44de89db01d6 0xd9c2eb82ec804f 0x19a438d81bf016a) (w 0x23ac0ab866d20d6 0x23345f78887126a 0x27dc21f8991118a 0x374c01e8c75023e))) (q (q (w 0x9c0bb8af1152a 0x2abc0028add0f46 0x5c0f88a9d15f2 0x17c1878abf137a) (w 0x42fc386868c8123 0x16a41a8872b0d4e 0xd9c2c1813f20be 0x2c945a889390cd2)) (q (w 0x220443f8889127a 0x3aac0ab855d0abe 0xfb40f886810f46 0x145c59284d4818f) (w 0x4844138887f1b5e 0x7c408d8c590882 0x36e0998df281a7 0x3aac063855b1336)))) (q (q (q (w 0x2be40028add00be 0x27dc463809103e2 0x2a54578817701a6 0x152452d8aaf004e) (w 0x2afc57f821315ce 0x31e4de8017061e 0x175c605921b05d9 0x9b4835866906ce)) (q (w 0x36bc5928b511272 0x2bc454a887f1112 0x487206fc1f102ee 0x217c65a90e30e56) (w 0x36a082c0611936 0x4144cd80db8afa 0x31c06f8151023e 0x17c0f88a9d15f2))) (q (q (w 0x231c04883e107da 0x2bc40bb80d313ee 0x296c5578027152a 0x2bfc1098ae70a92) (w 0x26f400b830f157e 0x15ac8888040818f 0x7d49968df32362 0x9344cd89850afa)) (q (w 0x6f410e86cd18ae 0x34c4fb88c7018e 0x152452d809107be 0x5dc23d8af1152a) (w 0x2b7457380270c36 0x2a7457c8aaf000a 0x84c4de801703e2 0x17c1878abf15fe)))))) (q (q (q (q (q (w 0x374c0908a5a8083 0x2c045c283df24fa 0x5c57c81f10082 0x186c55f805f137a) (w 0x9c1878aff155e 0x2841044041a27a 0x24d44bc8ec70e36 0x2314466886b16a2)) (q (w 0x10fc21a8b351322 0x2a54580803b0f92 0x47c3d086d515e2 0xfc402f81f11ba6) (w 0x1456e830f157e 0x26f40208017155e 0x157407b409195f2 0x7c436a8eab02ae))) (q (q (w 0x1212050c3f10f42 0x23c449c91010052 0x221c4448bef165a 0xa60f883f11102) (w 0x2cd447492151f85 0x9743bc877f16ba 0x45c3d086d506b6 0x7c46e9811f0052)) (q (w 0x2d4336402987e2 0x23345f7893511d6 0x1840148ae6818f 0x2bc405080c72202) (w 0x24409382ed152a 0x9c6e9811b13ee 0xfc41878abf03e2 0x2abc0028add00be)))) (q (q (q (w 0x5c57c89bd0082 0xcd40b98fcc8053 0x284063835b0052 0x2be45788a9505da) (w 0x44c66a8a5b0f42 0x9c5578091024e 0x7c46e9811b13ee 0x5c02083f100be)) (q (w 0xa64de830f157e 0x266c1a3856b1be5 0xa40de8317172a 0x231c04881271d1e) (w 0x296c089811b13ee 0x7c466a8dd3155e 0x11ec57c830f157e 0xfc4013805f137a))) (q (q (w 0xa689e80170082 0x24e41bc80f120e1 0x22246d784cd164a 0x1060aa8b1d10fe) (w 0x2494030c8f30169 0x160426385ab10ce 0x24602d85a309e6 0x25ea050c4d3014d)) (q (w 0x1640da80a5081a 0x2844e686e509c2 0x12ec25491b1030a 0xbb202cc8c70966) (w 0x168c2c48e8f0122 0x2a54020805b00b2 0x7c4070805f15e2 0x9c0148aaf0c36))))) (q (q (q (q (w 0x84c573854914b6 0x5c580830f157e 0x24657c8033137a 0x2862408ee321c5) (w 0x31541a986a722d5 0x38742c1813f20be 0x24d433686690296 0x38945928b51127a)) (q (w 0x39447488eb11e2 0x23f408f86810f46 0x6c2052c0ed213a 0x29424280a105fe) (w 0x2a54048811f10be 0x394076805f15e2 0x7c457c800515ba 0x152452d8027118e))) (q (q (w 0xc3c55f821315ce 0xa455780171602 0x1740824091937a 0x168c2c482ed0143) (w 0x2bc454a805b00b2 0xc144cd40598c36 0x438c16b90c90db2 0x29464d885f196a)) (q (w 0xf8402c8041023e 0x2bc454a809107da 0x39407680e100be 0x7c457c800515ba) (w 0x9c0148aaf0c36 0x84c573854914b6 0x5c580830f157e 0x380c7e44059937a)))) (q (q (q (w 0x24e44a1826d20d6 0x874366824d124a 0x6aa048c1f101ca 0xea401a89251136) (w 0xfb41f080a110de 0x46c220803d0082 0x2b9c048805913ee 0x17c5788a950426)) (q (w 0x1456e80e501da 0x2c0457c8029155e 0x26f40f8830f157e 0x23a40ee4035802e) (w 0x5cc1998bb110be 0x2bc454a8ae7009a 0xf66e28a5b03e2 0x136433855d0159))) (q (q (w 0x2a5401e92150082 0x1b5407280ed15e2 0x1f2459a83f10f46 0x7c41878abf1602) (w 0x1456e805f002e 0x2bfc4de8029155e 0xf657c8033006a 0x217c27e8e2503b9)) (q (w 0x266c01e811f213a 0x3b45788a9501b6 0x2cd43d186d501ca 0x2b7402f81f10f92) (w 0x27dc4638af9000a 0x296c01383f11a52 0x2c0401a8aff1b8a 0x2abc1878abf002e))))))) (q (q (q (q (q (q (w 0x13da01ec9bd0052 0x438c5e4885f1b5e 0x10fc21a803d16f6 0x1f2401d86d5166a) (w 0x7c401a8aff07e2 0x17c00b8af1152a 0x2b743d180e501da 0x26f40148aaf000a)) (q (w 0xc3c55f8b0115f2 0x10c4fb4035a27a 0xf7c93e8a5b0522 0x2afc30d8d09170a) (w 0x9c00b8af9061e 0xf601a89bd155e 0x132483281d115cd 0x273443384b3098e))) (q (q (w 0x296a020c5370aba 0x2b9c7f590b702e6 0x21fc08884c7008a 0x13f40aa8b1d06f2) (w 0x17c42fb8041015a 0x3845788a951e16 0x1b5440480e501da 0xc3c55f81f100be)) (q (w 0xfc40028add0f46 0x68400b803d15fe 0x2abc09382ed0066 0x9c01a89bd0052) (w 0x26454b404195f2 0xcc08580d702e6 0x30443e38b348087 0x273429b873709fa)))) (q (q (q (w 0x1165788a9523aa 0x32d487b8689011d 0x3f3c2428ee305b6 0x23cc4358b2d04a6) (w 0x19b449c8931125e 0x144c27e92150aba 0x22840218ae7008a 0x296c42b8c9b118e)) (q (w 0x44c090811f213a 0x2bc454a82ed0082 0x17c36a80e501da 0x1e8c1878abf03e2) (w 0xfc457c800515ba 0x49c00b803d15fe 0x9c4de8029155e 0x33c46514041806a))) (q (q (w 0xbfc14a4043938e 0xcdc5698c0300b6 0xc4c9618b66808b 0x231c6f98319064a) (w 0x7d40228a5b0f5e 0x49c74787a301c2 0x11ec0de8035004e 0x10410e850b0be2)) (q (w 0xa4557800515ba 0xc3c55f805f15f2 0x7c401e8aff07e2 0x82013c9bd002e) (w 0x300c5698113066a 0x266c18580650086 0x1040de821d004e 0x1456e87a308f6))))) (q (q (q (q (w 0xfc401a8af9155e 0x26f40f8830f157e 0x8600b803d15fe 0x5cc88a88a30d7d) (w 0x9e01987af0e62 0x1e8c36a804d1639 0x48542fb8f0a8083 0x2bc426382d915ce)) (q (w 0x1a0435a40458daa 0xe44a5802715ce 0x17c42fb8dfd0a7a 0x219c020886f1242) (w 0x11458e85af1712 0x3845788a950066 0x1b5401a80e501da 0x2b743d181f100be))) (q (q (w 0x2be40148aaf000a 0x27dc1488a5b0236 0x2bfc1f889bd0042 0xc3c55f8017007a) (w 0x2c945a590d4804f 0xa6440887f17de 0xd647993110b0d 0x247201cc9391262)) (q (w 0x2c8201ac925006a 0xe433680350a72 0x41a427b802d09fa 0x87428585f70052) (w 0x844fb811b004e 0x2bc454a81f10daa 0x1e8c02f830f157e 0x26f4557800515ba)))) (q (q (q (w 0xf457f83f115f2 0x17345578cfb002e 0x47546834017955e 0x396a010c4670d8a) (w 0x27dc23384111016 0x2a02013c6250c62 0xa66ed8a4d032e 0x33aa01ac89102fd)) (q (w 0x36da01cc0690ea6 0x342c5cd403d905a 0x2062020c1eb0bf6 0x1f5461f881f0e6e) (w 0x318c1584045905a 0x1ce47b58a830d0a 0x48ec67c8819132a 0x20b43ea87af2072))) (q (q (w 0x1f34617404d9a12 0x1664818bc92286 0x20c54f8b771031 0x1ebc022804d17fa) (w 0x86c12a4045955e 0x17e8638016809b 0x31c45ce811f0199 0x23e5fa89b08107)) (q (w 0x19a204cc5650011 0x1c401540a188ae 0x29ec27e407980f2 0x22044988947005a) (w 0x18dc0f680ca805b 0xfc469490d30492 0x321c00b40a58242 0x48459540a7861e)))))) (q (q (q (q (q (w 0x1443568e00815b 0x5a028c62f164a 0x24a498440b58d1e 0x236446d8c65130a) (w 0x29c05a8017013e 0xf47e389f2813f 0x2e12063c42f0872 0x30944eb83df0c36)) (q (w 0x7c468480c718a6 0x2ba40278aeb1e92 0x5c000830f158e 0x31e053812100be) (w 0x2bd43ed82110011 0x3cdc41187370566 0x189c31688251b46 0x10bc21884370c4a))) (q (q (w 0x17c0f880ad1636 0x29c09080170942 0x3362e580168197 0x3e1c312906b1791) (w 0x23c449c803d01e2 0x10c421b8bef164a 0x221c44484c9085e 0x32c056888110fe)) (q (w 0x484250805f1ea2 0x5c3d281f1014e 0x2984012928e807b 0x552056c7a5113e) (w 0xfc16e88c10162 0x21fc1f683e112be 0x28cc188812525ba 0x2b44f5827b0872)))) (q (q (q (w 0xf407680e52112 0x2aa45518ab303e2 0x17c06380cd1562 0x27c0908337016a) (w 0x368a01ec017014e 0xfe312862d237e 0x944492806110dd 0x32342d78b1d10ce)) (q (w 0x242899215007e 0x10bc21b874b1b7e 0xefc7a080ed01ca 0x7c402987a5145a) (w 0x2aa45518ab30646 0x1f8c1f880cd154e 0x128405a805f007a 0x4053809f0242))) (q (q (w 0xb5400b403d802e 0x174400b403d807a 0x4b43e2403d807a 0x17c079803d0f52) (w 0x484124403d802e 0xf441d88d705aa 0x2d400b80a700be 0x2b240528a52807f)) (q (w 0x235c01f81f103c6 0xf4423883b016a 0x324c00b80a700be 0x17c00b803d1066) (w 0xf441d88d6807f 0x2a9a030c01700be 0xa9204fc0010b96 0x23cc4c184850c66))))) (q (q (q (q (w 0x219c2d7892518ca 0x14c07680e5242a 0x2ed42fb86d50f92 0xec21a83f10f42) (w 0x4c01540538c5e 0x8ec1c9885f0692 0x44c08b811f046a 0x3345548a7900a6)) (q (w 0x3cc317803b085e 0x184053812d0f52 0x2d402f803f013e 0xf44239309002e) (w 0xc4a01dc05f002e 0x375c07d9285231e 0x1cc099857d00fe 0x7340f880a900aa))) (q (q (w 0x211c05a81490076 0x4b43d4805f007a 0x20cc6498017007e 0xee02f8017007a) (w 0x9fc532800514d1 0x8045358a490242 0x29c02f80170002 0x172c027403d8076)) (q (w 0x5c000830f01fa 0x29c2a482d4807f 0xec01e803f002e 0x5a01ec017191e) (w 0x8ac18a403f813e 0x70c01e80a71566 0xec00b805f0402 0x293c066803f0292)))) (q (q (q (w 0x3894495403d819a 0x20a01fc4fd10be 0xcb46868cff009a 0x15631781f107de) (w 0x47c2fb909d007d 0x2ed436a804d022e 0x7c43d083f100a6 0x323c00b403f8c5e)) (q (w 0x2e742f8828480a7 0x2ac48718e610566 0x2a9c5548a79007e 0x7c406680170002) (w 0x29c01d862f00be 0x2aa030c0b5086a 0x24d43bc876d0f9e 0x389418d8c1b17de))) (q (q (w 0x18447488eb11e2 0x2aa4026885f1256 0x2a9c27a82e314f2 0x7c406680170002) (w 0x29c01d862f016a 0x12f454481b680c3 0x1841ef80930472 0x2ac42e189451012)) (q (w 0x2a9c5548a79007e 0xec02f80cd0002 0x18600b80a7016a 0x1c143b58319251d) (w 0x19a48aa857d0be2 0x315c49c89431326 0x8743668091049a 0xb8c0308aa50f46)))))))) (q (q (q (q (q (q (w 0xfc4e78ab10b86 0x2aa44a28a7900aa 0x18bc05a81f1154e 0xec02f80170002) (w 0xfe02980cd014e 0x13740db807509e5 0x23484984b5064a 0x1d2c0348009174a)) (q (w 0xec000830f08e6 0x5c41986f1007a 0x324a000c05f0afa 0x2e8a01fc017007e) (w 0x3ac05f84fb1262 0x189c36a405583e2 0x694219816280c3 0x249429f88f31136))) (q (q (w 0x13f44468b2110ce 0xe2fb8003242a 0x1dac2f882ff1739 0x15bc38a83ef16b6) (w 0x227c0048625139e 0xf40348e09015a 0xfc41980b503e2 0x5c066805f128a)) (q (w 0x9439b80ae80e7 0x273c93e8b85153e 0x1cc4f5827b1446 0x197c053803d016a) (w 0x5c02f803f1066 0x14840dc4025819a 0x2fc438882c30f16 0xec0008ba52126)))) (q (q (q (w 0x15bc05a847b0f52 0x1a4239874b0012 0x17c01e80171066 0x18b406483568003) (w 0x2fbc2c3897d09ea 0x2a9410e86cd005a 0x1d2c00485130002 0xf404f847300d2)) (q (w 0x18400b803f1066 0x273c0f883f10f42 0x29e40128ab100aa 0x29c01d80b51552) (w 0xa000c0cd00be 0x13d41718f0b10c2 0x44f5827b0236 0xfc4030804d00aa))) (q (q (w 0x29e40128ab10f42 0x197c0f880cd1552 0x5c04f80b50076 0x65b88053014e) (w 0xe42001c61115d1 0x2fac000401782b2 0x9602b8ab28003 0x2972016c9d515a1)) (q (w 0x20fc53a40118022 0xf630b82ce8077 0xfe57082e5156d 0x136532839b149d) (w 0x14e7b0873d1571 0x344202ac5710131 0x375c015405f827a 0x1a60fe832b00fa))))) (q (q (q (q (w 0x1ce02981270011 0x2572034c57d00d1 0x113c0af407d8bee 0x189c2c187cb0bbe) (w 0x1fdc3364083964a 0x45c64d408d8c5a 0x2360468bc88123 0x65a049cf430289)) (q (w 0x22c192819f1bba 0x420f8f748117 0x27e0028afa8133 0x2961588001058d) (w 0x29e0908f532069 0x27c2db80050a95 0x64c4854005800e 0x7c454a8af1038a))) (q (q (w 0x172c002409f8c5e 0x2a67a189bc800b 0xdc2002cf430009 0x81a055c34501f2) (w 0x33d2056c0010262 0x405540af960a 0x1600280068157 0x48c716825f227d)) (q (w 0x128447c8c9b0b0a 0x2e62003c12106ee 0x2742058c00100de 0x50c0c5808111c6) (w 0x351205ac001030a 0x2c9c83e40bf9a16 0x162e58004818f 0x3266488229125d)))) (q (q (q (w 0x40028187135d 0xac03b822e8197 0x34e0028aac819b 0x144d785c11901) (w 0x23a43bc8bc081af 0x7ac1fb8c2f0902 0x1405889ae81b7 0x37e0028a648163)) (q (w 0x28940368297131d 0x4a45008f89019a 0x2ca400082310526 0xf7c94c406d8196) (w 0x3f4c0f58fad139e 0x26148c88e7b11e6 0x31045d4824304ee 0x19743de87730eda))) (q (q (w 0x18bc3e086cf1ada 0x3d0c558870f0876 0x2acc0028a4f000a 0x35c002805700da) (w 0x3d0c3328ab080db 0x24c06b806d000a 0x1e4c060406d81ae 0x2aba049c001197e)) (q (w 0x1b6058800500da 0x2eb43b686a91ac5 0x273c4748b270f7a 0xf7c20f87c10902) (w 0x3d0c558843b03e2 0x2c600080571566 0x7ca042c08502a1 0x36e431280850226)))))) (q (q (q (q (q (w 0xdcc40280e10be2 0x1e2c3c987910162 0x3e241448aa70f0a 0x10ec5588b5f1402) (w 0x1a1c5508ab31e86 0x8c40f8800500ae 0x1452780010252 0x29c559408580da)) (q (w 0x752058ca4f00ae 0x2c40428aa10d82 0x22060c06d000a 0x39c32e8735014a) (w 0x2a9c34187b10da6 0x2a8406087c10d9e 0x1b400280b1010a 0xa32036c0d30002))) (q (q (w 0x29944998001000a 0x1b6069806d000a 0x21600081f50589 0x7644cd8e0f13ed) (w 0x1b455740a583de 0x142cf406d800a 0x455c7cd828a8163 0x3060008bf1197e)) (q (w 0x2aca058c0b100d9 0x16fc04e8c870a92 0x144f28a651562 0x293c00082010f6e) (w 0x276058806d000a 0x77c2df883d1565 0x32e00080050312 0x237a066cdc50299)))) (q (q (q (w 0x13d46ea8b7f00c6 0x92c13d89eb18de 0x1cdc37140d78002 0x36fc25a800881cb) (w 0x38407282f7085e 0x3b4c6308d4f0126 0x5dc06b80c10f16 0x92c0f8865f000a)) (q (w 0x2fa049c0010242 0x1e2c3c0910b0c4a 0x27ac4c980c10afa 0x2bb42c780af0086) (w 0x5340908093139e 0x33455987a51066 0x279453280cb0496 0x80437387b7000a))) (q (q (w 0x2c42508005149e 0x14556809d00da 0x1ac03a802a80db 0x145c789ae80d7) (w 0x41b6407580da 0x27600083708127 0x239a057c00106dd 0x41b940b18002)) (q (w 0x3060008374817f 0x3e2065c0010a39 0x408440cd8002 0x386000834481af) (w 0xd0a072c0010681 0x420440e78002 0x3b60008ba681d7 0x216a078c001083d))))) (q (q (q (w 0x430640f78002 0x3f6000887c81f3 0x1e9a082c0011149 0x471941098002) (w 0x47600083d88223 0x25c208fc00111a9 0x44c741238002 0x4b600089fe824b)) (q (w 0x2aaa097c0010ca1 0x456a413d8002 0x52e0008400827f 0x2c2a0a7c00109fd) (w 0x446f41578002 0x5860008e3c82bf 0x51a0b1c0011619 0x45aa41478002))) (w 0x5ae00083d282cf 0x2d620b8c00116ad 0x45c3417f8002 0x64e0008baa831f))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,53),(1,1035945570361876582),(2,1876181),(3,8052963457331545359738197434744836),(4,14631420108),(5,100609676443681),(6,1139511322648936488),(7,968374534258720808),(8,963870384137904182),(10,1261025489527685125),(11,74355948497810652570968104),(12,178125984538633),(13,10773132750418941878293),(15,139102516093015),(16,77078171670987686567731320),(18,14228111481),(19,42374172999971335606106590157308944471),(20,5172611200412532695855207443308692),(21,9798992004),(22,1008874494372872279),(23,106115556941876),(25,16175145000),(26,106691098052134158999961612),(27,6937277362911205783907758458003481),(28,631423777865767286650913087647),(29,963875881696043072),(30,139103053717710),(31,1026889992394014806),(32,37782510954693659789369373),(33,29318849472622859036835857),(34,9408979024653212639352),(35,9150287705672744706081),(37,119860929085644),(38,116556353241142),(39,1139537163924963430),(40,1022576859644963047723443101718),(41,9408884439712907378847),(42,14631444625),(43,17114497145),(44,11419275129165036114145303387490260045741236256797),(47,62870599701049876713373736),(48,37783211944481459798507552),(51,32038674262801896899411984),(52,8892199925677798080657),(53,9799082121),(54,15369420897),(55,12953264180),(56,9195020328),(57,631419546256436729628067094685),(58,15369420824),(59,84121834528808),(60,9799016488),(61,1040432129505288244),(62,123315045764145496264917058),(63,9731907624),(64,8560118003803140194344),(65,562193327975783148558746427845834396893209),(66,77077913267912282096148616),(69,4888588133762684960167731278258312),(70,2194797043431818748834835700577517553563620568793553928224),(71,117655797940248),(72,119989097627472091896922116),(73,103366442500260),(74,1148557009911996468),(75,66497856775239681491230772),(76,1139548160517644445),(77,9961593115210722435078),(78,101167016476820),(79,2765465288000580652220304459056240968574672921),(80,58488547095799759462919605856837566492),(82,5172628540035563428459465859670041),(83,38387859321727310981685273),(84,136349643415576),(85,117110337732755),(86,959372834509135912),(87,103366442500244),(88,12953526455),(89,117656200593472),(90,8560140531147125874728),(94,347129889931293977003616271080867463790632),(95,103366039732372),(96,103366442385556),(97,81922609283100),(98,314466089639638480372145266710),(99,124825649627337668176429078),(100,386283235017266730974983798815),(101,14295474325),(102,14295408787),(103,1396146123604926483),(105,1966309),(106,127008962437172),(107,14295408773),(108,23021416408436926391798086854981046679879204110456),(109,309520072249075011334831390749),(110,72846562326909970040619181),(111,15369502784),(112,1466515),(114,1499315),(115,1532083),(117,12685107357),(118,16980123837),(119,959370085729984564),(120,16980091037),(121,136905372803112),(122,86321663205428),(123,103366442541220),(124,136901949841558),(125,62870525909568882736169000),(126,9076626847212521046164),(127,1085473625350397992),(128,95118829191208),(129,86321663090740),(130,12685000861),(131,132504104607784),(132,136901815623813),(133,1148550411633877032),(134,954848893111279751),(135,1843320),(136,12953559214),(138,20771337609743961784390301034488209425),(140,309520072396793087359256363025),(142,140754200363191),(143,140200686051478),(145,101167016550548),(146,16980091054),(147,1148538315798208669),(148,132506789388328),(149,132506789404712),(150,1107986675685253270),(151,9408969986663806894228),(152,106115287646248),(153,132503030603816),(155,132503030849576),(158,139101174423700),(159,140204713058477),(160,90718635196456),(161,101717106917416),(162,684615321202122776),(163,136901949841543),(165,37480611392548597035008028),(166,2039894),(167,1148550411030372535),(169,16912449657),(171,140204712886465),(172,100617059360808),(173,96218475716648),(175,2435096330065307287556),(176,2435096331165020241924),(177,959367887646474397),(178,77380587593311189564792872),(179,1148550409084141728),(180,127005338427432),(181,103366442500229),(182,127004801294376),(183,29231426687488808817564277442019747744960854876185),(184,1031425482019938461),(185,127005875298344),(186,101716034101288),(188,8523251546600273862791),(189,11806335077677747380245),(190,172881056634404904272801227465333502320657),(191,1031425481684263045),(192,16107872376),(193,91820295004200),(194,100616522227752),(195,101715093651496),(196,136901613223976),(197,8560118009300832780328),(198,14228062232),(199,117108324352147),(200,472950223541218124266982146088),(201,9408924942419518267537),(202,8560118009300832550952),(203,121510330744989),(205,1026875694917255192),(212,1035923583015108649),(214,1026915284114505769),(221,9150449853405433364521),(226,65967969625543085155113219779864010777),(228,12987070831177366765599),(233,69824827285535),(239,1148554810351878184),(240,479135186984953884648568406876631385391108),(243,16913301625),(244,5756068777312087449624),(252,77378373754336014173110312),(253,8892199939422297325608),(255,132503634845736),(256,2040001),(263,959348643239198744),(267,9371909876321062674457),(274,2251609936497299083896645445173292),(276,15237447501880391680031),(280,125905154768936),(281,1031427681042202664),(282,74357498024312842293927976),(287,72846340749789057327202344),(299,8449437548705657290792),(301,51510140682738183356459431167650938902),(304,9408924972107941969960),(305,9335174032860353331240),(307,4990047223805073543605530114949160),(312,38386973855493774584840214),(316,77077913394052657503928360),(321,257511174986999934456344789009),(323,84628386433217748785111057),(327,1153060607123234868),(332,66497856856305024539598900),(333,77077913200374231879483552),(334,631422266376334270451842154548),(335,16644735101),(336,14352044306644888641580),(337,9335137974922450829364),(339,311992928758686608703401328670),(341,1040411787466358824),(342,38388006895683750760792096),(344,12483674284),(348,107598678058756990325628973),(350,8892371076208741384232),(351,21103705478202829551900480125868154935),(352,8032601757908981983470255819898884),(356,819690320177823768),(358,12986944724889436946449),(370,17114521721),(371,274854727617041208801543684126),(373,132505782591621),(375,77078356169959120089817208),(382,106389051217826614836723729),(397,38387896201692564689485856),(400,574473698252265859756737200168),(449,59243416400315122732539956),(455,855785096552431766),(459,29319845686869884097708052),(461,12953510009),(464,136901614297140),(468,12618036868861837647879),(476,131949717823575),(477,527425932572828993108897931316),(479,4611978784842451255318),(490,105015240130715),(501,14020088509750529450013),(537,11806479192865621934111),(550,1966273),(551,1540282755445891091),(566,8052809885368284702762095335383058),(572,1144019320927789214),(591,633882126416831126747511791641),(592,1491011),(610,1026937276964839556),(616,1148544912465322129),(618,1540300897656692758),(634,31133308234798268361678855),(635,10330568516987066195975),(661,20937491029981659904123799625613516830),(662,7564052382712339865754),(664,9298122889581065871412),(676,38387195238940657437827097),(713,74356022284786945529905204),(719,16711843864),(733,626470506219255790949660500104),(737,141303956013180),(811,38386973855493774786355225),(812,10330361346456203501573),(813,1148554810352246968),(826,13208364209366676987945),(834,15436906723),(837,881451091183166767883663024196),(844,1139527816062410804),(853,124825465155388385798840342),(856,13208337187768711503919),(857,3837386685925652897799),(876,76472675441731484377055377),(877,38387453493361539474243616),(886,29319919527919614054105110),(896,10330361345906179227665),(901,10330469445491778330632),(908,138552693170280),(914,138554371768461),(918,76775681921134051743604901),(930,2535588433074529039210370264465425),(974,16912449560),(993,15089999660526313381934),(1014,1711436585126035516),(1023,1720444885033271343),(1030,3579078225696647258134),(1033,38387232159450403762200638),(1043,14093884498192089202719),(1047,6491064347700458010627545504096278),(1048,1148557009375518913),(1066,62870636653085369849487502),(1071,1823994134176776196),(1072,1842008532686258180),(1073,11806479192864413949969),(1075,29319919505397767626555414),(1078,1966144),(1082,3318031),(1083,3350799),(1084,3481873),(1085,3547409),(1089,9224480046622218576019),(1091,3514649),(1092,3547417),(1095,3318043),(1098,8377249239881553192331087629180993),(1100,232759023920552554471440326663),(1101,3547423),(1108,15101231224),(1109,2629929),(1110,3481897),(1113,8892402627796626940069),(1114,11806353092076256960529),(1117,1842030525603495980),(1121,11252991316006586122306),(1123,959367336615452819),(1133,3547447),(1145,3547457),(1146,3252549),(1149,1139536064412590180),(1156,38386973832963681350451225),(1157,14610298737421724516418),(1159,68726389776408),(1165,9408947493956987871391),(1167,3449175),(1178,3514721),(1182,3416421),(1183,3449189),(1186,16712016084),(1188,3449191),(1191,2576175538225075449395465035399212),(1193,9408979020804250656820),(1195,990909030103818292),(1203,29319845718411576177057817),(1206,38386973832971928358608918),(1213,66196547783641049131622548),(1234,125358553669749),(1237,11806353092076257116189),(1243,9187564042125862961278),(1244,11806488200064071442464),(1264,959372835784204340),(1266,14228062310),(1283,68727597752361),(1284,14093884498193632993367),(1285,954863736585379972),(1287,9335137989766461972532),(1291,9150409303414520447096),(1305,15237447501881062907935),(1307,37783433390982036237852701),(1313,12617996332615759814681),(1315,1148524020133584948),(1327,1445724207111176252),(1334,11806353092076122742801),(1341,886471457400942560273295024160),(1344,72845898068465885511917716),(1350,287234733911821991750637297705),(1378,1121528813735911607),(1398,954848891298914397),(1399,2039832),(1401,17047396478),(1416,1720444885033271358),(1419,140200686117036),(1422,28412966809682178847457288),(1424,12618009843414641926169),(1426,3383639),(1427,3383607),(1428,16912424984),(1430,3416445),(1431,309520072655047512638869700640),(1433,309521886338974382107604516896),(1434,37783433323428041827393568),(1439,2080894),(1441,1139536058171293783),(1443,13023973324872827199510),(1444,12655038443398636167190),(1447,15975317252734615625745),(1448,3383679),(1449,38388006981259840396443708),(1456,106397868775004646683181072),(1457,106115691282591),(1458,84122639843380),(1462,1253496),(1464,983064),(1469,37783433323410446352719904),(1471,28412155085388391460806675),(1477,38387896273767753061204000),(1483,5172638443557316751253578446143660),(1485,29319919527919614859722784),(1486,29319919527907518755242016),(1498,314474553190431071833931874336),(1501,8117526774614909304884),(1506,1153060608666992819),(1508,262470492037476332793191841836),(1513,846777895552704564),(1514,959370087072161844),(1518,991333),(1524,990909030104408212),(1531,37782916774043986040168465),(1534,140200551833772),(1535,76473819184913245789143092),(1540,3383655),(1541,1720444883154198590),(1555,115154464449364470780436548),(1557,467979722856854997704817434656),(1560,38388006882169101574660118),(1561,77078356138423477672861748),(1562,76473819441645366543835308),(1574,309521886338924840862301519904),(1579,31434469571377318393446417),(1581,38387896215219308503482400),(1584,9408623198495705374772),(1586,3514711),(1587,2810167),(1588,38387453493357689371549721),(1591,28412966742131483441569812),(1592,29319919527907518889558048),(1596,64077754471082948571881497),(1608,106391228194838840603238431),(1611,11806479192864682352657),(1613,1787965337157812228),(1614,9445872497402972569652),(1615,633901471333153050184327233708),(1617,10330613552982870114321),(1618,945824577910268267328631742508),(1619,8892402627796626964589),(1621,9445872508950931685428),(1626,1783483730447679532),(1627,126035128867289459990233148),(1630,19647258394216945212899336),(1636,89767022219441209998868516),(1637,11437373174605322436639),(1639,15237582613718174720022),(1653,9408947493956786569375),(1654,10330424401798990340103),(1655,3449113),(1661,136353737015392),(1662,842263300809064500),(1663,172881056634404904272801227475779668123673),(1668,1148557009375371469),(1669,4612122919273859915805),(1670,3468379716619109343251),(1675,963857191877664901),(1676,1022608598670229526448183894038),(1681,125358553636967),(1685,314470321470415540720478142508),(1687,72845898136035275568423069),(1693,12987070831176427241489),(1694,124825391327875843876003871),(1699,8389599336),(1722,9076874545743393079471),(1726,37782658519626953905217568),(1735,9150233644881339097129),(1751,10367642179909597126688),(1753,126035128867289459990429732),(1760,1116968032187777040),(1762,38388006895679900658098201),(1763,4827787959666002072814074915397640),(1771,7674638256169058181253),(1784,14020088509750529499195),(1785,614081130122138649675026276472),(1786,136353737015382),(1790,32039854998555396720312336),(1799,9408924951217557463185),(1802,8121016421),(1805,14130777953351474946080),(1806,178126320082948),(1810,11843381705806361255968),(1813,76473450466210052343849105),(1820,11806488233050628382752),(1824,15301525545),(1825,62870636581019528467644549),(1834,72845418376549429549342860),(1841,8120999977),(1850,38387453479834795660148768),(1860,31435871731111196889522201),(1863,1117025213370474616),(1885,20771540433833348987680678671466864665),(1886,20771540433833349061490185608892751894),(1892,5192928282312693481398185753829521),(1916,29319919527919614859411478),(1917,28412966787176825497002004),(1925,2535588431865492539136796390588438),(1928,990912328840544404),(1933,12986944724889504325663),(1936,9445854497302611009720),(1938,96717644530288697423372305),(1943,9335174032860353700024),(1952,4612122917624860639254),(1953,1024121),(1960,10330613566177009647636),(1967,1108018014988288207),(1975,3579082729299630088217),(1988,9335137996365948010660),(1997,9445881516149313994911),(2022,9408663734191356371094),(2024,84627611588889214233673734),(2033,8523251547150365376678),(2053,1468229559052197894),(2056,4686017978110256078873),(2067,1000352269719158940293994381341),(2078,1130524467044843668),(2079,1130507972356915350),(2098,1022438075987951764),(2101,1585320401457225760),(2105,8486529194685113376822),(2120,119687567288493311217205314),(2126,15089828501747556081668),(2139,15237433991081509568537),(2145,119688342114800850189107244),(2146,8121016361),(2161,14905541226988472623148),(2169,1648386740299874367),(2170,119687567144357779625852969),(2174,55617340012335922936791142),(2186,1148550411634393254),(2189,1040432129908023431),(2209,14905446628856175190060),(2218,107598678076772488547999780),(2238,105015642783903),(2248,132506654990502),(2264,9150409306713055330424),(2288,255044968012293734397450125334),(2305,74356280539203979342659716),(2310,8523220018653901873302),(2312,10330568530181138620436),(2334,10330613552982870097937),(2370,72845455265533977341075592),(2380,1139540462795194525),(2381,63473212966837899587181743815665393708),(2427,8486529178192438960152),(2439,15033368672)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2728372 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xa3a0ccc0011775 0x45ff419d8002 0x68e0008c32833f 0x2f4a0d3c00118c1) (w 0x464e41ab8002 0x6c60008caa835f 0xeea04ac0010129 0x45ea41b58002)) (q (w 0x6e60008a46836f 0xe0a0dec0010b25 0x410741bf8002 0x35600080d48383) (w 0x14c20e1c0010545 0x407741c78002 0x72e000895681df 0x283a061c0010185))) (q (q (w 0x44f041cd8002 0x7460008698839f 0x2d9207ac00101e9 0x41d041d58002) (w 0xbe000802e83af 0x40a0ecc00112a5 0x467e41038002 0x626000818883b7)) (q (w 0x1ba0eec0010461 0x40c3406f8002 0x4c60008130830f 0x50203dc00100f5) (w 0x404b41418002 0x2e000800a812f 0x4020a1c0010285 0x411941018002)))) (q (q (q (w 0x7b6000825683c7 0xa720f9c00103f1 0x400641f98002 0x80e000823e801b) (w 0x3a00dc0010035 0x40cd400f8002 0x81e00082c88337 0x982104c0010531)) (q (w 0x1455140018002 0x40c015406d80da 0x83e2de806c8207 0x1d40028057042d) (w 0x144544075841e 0x2a82036c06d00ea 0xbc0574075800a 0x140368a4e841f))) (q (q (w 0x84607382b080db 0x99a109c025155d 0x3e24092878502b2 0x145568ab10252) (w 0x78c0a181dd01ca 0x16fc557421780da 0x3e210dc0051e86 0x342c2178ef90226)) (q (w 0x2acc576862f055a 0x2abc2e8865b1546 0x5dc10d8aa11e86 0x2ab409480b50186) (w 0x50c0f681dd000a 0x85c036800b03c6 0x4440ac818a816b 0x2ab45328129020e))))) (q (q (q (q (w 0x78c0a181dd000a 0x431405ac0b500da 0x1b406a8005154e 0x2abc0eb8f2e8253) (w 0x1b43da8aad0252 0x1c62094c0051562 0x1455386cf0fc6 0x4a405a806d01aa)) (q (w 0x4a62df8005155e 0x45f40d481710219 0x4314557410d825a 0x14558804f025b) (w 0x4a403680b501aa 0x2a9c503818c809f 0x1b405a80d5000a 0x13e002859f009e))) (q (q (w 0x145509011155d 0x14109804f0252 0x222448f803682e3 0x316c4c289810bee) (w 0x211c3e488271546 0x2ab431e8f210b86 0x145548aa71542 0x13c094800b01aa)) (q (w 0x1b40b881d70f52 0x26dc55640378882 0x13e03681d7000a 0x3f201bc171006e) (w 0x1407c8395021a 0x1ea405a80d501ca 0x1d207cc06d03ae 0x4b455340758252)))) (q (q (q (w 0x2d403680d5000a 0x1ebc01c8e8e816b 0x342c77c403988e6 0x18bc0bf89cf15da) (w 0x4ec09a8aa30056 0x3e42e188470226 0x175402789eb1e42 0x2c0728005155a)) (q (w 0x75c3d48075006e 0x1606f806d016a 0x2d40028ac501a5 0x2f7455b400580da) (w 0xde5ee8aae8017 0x13e00285b7154a 0x14027800b157d 0x6dc0b5802a8017))) (q (q (w 0x33406b802a809f 0x35c0a0809c80db 0x614092804e80eb 0x348be838f02b2) (w 0x6f2027c14301ca 0x1d401580cd0272 0x1ed40728143001e 0x2e402e809a801f)) (q (w 0x2dc0aa405d8176 0x23a443f866d0906 0x7c421d8ccf168e 0x2d609881fa8137) (w 0x3b4083884303e5 0x2e60a080c0816f 0x6dc0e080bb8056 0x1c40ad80b48183)))))) (q (q (q (q (q (w 0x2d8c0808320819b 0x35c05c40d388c6 0x6dc05d40b98056 0x356065820e8177) (w 0x2d205cc1b70171 0x34a05ac07102da 0x4c408380b70066 0x1c5c5e2809281a7)) (q (w 0x210c05b8b630202 0x40a06bc0ed0262 0x33415840df81ea 0x35405d810101ce) (w 0x4c406580ad005e 0x6bc2f886da815b 0x6543b482f10e4e 0xcc03f857d08f2))) (q (q (w 0x41c098880902ca 0x2dc21780d71086 0x2ee0028aa4816f 0x2ba005c14d0015) (w 0x10bc1ef814701be 0x3943e48c5b189a 0x2b745a18b28819b 0x17344de40d5800a)) (q (w 0xdc07ac01f01cf 0xde00580d50f3a 0x35600580d5121e 0xaf4101821102c5) (w 0x3d0c5b640f98256 0xea01bc0370152 0x230a01dc5a5014e 0xc3483584d50a7a)))) (q (q (q (w 0xb7c5a38b490cda 0x7c4062809b056e 0x29cc4848c690876 0xddc250862f15e2) (w 0x3d0c01d409b8242 0xde00580370136 0x26e002801f1a45 0xe5404e81411415)) (q (w 0x1ec0b987b303aa 0x61c072809b0006 0x16940a28011003e 0x2db44de40038f3a) (w 0xe01b800b0006 0x1ee002890f15b9 0x285c0a080770101 0x5cc3d9812b072a))) (q (q (w 0x61c072807b15ce 0x3d0c57c89bd14b6 0x2d0a001c0370006 0x1de002815317ba) (w 0x2014038875b0329 0xcc09281b10172 0x1c43fc80b880f7 0xbe40ca87650ed2)) (q (w 0xe3c019807b026e 0x50c006819f155e 0x61409280b88103 0x20204dc14302b2) (w 0x25b4138855b0be2 0xe3c4fb842f0236 0x50c53981f1009e 0x13e0058aaf0136))))) (q (q (q (q (w 0x1ee15887d900f5 0x1b42c584ed0b45 0x4dc0ca807100f2 0x19a42f8803300f6) (w 0x18bc0278895125e 0x1d40068a7303e2 0x2abc04d814301ca 0x2be457f8a5b0016)) (q (w 0x2c001803700ee 0x6d2027cf43001b 0x35d4038878709da 0x1f8c0198c9f032a) (w 0x5640a180e50246 0xf7c5da8005026e 0x2c0658163015e 0x276c557814301ca))) (q (q (w 0x296c3cf81f1146e 0x13c56e8af914e6 0x343f187c9109a 0x18bc40480370006) (w 0x172c001c0050016 0x29942a48b70801b 0xc3db800d13ca 0x1ea413140378016)) (q (w 0x345588aad149e 0x13e0018189006e 0x2d4c0ff8d75194d 0x3941ef80eb020a) (w 0xf54106852c80ef 0x13cc0ca84c50266 0x51c0c282350276 0x40406180792406)))) (q (q (q (w 0x42407b80af0356 0x24d4336855b00ee 0x2c3178b111306 0x39407989a50312) (w 0x1de00289cf0f52 0x37c0ac8105015d 0x1dc21781470722 0x1ea40728189139e)) (q (w 0x18bc51b81f1149e 0x167c0a489a50f92 0x2ab453280050016 0xc0278037001a) (w 0x3607a879c8007 0x20bc4ed40378016 0x195c21d88e910fe 0x2bfc66781d103e2))) (q (q (w 0xec09081bb14e6 0xee0a4862f06ee 0x41ac050846d1215 0x54c57f404f83e2) (w 0x16ec6c78e7480ef 0x40f445984ed0e4e 0x4a6404c80091d1e 0x3c440487170e5a)) (q (w 0x2d3c4cd407b8c36 0x15442d48e43124a 0x1d6c2798009098e 0x160404c8e8f0e2a) (w 0x8c0e5903d1e22 0x18bc03d81ad0062 0x1430d819d003e 0x90c455828080f7))))))) (q (q (q (q (q (q (w 0x266c81f806514da 0x1c5c36c814b0132 0x6b48d882a90566 0x85430d817715e2) (w 0x1407280f1017e 0x131c0b08b1c8103 0x266c279806518ae 0x8c78881f51d1e)) (q (w 0x20400980310412 0x110421f843513ee 0x1a9454a807b085e 0x13d400f8add0d9a) (w 0x186c0bb862f03e2 0x39407880bf042a 0x40f404c407b800a 0x186c03d875709d6))) (q (q (w 0x10d487a407b833a 0x33fc16b8c71173a 0x7c431783df024a 0x5f42dd899a8103) (w 0x40f462d800909da 0x1cb440287c70fae 0x2040f888090e2e 0x2a54578862f038a)) (q (w 0x17e45cd409b803e 0x204c27984c7013e 0x72c78885811d1e 0x26c0d680310046) (w 0x1b3435281f10c5e 0x8e002801f15ba 0x200a04dc4eb2079 0x26e04d88050eae)))) (q (q (q (w 0xc1c1f98cff1739 0x8a04fc1f10c5e 0x18bc0e280810136 0x8e00f8a9515e2) (w 0x31c436d83e32185 0x7c401185f10137 0x2bc404f862f038a 0x32d2011c01f152a)) (q (w 0x8c050c43f086a 0x71404080bf013e 0x2a54317807b13b6 0x8e072801f15e2) (w 0x34ac65a83011ce9 0x17e467f85f507c6 0x18bc04d81f10c5e 0x27c050809f03e2))) (q (q (w 0x8c06589db038a 0x7c5788a950c5e 0x1c547af804a8047 0x72c04c90651e22) (w 0x1ecc0d68c350062 0x3c405f861b0dba 0x22018c00501ca 0x1e2c3c68f5f17d2)) (q (w 0xc438b92990132 0xc63d980f10c36 0x12e3e883e30635 0x33bc49a8c0b009d) (w 0x23b44788e2516a2 0x12c65a89b911d2 0x27c0f8862f1a1a 0x18bc0e2809f0142))))) (q (q (q (q (w 0x2b9a025caf1152a 0x276c06580230062 0x296c005801f0096 0x8e0058077003e) (w 0xc6539801f14e9 0x1dc011801f15f1 0x2c01b803b0062 0x398c55740238006)) (q (w 0x140018023154a 0xee7a18b708047 0x3f44348404b8046 0x326c2d480630ef6) (w 0x113c3368539042a 0x2f2405f8cb509ee 0x222449e891f126a 0x17cc1ef83e50fca))) (q (q (w 0x26144bf89811306 0x1e7c58882ad0636 0x7c45bd862f166a 0x20c497404f8f92) (w 0x18bc695894f0cd2 0x219c009809080c7 0x150c29e802b09ee 0x2b9c65281791b5e)) (q (w 0x2cd454a8a0900c6 0x296c07281f116f6 0x2b743cf8a371b8a 0x144fb87c90c5e) (w 0xac88d8ae680c7 0x15740098a7b1336 0x19a4336885f00fa 0x252449a84f7089e)))) (q (q (q (w 0x26044c18889123e 0x223c4638063130a 0x438c4fb8cb51176 0x13c2178441086a) (w 0x7c45bd8af1152a 0x32c6e28a5b01ca 0x2b743cf8a3713b6 0x4e00287c90c5e)) (q (w 0x4c027ce1b0ffd 0x2c31781f11e86 0x29a47318a728027 0x8c001804b0026) (w 0x4e011829f000a 0x4a011c1230359 0x1524527404b8b96 0x170c378859f023a))) (q (q (w 0x18e3db89e5155a 0x1ee009804b0b3d 0x252449a8e390119 0x26044c188f3123e) (w 0x3342f9929b130a 0x29e44f289cf0d9a 0x2dec02781d71552 0x293c51b80bb166a)) (q (w 0x2c3178dc503e2 0x144d287c90f6e 0xc005806300f6 0x12c532804b0026) (w 0x4e0a289bc8007 0x34c0e180b70415 0x4c4037800b0c5e 0x13e0e38afe8097)))))) (q (q (q (q (q (w 0x82c05a81650095 0x70c06b80b9093e 0x41c02780ed1086 0x4c2d28131015a) (w 0x672025c00b00de 0x4314574404f9086 0x3a40f0406395fe 0x484686880d18de)) (q (w 0x144744892f03ca 0x276c57386cd0496 0x7c0278af115ba 0x4c090862f00c6) (w 0x266a027c00500de 0x3b400f89f71c56 0x346443f828700ee 0x4840e9804f0dba))) (q (q (w 0x13e03780130c5e 0x4f2008c01114b5 0xe6c57f81cd0b3a 0x1134025804f0022) (w 0x4600580030b4a 0x7a2025c3b915f1 0x4445da82bd00fe 0x4bdc05a80c107be)) (q (w 0x2b44cf85fb1a8e 0x143cc806f0262 0x13e03789bd1376 0x1bb41e383ff0449) (w 0x3c2c59a82ad1716 0x18bc0f285fb101a 0x276a031c79f0f92 0x2b740318af9015a)))) (q (q (q (w 0x13c0908f4315e2 0x4400583770942 0x81a027c0050006 0x1bc23d89bd0736) (w 0xf7c05a80b880ef 0x17ec6a38bb520e6 0x1e641cd89c903ca 0x1422680ad0262)) (q (w 0x17ec61580b880f7 0x276c3cf80ff03ca 0x2b403d8add14b6 0x140988077089a) (w 0x440058003009e 0x26f4731819a809f 0x13c001806f08f6 0xafc599407b800a))) (q (q (w 0x18bc59a8f41176a 0x1e7c1bb84a10f92 0xa1c028887e80ff 0x1a406c899b15ce) (w 0x7dc09080971502 0x6b2028c0cb005e 0x395407788550112 0x266c19580690146)) (q (w 0x65c29b807f03de 0x1f8c74780510be2 0x7dc4bd862f1862 0x32c0e989f7005e) (w 0x2bc456e806313b6 0x141bb84a10242 0xc03d8f4315f2 0x13e02780110016))))) (q (q (q (q (w 0xb9a028cf430021 0xab408d83c707fe 0x17ec0318bb51716 0x1e7c0e789db03ca) (w 0x2a545788add14b6 0x1f24027807700a2 0xc23d862f0022 0x132008c0050016)) (q (w 0x11ec0098aaf18f2 0x44005800300de 0xc1008011053e 0x2b7447d8ade8007) (w 0xb49874011800a 0x4e7a180030016 0x4c016c5cb159d 0x5400340138006))) (q (q (w 0x2a8a003c12119da 0x2a92001c0030026 0x2f7400280030b8a 0x2abc2e280028027) (w 0x8c04e40138026 0x17440094023800a 0x3d0c00840038006 0x1456e8ae105ca)) (q (w 0xbbc58040138006 0x3854001808f15f2 0x84c3ce800d0026 0x193c0d1400d8006) (w 0x4fc7cd803d0012 0x4a01ecd09105a 0xbbc57c404d9c2a 0x1345808abf15fe)))) (q (q (q (w 0x13e00182130006 0x28cc77d88e902f5 0x14621c863112ce 0x6744fb89db19f6) (w 0x2abc580882d007a 0x540af40638006 0x28cc77d887f16fe 0x7c4090863100a2)) (q (w 0x2bfc031804a80a3 0x13c006804d14b6 0x12e21b8f24801b 0xc0268df50425) (w 0xfdc0f88eba809f 0x18b4264804080c7 0xea46338cca80d3 0x1be028863104a2))) (q (q (w 0x24c41cb801b1b65 0x22743838d3b0abe 0x1f0c1508bc900fa 0x1de21b81f107ea) (w 0x1ee316855d23c1 0x23ac65e8019196d 0x1c2464b830911ea 0x1dc08c8bc91216)) (q (w 0x1de21b81f10f3e 0x6c02e851f0d21 0x24c41cb887b127a 0x1c1c69d855f1272) (w 0x2f2403e8875113a 0x11f43e191430542 0x10dc0f8879f07ea 0x17415d86908037)))))))) (q (q (q (q (q (q (q (w 0x24f443c80190cc2 0x23ac4778cbd0d56 0x325c18488f511d2 0x2f2448588770e12) (w 0x1e7c34085f700fa 0x7c403d8115086e 0x297c64b40198242 0x643a28bc90e12)) (q (w 0x10dc03d80770036 0x4843cf8681022a 0x17c0d3401983e2 0x37040fa805501f6) (w 0x27dc09380191336 0x7c47a083bf00de 0x4c250810f159e 0x4845808af1001a))) (q (q (w 0x13c0268a5b01aa 0x18c67d401b8006 0x3af202ac79f13ee 0x1454613405d87ee) (w 0x1e7c3838b2f0fda 0x37f43848b2e80bf 0x17ec1fb879f00b2 0x1a4415a806680b3)) (q (w 0x25d4479893f090a 0x2cbc3f6851512f2 0xfdc3cf80590e0e 0x6402e84370bf6) (w 0x1a040348f41077e 0x68467d81210f3e 0x6c4ed804700aa 0x2bc400680130942)))) (q (q (q (w 0x13452d80d50292 0x360018213009e 0x4e015812f1105 0x11ec0078e150021) (w 0x11c400b400f801a 0x463d7814301ca 0x4e3d7806d0025 0xc1098f43001d)) (q (w 0x4040c880f6801f 0xe541c8804917fa 0x1d40b18013030a 0x443d7814301ca) (w 0x3c58082130023 0x11ec3528685001a 0x2b82006c0050006 0x14001800f97ba))) (q (q (w 0x46440cb81988027 0x41405f4017a22a 0x162c00b817502d2 0x6608580cb01c2) (w 0x6fc0ff872504f1 0x50425d82eb03b6 0x42c00c80790056 0x79a00cc0050196)) (q (w 0x60c00b401b803e 0x42c155858b0156 0x76400c800301f2 0x2f7401f4017824e) (w 0x445200cc0050006 0x6c00c402b898e 0x1400980570033 0x344f28df50027))))) (q (q (q (q (w 0x4c073401b8026 0xfe009800d13ca 0x18c402888991b8d 0x372023c1f10872) (w 0x2f4747800903fe 0x189467580531236 0x17ec02e8f0b085e 0x11ec00b89db07ee)) (q (w 0x7c4090865f0f56 0x27dc01e8aff0f3e 0xfc0958731008e 0x296c0068ae70036) (w 0x4c56e8b010942 0x1c2a00bc003000a 0x144519887f1132 0x5c57c401b8c62))) (q (q (w 0x4c00689e50026 0x4c4f2801319f6 0x4402b4013801a 0x14001868515d6) (w 0xc000800e8023 0x340088afd000a 0x3e001801308f6 0x2740c8804900d9)) (q (w 0x15c5fe81010126 0x5cc87e8fe3001e 0x394006847b0022 0x3e00180130286) (w 0x2c04573800115f1 0xc0068013001e 0x2acc006c5cb0003 0x34556400f8006)))) (q (q (q (w 0x40c4800f03be 0x360018b3e8003 0x84c0008f430061 0x3d0c0e3400f8006) (w 0xb94059801f001e 0xc0008213001a 0x1c41018b16801f 0xcc0fc80b903e6)) (q (w 0x29cc0988839020e 0x34000886d001e 0x29c2006c0030426 0x340c48a7703be) (w 0x32000c0030002 0xda000c0010402 0x167c109400d95de 0x1ac412d400f8006))) (q (q (w 0x4001824b06fe 0x4e07080228023 0x421b824501b5 0x2f2431682fc802f) (w 0x1c1c1f587eb0f96 0x23c45fb8b2d126a 0x1e7c431830b11d6 0x17ec0f58d7d07ee)) (q (w 0xec006401f8002 0x7dc014400d801e 0x212007c02f0196 0x2bca014c57d00d6) (w 0xc2c14140318006 0x4a1408840338002 0x6201bce0f03fa 0x16c0424019800a)))))) (q (q (q (q (q (w 0x48414381551336 0xb345e4403b8002 0xefc69d804b192e 0x23c409081f11e82) (w 0xfe4448939110e 0x7d46f98dd70025 0xec01f899b0326 0x2bc406581271d1e)) (q (w 0x172c01e8aff03e2 0x2c9400340138002 0x25e44b788db1112 0x18b402c87070fda) (w 0x35f4785801f196a 0x276c2fd801707ee 0x1e7c1df8f410026 0x6c4fb803d15fe))) (q (q (w 0x52423d81f10376 0x172c56e8af10942 0x34018800b0242 0xa6a003c0050002) (w 0x16c102832b0116 0x48414381551336 0x401780a50196 0x90c0158ae68027)) (q (w 0x42dc69e8a43002f 0x27dc009887f164a 0x172c017800f004e 0x92c064400f8002) (w 0xf42f88ae713ee 0x29cc57f81571062 0x1b745cb40138002 0x34f449d401b800a)))) (q (q (q (w 0x86400d8ae722aa 0x1e7c3f182b30e12 0x6e002800115ba 0x14e42b086cd0d15) (w 0x199c3bd900b1c3a 0x319449a8a430b56 0xb0446988d9127a 0x48457886310036)) (q (w 0x245c4cd832b001a 0x140008add0f3e 0x6c01b89f68037 0x23f448280130bf6) (w 0x16c2be846d10c2 0x5440aa899b01c6 0x52414384f7002a 0x3c4ed81e50242))) (q (q (w 0x3401885cb14e6 0x32444fb40138002 0x6e0ab803d0be2 0x8a469e80171641) (w 0x5e0008b250c62 0x4415c87091519 0x8457386cd0d02 0x2bfc3cf801713ee)) (q (w 0x2c9c60489390036 0x220443f8889127a 0x1c539800f0026 0x2c25081490242) (w 0x172c56e8af1001a 0x296c00280010062 0x43cc1bf40078b96 0x409c4748b27018e))))) (q (q (q (q (w 0x4001824b12b6 0x6400381808017 0x34ba003c019005a 0x69c0cb84b30ade) (w 0x1b74906805300e6 0x2bfa007c47301ca 0x2bea008c5cb008a 0x460088af9012a)) (q (w 0x69478d853f1bf9 0x2c942fb889b125e 0x3d042d58f6f124a 0x3904318811b03e2) (w 0x161406880050002 0x1c04908801502be 0x2bc400881f109ee 0x46c01885cb152a))) (q (q (w 0x14000800d1c82 0x41ac29c816e8027 0x2c842198f1b0392 0x222459288f11272) (w 0x18c4009887f110e 0x440068e4103e2 0xc42e58a9515e2 0x3322009c0050002)) (q (w 0x2b9c13e86810d9a 0x3c10f801d0486 0x48f408981611f9a 0x2b7407284f71946) (w 0x266c0328177152a 0x42e588c70052 0xb8413e400f800a 0xf9405f82a7042a)))) (q (q (q (w 0x22d45368c9707be 0x221444388ad11e2 0x266c032830b001e 0x4c4fb88c70052) (w 0x3941bb81770196 0x2bc40068e4103e2 0x442e58add0f3e 0x1400180010062)) (q (w 0x46c3188f0a801f 0x1d148488b9c8027 0x5e000879f0616 0x17ec034805f1215) (w 0x6e3cf83f700c2 0x424427984c70081 0x33ac00485130966 0x7639886dd09a2))) (q (q (w 0x6e00086cd0035 0x2d84043815d0069 0x240358513031e 0x1cc4268801d19d6) (w 0x5c4cd801b15ce 0x4274236891910e6 0x2a545788113022e 0xfdc00989f71afa)) (q (w 0x390456e879f0bf6 0x40f886590b96 0x6c5734009800a 0x38c02d846d003a) (w 0x10c0a881551336 0x27dc54a8af10012 0x1e7c2fd83f70026 0x172c0f88e4115ba))))))) (q (q (q (w 0x26aa004c0050002 0x23c46f884850a56 0x244408887165a 0x4c4fb84730072) (w 0x276c2fd83f71afa 0x2bc456e879f001e 0x7c43d783770b96 0xc4008800d1c82)) (q (w 0x60400280030002 0x345a004c0070032 0x1b40d980230b6e 0x47c0dc814f02ce) (w 0x21b42e58a730162 0xb2007c00101ca 0x1c00c800f0012 0x1714018800d0292))) (q (q (w 0x57c42f800a800f 0x3d4400a88db019e 0x31c33a887f129a 0x1bc4f58ec90e4e) (w 0xcc26489930afa 0x4841258e8903e2 0x53452786b31546 0x1b3408e8a650ba2)) (q (w 0x251410087a51066 0x2aa45528a79155a 0x84c0128ab313ca 0x14001800d000e) (w 0x2 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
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
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h36 h42 h56 h59 h64 h81 h100 h108 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2728372 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3206 u122 122),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z813,Z3989,Z813,Z813⟩,Z1525,Z2358⟩,⟨⟨(R u100 Z187 100),Z3433,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R Z1013 u28 28),Z4085,(R Z1013 u28 28),(R Z1013 u28 28)⟩,(R (R Z1629 u28 28) u64 64),(R u57 Z2490 57)⟩,⟨⟨Z501,Z3647,Z501,Z501⟩,⟨Z1187,Z4166,Z1187,Z1187⟩,(R u101 Z1890 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z697,Z3883,Z697,Z697⟩,Z1369,Z2064,(R (R u57 Z2929 57) u59 59)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3259,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z901,Z4027,Z901,Z901⟩,Z1546,Z2377⟩,⟨⟨Z334,Z3500,Z334,Z334⟩,⟨(R u21 Z1044 21),(R Z4114 u42 42),(R u21 Z1044 21),(R u21 Z1044 21)⟩,Z1659,(R Z2592 u122 122)⟩,⟨⟨Z522,Z3721,Z522,Z522⟩,Z1222,(R u37 Z1913 37),Z2802⟩,⟨⟨Z724,Z3919,Z724,Z724⟩,Z1424,Z2161,(R u57 Z2953 57)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3304,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z934 u81 81),(R Z4046 u56 56),(R Z934 u81 81),(R Z934 u81 81)⟩,Z1563,Z2412⟩,⟨⟨Z396,Z3547,Z396,Z396⟩,⟨(R u21 Z1086 21),Z4131,(R u21 Z1086 21),(R u21 Z1086 21)⟩,Z1756,Z2643⟩,⟨⟨Z560,Z3780,Z560,Z560⟩,(R u121 Z1265 121),(R u37 Z1969 37),Z2851⟩,⟨⟨Z771,Z3939,Z771,Z771⟩,Z1444,(R u108 (R u100 Z2258 100) 108),(R (R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64) u188 188)⟩⟩,⟨⟨⟨Z152,Z3327,Z152,Z152⟩,⟨Z972,Z4065,Z972,Z972⟩,Z1586,Z2437⟩,⟨⟨Z459,Z3608,Z459,Z459⟩,⟨(R u21 Z1140 21),Z4147,(R u21 Z1140 21),(R u21 Z1140 21)⟩,(R u108 (R u100 Z1846 100) 108),(R u100 Z2681 100)⟩,⟨⟨(R Z640 u5 5),Z3833,(R Z640 u5 5),(R Z640 u5 5)⟩,(R Z1314 u28 28),(R (R Z2034 u36 36) u56 56),Z2906⟩,⟨⟨Z788,Z3963,Z788,Z788⟩,Z1501,(R u101 Z2304 101),Z3155⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3211,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z819,(R Z4009 u56 56),Z819,Z819⟩,Z1532,Z2365⟩,⟨⟨Z284,Z3439,Z284,Z284⟩,⟨Z1017,Z4089,Z1017,Z1017⟩,Z1637,Z2554⟩,⟨⟨Z505,Z3663,Z505,Z505⟩,Z1196,(R u101 Z1895 101),Z2771⟩,⟨⟨Z707,Z3896,Z707,Z707⟩,Z1377,(R u121 Z2096 121),(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3263,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z920,Z4032,Z920,Z920⟩,Z1550,Z2385⟩,⟨⟨Z346,Z3509,Z346,Z346⟩,⟨(R u85 Z1060 85),(R Z4118 u42 42),(R u85 Z1060 85),(R u85 Z1060 85)⟩,(R u101 (R u65 Z1692 65) 101),Z2601⟩,⟨⟨Z539,Z3742,Z539,Z539⟩,Z1227,(R u101 Z1936 101),Z2823⟩,⟨⟨Z748,Z3925,Z748,Z748⟩,Z1428,(R (R Z2191 u44 44) u59 59),(R u121 Z3029 121)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3308,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z944,Z4050,Z944,Z944⟩,Z1570,Z2417⟩,⟨⟨Z403,Z3566,Z403,Z403⟩,⟨(R u85 Z1107 85),Z4135,(R u85 Z1107 85),(R u85 Z1107 85)⟩,Z1782,Z2647⟩,⟨⟨Z565,Z3787,Z565,Z565⟩,(R u121 Z1277 121),(R u101 Z1986 101),Z2858⟩,⟨⟨Z775,Z3945,Z775,Z775⟩,(R u21 Z1461 21),(R u108 Z2262 108),(R u57 Z3106 57)⟩⟩,⟨⟨⟨Z173,Z3337,Z173,Z173⟩,⟨Z982,Z4071,Z982,Z982⟩,Z1591,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z470,Z3614,Z470,Z470⟩,⟨(R u85 Z1156 85),Z4152,(R u85 Z1156 85),(R u85 Z1156 85)⟩,(R u108 (R u100 Z1855 100) 108),(R u100 Z2685 100)⟩,⟨⟨Z648,Z3861,Z648,Z648⟩,Z1328,Z2046,Z2910⟩,⟨⟨Z792,Z3968,Z792,Z792⟩,Z1507,(R u101 Z2317 101),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R (R Z3236 u59 59) u64 64),(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4018,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1538,Z2369⟩,⟨⟨Z291,Z3452,Z291,Z291⟩,⟨Z1030,(R Z4095 u56 56),Z1030,Z1030⟩,Z1645,Z2566⟩,⟨⟨Z511,Z3670,Z511,Z511⟩,Z1214,(R u101 (R Z1904 u69 69) 101),Z2791⟩,⟨⟨Z714,Z3905,Z714,Z714⟩,Z1389,(R u121 Z2109 121),(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3294,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z924,Z4036,Z924,Z924⟩,Z1554,Z2389⟩,⟨⟨Z359,Z3517,Z359,Z359⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R Z4122 u42 42),(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,(R (R Z1734 u36 36) u42 42),(R Z2616 u59 59)⟩,⟨⟨Z546,Z3759,Z546,Z546⟩,Z1233,(R u101 Z1940 101),Z2837⟩,⟨⟨Z755,Z3930,Z755,Z755⟩,Z1432,(R u108 Z2203 108),(R u121 Z3039 121)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3316,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z956,Z4055,Z956,Z956⟩,Z1574,Z2425⟩,⟨⟨(R u1 Z411 1),Z3572,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u85 Z1111 85),Z4139,(R u85 Z1111 85),(R u85 Z1111 85)⟩,(R u100 Z1797 100),Z2662⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z3816,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,Z1293,(R u101 Z1997 101),Z2889⟩,⟨⟨Z780,Z3951,Z780,Z780⟩,(R u85 Z1481 85),(R u108 (R u100 Z2266 100) 108),(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3352,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R Z988 u81 81),(R Z4075 u56 56),(R Z988 u81 81),(R Z988 u81 81)⟩,Z1597,(R u108 Z2462 108)⟩,⟨⟨(R Z484 u42 42),Z3618,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u85 Z1166 85),Z4156,(R u85 Z1166 85),(R u85 Z1166 85)⟩,(R u108 (R u100 Z1864 100) 108),(R u100 Z2690 100)⟩,⟨⟨(R Z666 u69 69),Z3874,(R Z666 u69 69),(R Z666 u69 69)⟩,(R Z1338 u122 122),(R u100 Z2050 100),(R u57 Z2917 57)⟩,⟨⟨Z796,Z3973,Z796,Z796⟩,Z1513,Z2329,(R Z3184 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3246,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z896,(R Z4023 u42 42),Z896,Z896⟩,Z1542,Z2373⟩,⟨⟨(R Z298 u69 69),Z3465,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1038,Z4099,Z1038,Z1038⟩,Z1655,Z2586⟩,⟨⟨Z518,Z3696,Z518,Z518⟩,Z1218,(R u37 Z1908 37),Z2795⟩,⟨⟨Z720,(R Z3914 u56 56),Z720,Z720⟩,Z1393,Z2152,(R u57 Z2947 57)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3299,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z928,Z4041,Z928,Z928⟩,Z1559,Z2395⟩,⟨⟨Z377,Z3524,Z377,Z377⟩,⟨(R u21 Z1080 21),Z4126,(R u21 Z1080 21),(R u21 Z1080 21)⟩,(R u100 Z1752 100),Z2636⟩,⟨⟨Z554,Z3764,Z554,Z554⟩,(R u57 Z1242 57),(R u37 Z1959 37),Z2841⟩,⟨⟨Z763,Z3935,Z763,Z763⟩,Z1437,(R u108 Z2252 108),(R (R (R (R Z3073 u44 44) u59 59) u64 64) u188 188)⟩⟩,⟨⟨⟨Z139,Z3321,Z139,Z139⟩,⟨Z968,(R Z4061 u56 56),Z968,Z968⟩,Z1582,Z2430⟩,⟨⟨(R u65 Z447 65),Z3578,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u21 Z1130 21),Z4143,(R u21 Z1130 21),(R u21 Z1130 21)⟩,Z1808,Z2677⟩,⟨⟨(R u108 Z598 108),Z3823,(R u108 Z598 108),(R u108 Z598 108)⟩,(R Z1310 u28 28),Z2009,Z2899⟩,⟨⟨Z784,(R Z3957 u56 56),Z784,Z784⟩,(R u85 Z1490 85),(R u37 Z2278 37),(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3395,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z999,(R Z4081 u42 42),Z999,Z999⟩,Z1605,Z2475⟩,⟨⟨Z495,Z3635,Z495,Z495⟩,⟨(R u85 Z1170 85),(R Z4162 u56 56),(R u85 Z1170 85),(R u85 Z1170 85)⟩,(R u37 Z1878 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z678,Z3879,Z678,Z678⟩,(R (R Z1363 u28 28) u59 59),(R u100 Z2054 100),(R u57 Z2925 57)⟩,⟨⟨Z807,Z3979,Z807,Z807⟩,Z1517,Z2344,Z3199⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3207 u122 122),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z814,(R Z3995 u42 42),Z814,Z814⟩,Z1527,Z2359⟩,⟨⟨Z188,Z3434,Z188,Z188⟩,⟨(R Z1014 u28 28),Z4086,(R Z1014 u28 28),(R Z1014 u28 28)⟩,(R (R Z1631 u28 28) u64 64),(R u121 Z2516 121)⟩,⟨⟨Z502,Z3649,Z502,Z502⟩,⟨Z1188,Z4167,Z1188,Z1188⟩,(R u101 Z1891 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z702,Z3885,Z702,Z702⟩,Z1372,(R u57 Z2076 57),(R u121 Z2935 121)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3260,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z903,Z4028,Z903,Z903⟩,Z1547,Z2379⟩,⟨⟨Z335,Z3501,Z335,Z335⟩,⟨(R u21 Z1046 21),(R Z4115 u42 42),(R u21 Z1046 21),(R u21 Z1046 21)⟩,(R u37 (R u1 Z1666 1) 37),(R Z2593 u122 122)⟩,⟨⟨Z528,Z3722,Z528,Z528⟩,Z1223,(R u37 Z1915 37),Z2803⟩,⟨⟨Z743,Z3922,Z743,Z743⟩,Z1425,(R Z2168 u122 122),(R u57 Z2955 57)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3305,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z936,Z4047,Z936,Z936⟩,Z1565,Z2414⟩,⟨⟨Z400,Z3551,Z400,Z400⟩,⟨(R u85 Z1103 85),Z4132,(R u85 Z1103 85),(R u85 Z1103 85)⟩,Z1758,Z2644⟩,⟨⟨Z561,Z3783,Z561,Z561⟩,(R u121 Z1268 121),(R u37 Z1970 37),Z2852⟩,⟨⟨Z772,Z3940,Z772,Z772⟩,Z1445,(R u108 Z2259 108),(R u108 Z3097 108)⟩⟩,⟨⟨⟨Z155,Z3328,Z155,Z155⟩,⟨Z979,Z4066,Z979,Z979⟩,Z1587,Z2439⟩,⟨⟨Z460,Z3610,Z460,Z460⟩,⟨(R u21 Z1142 21),Z4148,(R u21 Z1142 21),(R u21 Z1142 21)⟩,(R u108 (R u100 Z1849 100) 108),Z2682⟩,⟨⟨(R Z643 u5 5),Z3835,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1322,(R u100 Z2043 100),Z2907⟩,⟨⟨Z789,Z3964,Z789,Z789⟩,Z1503,(R u101 Z2307 101),Z3158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3232 u59 59) u64 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z825,Z4011,Z825,Z825⟩,Z1533,Z2366⟩,⟨⟨Z287,Z3443,Z287,Z287⟩,⟨Z1018,Z4090,Z1018,Z1018⟩,Z1639,Z2562⟩,⟨⟨Z506,Z3665,Z506,Z506⟩,Z1199,(R u101 Z1896 101),(R Z2776 u56 56)⟩,⟨⟨Z709,Z3897,Z709,Z709⟩,Z1384,(R u121 Z2100 121),(R u121 Z2939 121)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3291,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z921,Z4033,Z921,Z921⟩,Z1551,Z2386⟩,⟨⟨(R Z347 u69 69),Z3510,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u85 Z1062 85),(R Z4119 u42 42),(R u85 Z1062 85),(R u85 Z1062 85)⟩,(R u101 (R u65 Z1698 65) 101),Z2604⟩,⟨⟨Z541,Z3746,Z541,Z541⟩,Z1228,(R u101 Z1937 101),Z2824⟩,⟨⟨Z749,Z3926,Z749,Z749⟩,Z1429,(R (R Z2193 u44 44) u59 59),(R u121 Z3036 121)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3312,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z945,Z4051,Z945,Z945⟩,Z1571,Z2418⟩,⟨⟨Z404,Z3568,Z404,Z404⟩,⟨(R u85 Z1108 85),Z4136,(R u85 Z1108 85),(R u85 Z1108 85)⟩,Z1783,Z2649⟩,⟨⟨Z566,Z3789,Z566,Z566⟩,(R u121 Z1280 121),(R u101 Z1987 101),Z2886⟩,⟨⟨Z776,Z3946,Z776,Z776⟩,Z1470,(R u108 (R u100 Z2263 100) 108),(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3339,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R Z983 u81 81),Z4072,(R Z983 u81 81),(R Z983 u81 81)⟩,Z1592,(R Z2459 u64 64)⟩,⟨⟨Z471,Z3615,Z471,Z471⟩,⟨(R u85 Z1157 85),Z4153,(R u85 Z1157 85),(R u85 Z1157 85)⟩,(R u108 (R u100 Z1858 100) 108),Z2686⟩,⟨⟨Z654,Z3866,Z654,Z654⟩,Z1331,Z2047,Z2911⟩,⟨⟨Z793,(R Z3970 u42 42),Z793,Z793⟩,Z1510,(R u101 Z2320 101),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3237 u59 59),Z35,Z35⟩,⟨(R u21 (R u1 Z842 1) 21),Z4019,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1539,Z2370⟩,⟨⟨Z293,Z3456,Z293,Z293⟩,⟨Z1032,(R Z4096 u56 56),Z1032,Z1032⟩,Z1650,Z2573⟩,⟨⟨Z512,Z3689,Z512,Z512⟩,Z1215,Z1905,Z2792⟩,⟨⟨Z717,(R Z3907 u42 42),Z717,Z717⟩,Z1390,Z2112,(R u121 Z2943 121)⟩⟩,⟨⟨⟨Z87,Z3295,Z87,Z87⟩,⟨Z925,Z4037,Z925,Z925⟩,Z1556,Z2390⟩,⟨⟨Z360,Z3519,Z360,Z360⟩,⟨Z1076,(R Z4123 u42 42),Z1076,Z1076⟩,(R u100 Z1749 100),(R Z2618 u59 59)⟩,⟨⟨Z548,Z3760,Z548,Z548⟩,Z1234,(R u101 Z1941 101),Z2838⟩,⟨⟨Z757,Z3931,Z757,Z757⟩,Z1433,Z2222,(R u121 Z3040 121)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3317,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z957,Z4056,Z957,Z957⟩,Z1577,Z2427⟩,⟨⟨(R u65 Z434 65),Z3574,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u85 Z1112 85),Z4140,(R u85 Z1112 85),(R u85 Z1112 85)⟩,(R u100 Z1798 100),Z2674⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z3817,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1296,(R u101 Z1998 101),Z2893⟩,⟨⟨Z781,Z3952,Z781,Z781⟩,(R u85 Z1482 85),(R u108 (R u100 Z2267 100) 108),(R u57 Z3124 57)⟩⟩,⟨⟨⟨Z178,Z3375,Z178,Z178⟩,⟨Z989,Z4076,Z989,Z989⟩,Z1598,Z2464⟩,⟨⟨Z488,Z3619,Z488,Z488⟩,⟨(R u85 Z1167 85),Z4157,(R u85 Z1167 85),(R u85 Z1167 85)⟩,(R u100 Z1867 100),Z2691⟩,⟨⟨(R Z669 u69 69),Z3875,(R Z669 u69 69),(R Z669 u69 69)⟩,(R Z1339 u122 122),Z2051,(R u57 Z2918 57)⟩,⟨⟨Z797,Z3974,Z797,Z797⟩,Z1514,Z2332,Z3187⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3247,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z897,Z4024,Z897,Z897⟩,Z1543,Z2374⟩,⟨⟨(R Z326 u5 5),Z3467,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1039,Z4100,Z1039,Z1039⟩,Z1656,(R Z2588 u122 122)⟩,⟨⟨Z519,Z3716,Z519,Z519⟩,Z1219,(R u37 Z1909 37),Z2796⟩,⟨⟨Z721,Z3915,Z721,Z721⟩,Z1421,(R u108 Z2154 108),(R u57 Z2948 57)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3301,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z929,Z4042,Z929,Z929⟩,Z1560,Z2399⟩,⟨⟨Z379,Z3525,Z379,Z379⟩,⟨(R u21 Z1082 21),Z4128,(R u21 Z1082 21),(R u21 Z1082 21)⟩,(R u100 Z1753 100),Z2639⟩,⟨⟨Z555,Z3775,Z555,Z555⟩,(R u57 Z1245 57),(R u37 Z1960 37),Z2842⟩,⟨⟨Z764,(R Z3936 u56 56),Z764,Z764⟩,Z1438,(R u108 Z2253 108),(R (R (R (R Z3074 u28 28) u59 59) u64 64) u188 188)⟩⟩,⟨⟨⟨Z141,Z3322,Z141,Z141⟩,⟨Z969,Z4062,Z969,Z969⟩,Z1583,Z2431⟩,⟨⟨(R u65 Z449 65),Z3579,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u21 Z1131 21),(R Z4144 u56 56),(R u21 Z1131 21),(R u21 Z1131 21)⟩,Z1810,Z2678⟩,⟨⟨Z612,Z3824,Z612,Z612⟩,(R Z1311 u28 28),Z2011,Z2900⟩,⟨⟨Z785,Z3958,Z785,Z785⟩,(R u85 Z1493 85),(R u37 Z2281 37),(R u121 Z3143 121)⟩⟩,⟨⟨⟨Z184,Z3399,Z184,Z184⟩,⟨Z1008,(R Z4082 u42 42),Z1008,Z1008⟩,Z1606,(R u108 Z2478 108)⟩,⟨⟨Z497,Z3639,Z497,Z497⟩,⟨(R u85 Z1171 85),(R Z4163 u56 56),(R u85 Z1171 85),(R u85 Z1171 85)⟩,(R u37 Z1879 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z684,Z3880,Z684,Z684⟩,(R (R Z1364 u28 28) u59 59),(R u100 Z2055 100),(R u57 Z2926 57)⟩,⟨⟨Z809,Z3980,Z809,Z809⟩,Z1518,Z2345,Z3200⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3209 u122 122),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z817,Z4001,Z817,Z817⟩,Z1529,Z2361⟩,⟨⟨Z264,Z3436,Z264,Z264⟩,⟨(R Z1015 u28 28),Z4087,(R Z1015 u28 28),(R Z1015 u28 28)⟩,(R (R Z1632 u28 28) u64 64),(R Z2537 u81 81)⟩,⟨⟨Z503,Z3651,Z503,Z503⟩,Z1190,(R u101 Z1892 101),Z2753⟩,⟨⟨Z705,Z3886,Z705,Z705⟩,Z1373,(R u57 Z2080 57),(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3261,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z904,(R Z4030 u56 56),Z904,Z904⟩,Z1548,Z2382⟩,⟨⟨Z343,Z3505,Z343,Z343⟩,⟨(R u21 Z1052 21),(R Z4116 u42 42),(R u21 Z1052 21),(R u21 Z1052 21)⟩,(R u37 (R u1 Z1672 1) 37),Z2594⟩,⟨⟨Z531,Z3724,Z531,Z531⟩,Z1224,(R u101 Z1933 101),Z2804⟩,⟨⟨Z746,Z3923,Z746,Z746⟩,Z1426,Z2170,(R u121 Z3026 121)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3306,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z941,Z4048,Z941,Z941⟩,Z1566,Z2415⟩,⟨⟨Z401,Z3563,Z401,Z401⟩,⟨(R u85 Z1104 85),Z4133,(R u85 Z1104 85),(R u85 Z1104 85)⟩,Z1763,Z2645⟩,⟨⟨Z562,Z3784,Z562,Z562⟩,(R u121 Z1271 121),(R u37 Z1972 37),Z2855⟩,⟨⟨Z773,Z3943,Z773,Z773⟩,Z1446,(R u108 (R u100 Z2260 100) 108),(R Z3100 u122 122)⟩⟩,⟨⟨⟨Z158,Z3331,Z158,Z158⟩,⟨Z980,(R Z4068 u42 42),Z980,Z980⟩,Z1588,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z462,Z3611,Z462,Z462⟩,⟨(R u21 Z1143 21),(R Z4150 u56 56),(R u21 Z1143 21),(R u21 Z1143 21)⟩,(R u108 (R u100 Z1852 100) 108),(R u100 Z2683 100)⟩,⟨⟨Z645,Z3841,Z645,Z645⟩,Z1325,(R u100 Z2044 100),Z2908⟩,⟨⟨Z790,Z3965,Z790,Z790⟩,Z1504,(R u101 Z2310 101),Z3178⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3233 u59 59) u64 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z828,Z4013,Z828,Z828⟩,Z1536,Z2367⟩,⟨⟨Z288,Z3446,Z288,Z288⟩,⟨Z1020,Z4091,Z1020,Z1020⟩,Z1643,Z2563⟩,⟨⟨Z507,Z3666,Z507,Z507⟩,(R Z1205 u56 56),(R u101 Z1898 101),(R Z2777 u56 56)⟩,⟨⟨Z710,Z3900,Z710,Z710⟩,Z1385,(R u121 Z2102 121),(R u121 Z2940 121)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3292,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z922,Z4034,Z922,Z922⟩,Z1552,Z2387⟩,⟨⟨(R Z349 u69 69),Z3512,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u85 Z1064 85),(R (R Z4120 u42 42) u56 56),(R u85 Z1064 85),(R u85 Z1064 85)⟩,(R u101 (R u65 Z1703 65) 101),Z2613⟩,⟨⟨Z543,Z3756,Z543,Z543⟩,Z1229,(R u101 Z1938 101),(R Z2829 u56 56)⟩,⟨⟨Z751,Z3927,Z751,Z751⟩,Z1430,(R (R Z2194 u44 44) u59 59),(R u121 Z3037 121)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3313,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z946,Z4052,Z946,Z946⟩,Z1572,Z2420⟩,⟨⟨Z405,Z3569,Z405,Z405⟩,⟨(R u85 Z1109 85),(R Z4137 u56 56),(R u85 Z1109 85),(R u85 Z1109 85)⟩,Z1785,Z2651⟩,⟨⟨(R Z586 u28 28),Z3792,(R Z586 u28 28),(R Z586 u28 28)⟩,(R Z1282 u81 81),(R u101 Z1995 101),Z2887⟩,⟨⟨Z777,Z3948,Z777,Z777⟩,(R u85 Z1475 85),(R u108 (R u100 Z2264 100) 108),(R u57 Z3112 57)⟩⟩,⟨⟨⟨Z175,Z3341,Z175,Z175⟩,⟨(R Z985 u81 81),Z4073,(R Z985 u81 81),(R Z985 u81 81)⟩,Z1595,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z473,Z3616,Z473,Z473⟩,⟨(R u85 Z1158 85),(R Z4154 u56 56),(R u85 Z1158 85),(R u85 Z1158 85)⟩,(R u108 (R u100 Z1859 100) 108),Z2688⟩,⟨⟨Z656,Z3868,Z656,Z656⟩,(R Z1336 u122 122),(R u100 Z2048 100),(R u57 Z2915 57)⟩,⟨⟨Z794,Z3971,Z794,Z794⟩,Z1511,(R u101 Z2322 101),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3239,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z883,Z4020,Z883,Z883⟩,Z1540,Z2371⟩,⟨⟨(R Z296 u69 69),Z3458,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1036,Z4097,Z1036,Z1036⟩,Z1653,Z2574⟩,⟨⟨Z515,Z3690,Z515,Z515⟩,Z1216,(R u37 Z1906 37),Z2793⟩,⟨⟨Z718,Z3908,Z718,Z718⟩,Z1391,(R u108 Z2144 108),(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3297,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z926,(R Z4039 u42 42),Z926,Z926⟩,Z1557,Z2392⟩,⟨⟨Z371,Z3521,Z371,Z371⟩,⟨(R u21 Z1077 21),Z4124,(R u21 Z1077 21),(R u21 Z1077 21)⟩,(R u100 Z1750 100),(R Z2620 u59 59)⟩,⟨⟨Z550,Z3762,Z550,Z550⟩,Z1235,Z1957,Z2839⟩,⟨⟨Z759,Z3932,Z759,Z759⟩,Z1434,(R u108 Z2250 108),(R u121 Z3041 121)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3318,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z959,Z4057,Z959,Z959⟩,Z1579,Z2428⟩,⟨⟨(R u65 Z441 65),Z3575,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1128,Z4141,Z1128,Z1128⟩,(R u100 Z1799 100),Z2675⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z3820,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z1305,(R u101 Z1999 101),Z2894⟩,⟨⟨Z782,Z3953,Z782,Z782⟩,(R u85 Z1487 85),(R u108 (R u100 Z2269 100) 108),(R u121 Z3132 121)⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3388,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z990,Z4077,Z990,Z990⟩,Z1599,(R u108 Z2468 108)⟩,⟨⟨Z491,Z3620,Z491,Z491⟩,⟨(R u85 Z1168 85),Z4158,(R u85 Z1168 85),(R u85 Z1168 85)⟩,(R u37 Z1873 37),(R u100 Z2692 100)⟩,⟨⟨(R Z670 u69 69),Z3876,(R Z670 u69 69),(R Z670 u69 69)⟩,(R Z1340 u122 122),Z2052,(R u57 Z2923 57)⟩,⟨⟨Z805,(R Z3977 u56 56),Z805,Z805⟩,Z1515,Z2333,Z3192⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3252,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z898,Z4025,Z898,Z898⟩,Z1544,Z2375⟩,⟨⟨Z331,Z3488,Z331,Z331⟩,⟨Z1040,Z4101,Z1040,Z1040⟩,Z1657,(R Z2589 u122 122)⟩,⟨⟨Z520,Z3718,Z520,Z520⟩,Z1220,(R u37 Z1911 37),Z2797⟩,⟨⟨Z722,Z3916,Z722,Z722⟩,Z1422,(R u108 Z2156 108),(R u57 Z2950 57)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3302,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z930 u81 81),Z4043,(R Z930 u81 81),(R Z930 u81 81)⟩,Z1561,Z2401⟩,⟨⟨Z391,Z3545,Z391,Z391⟩,⟨(R u21 Z1083 21),(R Z4129 u56 56),(R u21 Z1083 21),(R u21 Z1083 21)⟩,(R u100 Z1754 100),Z2641⟩,⟨⟨Z557,Z3776,Z557,Z557⟩,(R u57 Z1248 57),(R u37 Z1961 37),Z2849⟩,⟨⟨Z765,Z3937,Z765,Z765⟩,Z1441,(R u108 (R u100 Z2254 100) 108),(R (R (R (R (R Z3075 u28 28) u44 44) u59 59) u64 64) u188 188)⟩⟩,⟨⟨⟨Z146,Z3323,Z146,Z146⟩,⟨Z970,Z4063,Z970,Z970⟩,Z1584,Z2433⟩,⟨⟨(R u65 Z450 65),Z3591,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u21 Z1132 21),Z4145,(R u21 Z1132 21),(R u21 Z1132 21)⟩,Z1817,(R u100 Z2679 100)⟩,⟨⟨Z618,Z3825,Z618,Z618⟩,(R Z1312 u28 28),Z2020,Z2901⟩,⟨⟨Z786,Z3959,Z786,Z786⟩,Z1496,(R u37 Z2284 37),(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3417,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R Z1010 u28 28),Z4083,(R Z1010 u28 28),(R Z1010 u28 28)⟩,Z1608,Z2485⟩,⟨⟨Z498,Z3641,Z498,Z498⟩,⟨Z1180,(R Z4164 u56 56),Z1180,Z1180⟩,(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z690,Z3881,Z690,Z690⟩,(R (R Z1365 u28 28) u59 59),(R u100 Z2056 100),(R u57 Z2927 57)⟩,⟨⟨Z811,Z3981,Z811,Z811⟩,Z1519,(R Z2354 u42 42),Z3204⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z3210 u122 122),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z818,Z4003,Z818,Z818⟩,Z1530,Z2362⟩,⟨⟨(R Z270 u5 5),Z3437,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1016,Z4088,Z1016,Z1016⟩,Z1633,Z2541⟩,⟨⟨Z504,Z3661,Z504,Z504⟩,Z1193,(R u101 Z1894 101),Z2770⟩,⟨⟨Z706,Z3895,Z706,Z706⟩,Z1375,(R u57 Z2083 57),(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3262,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z906,Z4031,Z906,Z906⟩,Z1549,Z2383⟩,⟨⟨Z344,Z3508,Z344,Z344⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z4117 u42 42),(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,(R u37 (R u1 Z1677 1) 37),Z2600⟩,⟨⟨Z532,Z3733,Z532,Z532⟩,Z1226,(R u101 Z1934 101),Z2806⟩,⟨⟨Z747,Z3924,Z747,Z747⟩,Z1427,Z2188,(R u121 Z3027 121)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3307,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z943,Z4049,Z943,Z943⟩,Z1569,Z2416⟩,⟨⟨Z402,Z3564,Z402,Z402⟩,⟨(R u85 Z1106 85),Z4134,(R u85 Z1106 85),(R u85 Z1106 85)⟩,Z1765,Z2646⟩,⟨⟨Z563,Z3786,Z563,Z563⟩,(R u121 Z1274 121),(R u101 Z1985 101),Z2856⟩,⟨⟨Z774,Z3944,Z774,Z774⟩,(R u21 Z1449 21),(R u108 Z2261 108),Z3105⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3333,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z981,Z4069,Z981,Z981⟩,Z1589,(R Z2457 u44 44)⟩,⟨⟨Z465,Z3613,Z465,Z465⟩,⟨(R u21 Z1144 21),Z4151,(R u21 Z1144 21),(R u21 Z1144 21)⟩,(R u108 (R u100 Z1853 100) 108),Z2684⟩,⟨⟨Z647,Z3854,Z647,Z647⟩,Z1326,Z2045,Z2909⟩,⟨⟨Z791,Z3966,Z791,Z791⟩,Z1506,(R u101 Z2311 101),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3234 u59 59) u64 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z829,Z4017,Z829,Z829⟩,Z1537,Z2368⟩,⟨⟨Z290,Z3447,Z290,Z290⟩,⟨Z1026,Z4092,Z1026,Z1026⟩,Z1644,Z2565⟩,⟨⟨Z508,Z3668,Z508,Z508⟩,Z1213,(R u101 Z1901 101),Z2790⟩,⟨⟨Z713,Z3903,Z713,Z713⟩,Z1388,(R u121 Z2106 121),(R u121 Z2941 121)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3293,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z923,Z4035,Z923,Z923⟩,Z1553,Z2388⟩,⟨⟨(R Z352 u69 69),Z3515,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u85 Z1066 85),(R Z4121 u42 42),(R u85 Z1066 85),(R u85 Z1066 85)⟩,(R u101 (R u65 Z1704 65) 101),(R Z2615 u59 59)⟩,⟨⟨Z544,Z3758,Z544,Z544⟩,Z1230,(R u101 Z1939 101),(R Z2830 u56 56)⟩,⟨⟨Z753,(R Z3929 u42 42),Z753,Z753⟩,Z1431,(R (R Z2195 u44 44) u59 59),(R u121 Z3038 121)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3315,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z954,(R Z4054 u42 42),Z954,Z954⟩,Z1573,Z2424⟩,⟨⟨(R u1 Z408 1),Z3570,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u85 Z1110 85),Z4138,(R u85 Z1110 85),(R u85 Z1110 85)⟩,(R Z1788 u36 36),Z2656⟩,⟨⟨(R Z587 u44 44),Z3810,(R Z587 u44 44),(R Z587 u44 44)⟩,Z1288,(R u101 Z1996 101),Z2888⟩,⟨⟨Z778,(R Z3950 u42 42),Z778,Z778⟩,(R u85 Z1478 85),(R u108 Z2265 108),(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3351,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R Z986 u81 81),Z4074,(R Z986 u81 81),(R Z986 u81 81)⟩,Z1596,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z476,Z3617,Z476,Z476⟩,⟨(R u85 Z1159 85),(R Z4155 u56 56),(R u85 Z1159 85),(R u85 Z1159 85)⟩,(R u108 (R u100 Z1862 100) 108),(R u100 Z2689 100)⟩,⟨⟨Z660,Z3873,Z660,Z660⟩,(R Z1337 u122 122),(R u100 Z2049 100),(R u57 Z2916 57)⟩,⟨⟨Z795,Z3972,Z795,Z795⟩,Z1512,Z2325,Z3183⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3245,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z894,Z4021,Z894,Z894⟩,Z1541,Z2372⟩,⟨⟨(R Z297 u69 69),Z3460,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1037,Z4098,Z1037,Z1037⟩,Z1654,Z2580⟩,⟨⟨Z516,Z3691,Z516,Z516⟩,Z1217,(R u37 Z1907 37),Z2794⟩,⟨⟨Z719,Z3909,Z719,Z719⟩,Z1392,Z2150,(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3298,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z927,Z4040,Z927,Z927⟩,Z1558,Z2394⟩,⟨⟨Z372,Z3522,Z372,Z372⟩,⟨(R u21 Z1078 21),Z4125,(R u21 Z1078 21),(R u21 Z1078 21)⟩,(R u100 Z1751 100),Z2630⟩,⟨⟨Z551,Z3763,Z551,Z551⟩,(R u57 Z1239 57),Z1958,Z2840⟩,⟨⟨Z761,Z3933,Z761,Z761⟩,Z1435,(R u108 (R u100 Z2251 100) 108),Z3052⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3319,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z967,Z4058,Z967,Z967⟩,Z1580,Z2429⟩,⟨⟨(R u65 Z443 65),Z3577,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1129,Z4142,Z1129,Z1129⟩,(R u100 Z1801 100),(R u100 Z2676 100)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z3821,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R Z1309 u28 28),(R u101 Z2000 101),Z2896⟩,⟨⟨Z783,Z3954,Z783,Z783⟩,(R u85 Z1488 85),Z2276,(R u121 Z3137 121)⟩⟩,⟨⟨⟨Z181,Z3390,Z181,Z181⟩,⟨Z996,Z4078,Z996,Z996⟩,Z1603,(R u108 Z2473 108)⟩,⟨⟨Z492,Z3632,Z492,Z492⟩,⟨(R u85 Z1169 85),Z4161,(R u85 Z1169 85),(R u85 Z1169 85)⟩,(R u37 Z1875 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z671,Z3878,Z671,Z671⟩,Z1341,Z2053,(R u57 Z2924 57)⟩,⟨⟨Z806,Z3978,Z806,Z806⟩,Z1516,Z2343,Z3198⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3258,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z899,Z4026,Z899,Z899⟩,Z1545,Z2376⟩,⟨⟨Z333,Z3491,Z333,Z333⟩,⟨Z1041,Z4102,Z1041,Z1041⟩,Z1658,(R Z2591 u122 122)⟩,⟨⟨Z521,Z3719,Z521,Z521⟩,Z1221,(R u37 Z1912 37),Z2799⟩,⟨⟨Z723,Z3918,Z723,Z723⟩,Z1423,(R u108 Z2158 108),(R u57 Z2951 57)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3303,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z932 u81 81),Z4044,(R Z932 u81 81),(R Z932 u81 81)⟩,Z1562,Z2411⟩,⟨⟨Z395,Z3546,Z395,Z395⟩,⟨(R u21 Z1085 21),Z4130,(R u21 Z1085 21),(R u21 Z1085 21)⟩,Z1755,Z2642⟩,⟨⟨Z558,Z3778,Z558,Z558⟩,(R u57 Z1251 57),(R u37 Z1962 37),Z2850⟩,⟨⟨Z766,Z3938,Z766,Z766⟩,Z1443,(R u108 (R u100 Z2257 100) 108),(R (R (R (R Z3076 u28 28) u44 44) u59 59) u188 188)⟩⟩,⟨⟨⟨Z149,Z3325,Z149,Z149⟩,⟨Z971,Z4064,Z971,Z971⟩,Z1585,Z2435⟩,⟨⟨Z455,Z3602,Z455,Z455⟩,⟨(R u21 Z1133 21),Z4146,(R u21 Z1133 21),(R u21 Z1133 21)⟩,(R u100 Z1845 100),Z2680⟩,⟨⟨(R Z639 u5 5),Z3830,(R Z639 u5 5),(R Z639 u5 5)⟩,Z1313,Z2026,Z2903⟩,⟨⟨Z787,Z3960,Z787,Z787⟩,Z1500,Z2299,(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3432,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R Z1011 u28 28),Z4084,(R Z1011 u28 28),(R Z1011 u28 28)⟩,(R (R Z1628 u28 28) u64 64),Z2488⟩,⟨⟨Z499,Z3645,Z499,Z499⟩,⟨Z1182,Z4165,Z1182,Z1182⟩,(R u101 Z1889 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z695,Z3882,Z695,Z695⟩,(R (R Z1366 u28 28) u59 59),Z2057,(R u57 Z2928 57)⟩,⟨⟨Z812,Z3983,Z812,Z812⟩,Z1520,Z2356,(R Z3205 u122 122)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
