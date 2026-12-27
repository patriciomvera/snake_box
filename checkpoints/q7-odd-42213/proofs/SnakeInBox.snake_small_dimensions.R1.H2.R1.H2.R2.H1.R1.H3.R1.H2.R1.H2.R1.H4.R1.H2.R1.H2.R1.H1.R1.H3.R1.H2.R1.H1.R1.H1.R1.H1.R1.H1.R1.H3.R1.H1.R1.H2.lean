import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s1652298 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16913465464) (lf 57349) (lf 57349)) (lf 4228243495) (lf 123159866572952) (lf 3522869)) (node (lf 927837190414786694) (lf 101717107875993) (lf 9445746397715736690848) (lf 3416479)) (node (lf 51131384569883) (lf 140200551866527) (lf 140203773452463) (lf 139648580960286)) (node (lf 811043) (lf 936859236700815496) (lf 141304359002337) (lf 131953610063926))) (node (node (lf 11074117765) (lf 35737416572945) (lf 139103322218715) (lf 3342661)) (node (lf 100615582834835) (lf 12819341499) (lf 15503769766) (lf 136349106503696)) (node (lf 8191075032088930599054) (lf 11806492703664705503264) (lf 203417839222834) (lf 15435874339)) (node (lf 8412526040113556504708) (lf 14832771277) (lf 141303956119745) (lf 15302418532))) (node (node (lf 1122313) (lf 7084346957107568115856) (lf 6376087583) (lf 3424599)) (node (lf 153933775577096) (lf 139101174472885) (lf 8120999977) (lf 131951596797976)) (node (lf 35736342732825) (lf 5167980613) (lf 16980484285) (lf 13087604776)) (node (lf 2751782949) (lf 1712209) (lf 3391763) (lf 125359358771296))) (node (node (lf 92919001391241) (lf 170428463505458) (lf 1843297) (lf 3285391)) (node (lf 7969822190145161560200) (lf 69823216705591) (lf 139104396091565) (lf 16912711708)) (node (lf 106113677910161) (lf 6912860231) (lf 1153061708313116862) (lf 125356405981236)) (node (lf 1532079) (lf 132506252353681) (lf 3326245) (lf 15772467302)))) (node (node (node (lf 1106053) (lf 11879702695) (lf 6376104027) (lf 3522871)) (node (lf 7674638256168252850312) (lf 106115288703129) (lf 6778806309) (lf 3506559)) (node (lf 10478164998020239958028) (lf 140200551768223) (lf 9372022478413690945710) (lf 12080930868)) (node (lf 29140078370853) (lf 1486246157188972620) (lf 141304358969537) (lf 13087801408))) (node (node (lf 7231862348606289805445) (lf 97318524493969) (lf 123709890863261) (lf 3195211)) (node (lf 100615985488019) (lf 1548349) (lf 6913040457) (lf 10939990040)) (node (lf 8191210140077751713934) (lf 106115557171377) (lf 2072805) (lf 1925283)) (node (lf 88859811084653856798556166) (lf 15906611405) (lf 3187075) (lf 16644595832))) (node (node (lf 40133852274697) (lf 3959857203) (lf 105785658228184424664121374) (lf 3178845)) (node (lf 119307817394327) (lf 139100905906333) (lf 7583899689) (lf 86871887822876)) (node (lf 53330676293661) (lf 5167947781) (lf 2089087) (lf 126455112319016)) (node (lf 101716705222823) (lf 62128917192777) (lf 3424537) (lf 131956428636256))) (node (node (lf 6198790635083801870468) (lf 105015777091751) (lf 12987084341976450695248) (lf 3359091)) (node (lf 10404369013426501156891) (lf 69823216672799) (lf 9298226494919463764140) (lf 98966650126366)) (node (lf 106113677893785) (lf 127007083520135) (lf 70927023808609) (lf 131953475846196)) (node (lf 1417261) (lf 2785348) (lf 3326247) (lf 139653412798566)))) (node (node (node (lf 1597575) (lf 11745419407) (lf 122060556427418) (lf 3408193)) (node (lf 10403111059) (lf 136902151184553) (lf 129757741613220) (lf 85771570872336)) (node (lf 1302559) (lf 35738356260897) (lf 132507192107185) (lf 12886237248)) (node (lf 88255274378863047984037892) (lf 1794255) (lf 141304224751857) (lf 126456722931776))) (node (node (lf 4765048839) (lf 106114751766697) (lf 1826911) (lf 3375445)) (node (lf 819738705199775878) (lf 33538661785629) (lf 7584145449) (lf 105563317338136)) (node (lf 35736342749213) (lf 9445602264933595545776) (lf 25233981561) (lf 16644333688)) (node (lf 127005875314855) (lf 6375989319) (lf 3350935) (lf 125357748158536))) (node (node (lf 92919001325703) (lf 1482805) (lf 123710025097375) (lf 3318163)) (node (lf 101715094446217) (lf 35738356244535) (lf 876643) (lf 100066027552796)) (node (lf 53330676293649) (lf 112713432342661) (lf 14093889002893577404510) (lf 136350717116456)) (node (lf 828755251310133384) (lf 132505178595529) (lf 3162395) (lf 126459138850916))) (node (node (lf 86321394720901) (lf 855785096552431766) (lf 12987084341976316379168) (lf 3375481)) (node (lf 120407194837147) (lf 106115691372719) (lf 69826572574767) (lf 123155906297886)) (node (lf 106113677861009) (lf 4899528773) (lf 70927023611969) (lf 105565330604086)) (node (lf 12685025453) (lf 2801758) (lf 3260715) (lf 16644923512)))) (node (node (node (lf 4630585349) (lf 1450033) (lf 6510321741) (lf 3547567)) (node (lf 99516339658901) (lf 1531963) (lf 131407143297191) (lf 109960827043856)) (node (lf 10551960982613777399822) (lf 11806208975238779502624) (lf 1085498367919390896) (lf 15033172003)) (node (lf 99517145063557) (lf 1053962173398220994) (lf 141304224686273) (lf 16913006656))) (node (node (lf 13355786375) (lf 106114751733905) (lf 8523620447) (lf 3490133)) (node (lf 153933775577096) (lf 139101174472891) (lf 8121098341) (lf 125354526933016)) (node (lf 53328528793625) (lf 9445602263833815416992) (lf 8523833403) (lf 17046986878)) (node (lf 6715398561535624495238) (lf 14966972615) (lf 3547567) (lf 131954818023496))) (node (node (lf 110510650499205) (lf 169328817643556) (lf 1008928926708908190) (lf 3514795)) (node (lf 7969714099905612644488) (lf 69823350956087) (lf 139104396091621) (lf 126454307012636)) (node (lf 123705863954589) (lf 1630279) (lf 141304358887615) (lf 105565196386356)) (node (lf 1433773) (lf 132506252353741) (lf 3522847) (lf 136354743648356))) (node (node (lf 25840603766799) (lf 104465886920854) (lf 9445746397716005191888) (lf 3506553)) (node (lf 120409073868947) (lf 140200686117039) (lf 132507192058031) (lf 15771877406)) (node (lf 1335331) (lf 5436416069) (lf 70926084087873) (lf 125356540198966)) (node (lf 15906218149) (lf 123709622395033) (lf 3375413) (lf 17047576702))))) (node (node (node (node (node (lf 155653) (lf 139654620758136) (lf 155653) (lf 155653)) (lf 7449600047) (lf 136354476007576) (lf 3359031)) (node (lf 927837191354310790) (lf 136901614297257) (lf 9445746396616225063072) (lf 3359103)) (node (lf 51131384602653) (lf 105015642808479) (lf 131407143362735) (lf 11274616867)) (node (lf 1351843) (lf 972888033719779464) (lf 141304359002305) (lf 136351656640566))) (node (node (lf 11074183301) (lf 62125695639569) (lf 123709890977949) (lf 3293511)) (node (lf 87421443301511) (lf 12685107355) (lf 130857387475110) (lf 16912613392)) (node (lf 8191210140627843104918) (lf 11806492703664571285536) (lf 2072825) (lf 15436374118)) (node (lf 1368103) (lf 15906513101) (lf 141303419248833) (lf 15436636262))) (node (node (lf 22541666164743) (lf 8855301943827497320616) (lf 8523604047) (lf 3473751)) (node (lf 119307280507029) (lf 106115557073053) (lf 6778593321) (lf 136349643374616)) (node (lf 53328528777241) (lf 6778593349) (lf 16980353213) (lf 109962437656616)) (node (lf 2751766537) (lf 62128917192783) (lf 3490067) (lf 126458870415456))) (node (node (lf 110511187435657) (lf 170427993702438) (lf 53332690051153) (lf 3342703)) (node (lf 1269787) (lf 69823216705567) (lf 132507057627309) (lf 139648446742556)) (node (lf 123705863954577) (lf 5302181895) (lf 140203706269886) (lf 126455917625396)) (node (lf 1925295) (lf 8265082710607389065360) (lf 3162407) (lf 131956831289446)))) (node (node (node (lf 1204357) (lf 12819243183) (lf 14967087323) (lf 3277117)) (node (lf 7674638256168252833928) (lf 101716973658265) (lf 7315693637) (lf 3539327)) (node (lf 8117414157133615939732) (lf 7084410014100092207262) (lf 1974385) (lf 12214255651)) (node (lf 29139809902597) (lf 1695949) (lf 141304358904033) (lf 109964048269376))) (node (node (lf 1105927) (lf 132503030849705) (lf 139103322218653) (lf 3244363)) (node (lf 100615985488007) (lf 35738222026805) (lf 6913040425) (lf 92369177608216)) (node (lf 1318945) (lf 106115557171361) (lf 2072757) (lf 16107044899)) (node (lf 100617059377319) (lf 15906480269) (lf 3227907) (lf 2064579))) (node (node (lf 40134926082057) (lf 3557187603) (lf 140202833862875) (lf 3277149)) (node (lf 101715094462601) (lf 7084401006900703232156) (lf 8120770601) (lf 10940022812)) (node (lf 35736342700049) (lf 6778560517) (lf 70927023824991) (lf 11275165736)) (node (lf 101716705222821) (lf 53331750363153) (lf 3473689) (lf 136354475212896))) (node (node (lf 7379382255801213173892) (lf 105015777091735) (lf 12986944728738600452128) (lf 3391859)) (node (lf 10404369013426366930962) (lf 106115691405495) (lf 1957999) (lf 100066161770526)) (node (lf 123705863938201) (lf 927851487757353094) (lf 70927023808577) (lf 136351522422836)) (node (lf 4094009381) (lf 22817767492) (lf 3457321) (lf 16107044971)))) (node (node (node (lf 1335443) (lf 16040452263) (lf 1810525) (lf 3440961)) (node (lf 86321931657363) (lf 136902151184537) (lf 1892455) (lf 86871082516496)) (node (lf 52231030448159) (lf 70922862583869) (lf 141303419363537) (lf 1597603)) (node (lf 99517413531813) (lf 1925327) (lf 141304224751841) (lf 15772155968))) (node (node (lf 9666409167489381498887) (lf 132503030833321) (lf 6510338139) (lf 3391829)) (node (lf 819742003801809030) (lf 11658630518499585654812) (lf 8121016393) (lf 13087473688)) (node (lf 53328528793629) (lf 9445602264933595545760) (lf 17249018041) (lf 2064419)) (node (lf 127004935774343) (lf 7449731143) (lf 3416479) (lf 126457259802696))) (node (node (lf 110511187370119) (lf 169328817643570) (lf 140202833862815) (lf 3375457)) (node (lf 119307280490633) (lf 69823350956091) (lf 1007723) (lf 105563585773596)) (node (lf 88521357631641) (lf 125907571875973) (lf 14093889002893577273406) (lf 16912810024)) (node (lf 828759099802173576) (lf 132506252353743) (lf 3326235) (lf 15301697636))) (node (node (lf 112710479093893) (lf 104465954168998) (lf 123710025113761) (lf 3408249)) (node (lf 120409073885339) (lf 106115691372703) (lf 110620845065368920025317422) (lf 125354929586206)) (node (lf 123705863905425) (lf 40136939708425) (lf 70926621089889) (lf 13087719478)) (node (lf 15906250925) (lf 2801734) (lf 3309867) (lf 2064491)))) (node (node (node (lf 4630814725) (lf 35737416622097) (lf 6510321693) (lf 3178821)) (node (lf 99516071190661) (lf 4228358203) (lf 15973802182) (lf 125353990062096)) (node (lf 88521357615255) (lf 11806492703664705601584) (lf 1153054011731607728) (lf 15033720928)) (node (lf 125906229469349) (lf 6241787981) (lf 141304224555201) (lf 139650862661696))) (node (node (lf 11208417415) (lf 132504104607913) (lf 6510338079) (lf 3539285)) (node (lf 18790744089) (lf 139100906021021) (lf 7584129097) (lf 126454038577176)) (node (lf 53328528793617) (lf 1614019) (lf 17249050845) (lf 98967321215016)) (node (lf 8486285992611741450374) (lf 16040714439) (lf 3383707) (lf 136352864600136))) (node (node (lf 92919001325701) (lf 846777897163456660) (lf 1144037465621479582) (lf 3342691)) (node (lf 7969822190145161576596) (lf 69823350956079) (lf 132507057823949) (lf 15771861020)) (node (lf 88521357598865) (lf 5302198343) (lf 140754603065566) (lf 13087703092)) (node (lf 1417379) (lf 132506252353737) (lf 3178789) (lf 16913301604))) (node (node (lf 43433863536647) (lf 106115288719529) (lf 8302034753247350751392) (lf 3539321)) (node (lf 981871590655615122) (lf 140200686117023) (lf 140203907735759) (lf 131951999451166)) (node (lf 303139) (lf 4899512329) (lf 14167680482237615964224) (lf 126456051843126)) (node (lf 15906349229) (lf 136904298930329) (lf 3391797) (lf 136355548954736))))) (node (node (node (node (node (lf 155655) (lf 17047715966) (lf 155655) (lf 155655)) (lf 7449468943) (lf 136354006106264) (lf 3408183)) (node (lf 114908697059465) (lf 136901614297241) (lf 13060772241828668530722) (lf 3383707)) (node (lf 10478164982626875817996) (lf 140200551833775) (lf 8855513644349823500462) (lf 11275624488)) (node (lf 1368227) (lf 972891882211819656) (lf 141304358969585) (lf 16912924726))) (node (node (lf 13221666949) (lf 62126769446929) (lf 139103053766813) (lf 3342663)) (node (lf 100615985504407) (lf 12819325083) (lf 7584145509) (lf 85772107743256)) (node (lf 8191210140627843104910) (lf 106115691389105) (lf 2040037) (lf 1925155)) (node (lf 30239724216359) (lf 14832738501) (lf 9482770506746634698944) (lf 1925315))) (node (node (lf 22541666164741) (lf 8855301943827497320592) (lf 6375989279) (lf 3490135)) (node (lf 88520954929289) (lf 139101174472877) (lf 8121098313) (lf 16912678936)) (node (lf 35736342732817) (lf 4899512325) (lf 139104127525053) (lf 123156577386536)) (node (lf 10920688686960707141640) (lf 53331750412305) (lf 3375385) (lf 15033262176))) (node (node (lf 110512261177481) (lf 170428463505446) (lf 70925010329693) (lf 3457393)) (node (lf 32437673631771) (lf 34638307647519) (lf 8855504637150434525356) (lf 10940039198)) (node (lf 123708011454623) (lf 12027736546106405347334) (lf 2105473) (lf 12080472116)) (node (lf 1925307) (lf 22817767492) (lf 3227943) (lf 136354877866086)))) (node (node (node (lf 1597573) (lf 16040468655) (lf 14832853147) (lf 3350935)) (node (lf 150636448661523) (lf 136901614280857) (lf 6778560549) (lf 3211649)) (node (lf 8117414155484147122316) (lf 9371806279240076607646) (lf 111225898279995991998988336) (lf 12215148598)) (node (lf 55528894308389) (lf 1794253) (lf 141304358904001) (lf 123158187999296))) (node (node (lf 4764803079) (lf 106114751783057) (lf 139103053652125) (lf 3293515)) (node (lf 711652314142883974) (lf 35738221977645) (lf 8121098343) (lf 98966247473176)) (node (lf 18144022470681) (lf 106115288670369) (lf 1876149) (lf 16107462768)) (node (lf 127005338443943) (lf 8707854109071898083468) (lf 3252619) (lf 17047249022))) (node (node (lf 79791760605864921497911300) (lf 3959873587) (lf 123710025195679) (lf 3293533)) (node (lf 119309428007063) (lf 9298010295745849426076) (lf 13282160192310947151912) (lf 92369446043676)) (node (lf 53328528744465) (lf 11953940561512800755716) (lf 70927023726687) (lf 15771959336)) (node (lf 828759099802173604) (lf 62128917192721) (lf 3490073) (lf 16913268832))) (node (node (lf 24740957921293) (lf 101717107859607) (lf 12987084341976450695200) (lf 3539315)) (node (lf 87421711769747) (lf 106115691405471) (lf 69826572574823) (lf 105563719991326)) (node (lf 106113677893777) (lf 1035941177349128326) (lf 70927023743073) (lf 16912908340)) (node (lf 4094009357) (lf 22952001606) (lf 3162411) (lf 16108052592)))) (node (node (node (lf 1597587) (lf 12819226767) (lf 6510321755) (lf 3506497)) (node (lf 99516071190675) (lf 136901614182553) (lf 7449927751) (lf 92368640737296)) (node (lf 10551960982613844549658) (lf 70922862583841) (lf 1153054011731837136) (lf 13422362659)) (node (lf 95119098552453) (lf 1794243) (lf 141304224751809) (lf 131954281152576))) (node (node (lf 10134560903) (lf 106114751766673) (lf 69825498701915) (lf 3424597)) (node (lf 819742003734659206) (lf 106115557187765) (lf 8121016361) (lf 109961363914776)) (node (lf 18144022437905) (lf 9445602264933595480224) (lf 140754200232120) (lf 2064547)) (node (lf 127005875364007) (lf 14027448519) (lf 3449251) (lf 13422649416))) (node (node (lf 110512261111943) (lf 169328347856932) (lf 140202699612319) (lf 3408225)) (node (lf 119309428007061) (lf 35738356211759) (lf 1941739) (lf 109961632350236)) (node (lf 88521357631633) (lf 918844288368394372) (lf 14093889002892771967038) (lf 139649252048936)) (node (lf 828759099802157192) (lf 123709085556937) (lf 3440925) (lf 15772450916))) (node (node (lf 112711552966797) (lf 104465954168982) (lf 123709890896033) (lf 3424633)) (node (lf 102815008776339) (lf 140200686117047) (lf 140203907735783) (lf 126454441230366)) (node (lf 123708011454617) (lf 5436416071) (lf 70926621089857) (lf 109963377180726)) (node (lf 12684992677) (lf 22952001606) (lf 3326251) (lf 2064619)))) (node (node (node (lf 11074084997) (lf 62126769446959) (lf 6241755165) (lf 3227973)) (node (lf 810733704834072708) (lf 8254890043) (lf 15973802150) (lf 15771762704)) (node (lf 105014032031895) (lf 11806492703664705601568) (lf 1153054011597390000) (lf 15301640227)) (node (lf 125905424130181) (lf 6241755205) (lf 141303956250849) (lf 13423370312))) (node (node (lf 13355901063) (lf 132503030800529) (lf 69825498701855) (lf 3359063)) (node (lf 18790686728) (lf 106115557138605) (lf 7584129065) (lf 10201423896)) (node (lf 53330676293663) (lf 1630403) (lf 17249050813) (lf 100066832859176)) (node (lf 8486322024707295297670) (lf 16040845519) (lf 3457287) (lf 16913072200))) (node (node (lf 110511187370117) (lf 1499191) (lf 1144037465621381278) (lf 3178857)) (node (lf 7969822186296669536392) (lf 69823350956063) (lf 132507057823917) (lf 131951865233436)) (node (lf 106113677910169) (lf 6912811079) (lf 140754603065534) (lf 109963242962996)) (node (lf 1532077) (lf 123709085524113) (lf 3195173) (lf 139653278580836))) (node (node (lf 87420906365063) (lf 106115288719513) (lf 9445746397716005191840) (lf 3187075)) (node (lf 981886983818403986) (lf 105015911309471) (lf 140203907735727) (lf 136350046027806)) (node (lf 319523) (lf 119310502125705) (lf 141304359002361) (lf 12214689846)) (node (lf 15906218125) (lf 136903761928345) (lf 3424565) (lf 16913399920))))) (node (node (node (node (lf 1161947396767268868) (lf 91277957943850287122137102) (lf 1794139) (lf 3506487)) (node (lf 114909770817673) (lf 106115288703145) (lf 1876069) (lf 3441023)) (node (lf 10478164998020239958042) (lf 140200551833759) (lf 9372026984762365821102) (lf 12080021539)) (node (lf 1351717) (lf 972891882211803272) (lf 141304358969569) (lf 139650191573046))) (node (node (lf 13221798021) (lf 106114751783081) (lf 139103322218701) (lf 3162443)) (node (lf 100615582834823) (lf 104466222637210) (lf 8121016421) (lf 86871619387416)) (node (lf 8191210140627843072142) (lf 141300197744817) (lf 2039989) (lf 1335403)) (node (lf 30239321546759) (lf 15906480325) (lf 3162371) (lf 16107724912))) (node (node (lf 22541666230281) (lf 3691421747) (lf 8523603999) (lf 3539287)) (node (lf 101715631349911) (lf 139101174472861) (lf 8121098281) (lf 139648178307096)) (node (lf 53328528777233) (lf 6778626117) (lf 1153060608667254972) (lf 125355600674856)) (node (lf 97318121824421) (lf 62128917192781) (lf 3408153) (lf 15772418144))) (node (node (lf 110512261243017) (lf 1396149973036711974) (lf 70925010329633) (lf 3482023)) (node (lf 50029859676187) (lf 69823216672815) (lf 9298240007368015970476) (lf 92369580261406)) (node (lf 88521223381137) (lf 127007486189767) (lf 70927023808625) (lf 15772057652)) (node (lf 1053944579064430754) (lf 2785372) (lf 3309863) (lf 16913317990)))) (node (node (node (lf 1204359) (lf 12819226791) (lf 14967070875) (lf 3375425)) (node (lf 10134659219) (lf 106115288604825) (lf 15906676933) (lf 3309953)) (node (lf 8117414157133615890572) (lf 1581121) (lf 132507192107217) (lf 12885426211)) (node (lf 55528894341157) (lf 1925325) (lf 141304358772929) (lf 125357211287616))) (node (node (lf 2617368583) (lf 132504104607919) (lf 1135028616763637916) (lf 3342667)) (node (lf 819742003801809042) (lf 35738221977629) (lf 7584145481) (lf 100065759117336)) (node (lf 18144022470673) (lf 7121298999747529801888) (lf 2039929) (lf 16643981347)) (node (lf 100616656707719) (lf 5436465167) (lf 3326211) (lf 123158724870216))) (node (node (lf 110510650499207) (lf 3691405331) (lf 140202833862863) (lf 3211615)) (node (lf 88520954912905) (lf 1564735) (lf 909419) (lf 98966515908636)) (node (lf 53330676293657) (lf 125907840344261) (lf 70927023595583) (lf 131952670539816)) (node (lf 792726454291169416) (lf 123709085573321) (lf 3522841) (lf 139653010145376))) (node (node (lf 42333143965709) (lf 105015642742935) (lf 12987084341976450596896) (lf 3252619)) (node (lf 102815008792731) (lf 140200686117051) (lf 69826572574799) (lf 109961766567966)) (node (lf 123708011454621) (lf 1646665) (lf 70927023743041) (lf 139650057355316)) (node (lf 11879686309) (lf 22952001606) (lf 3244331) (lf 16643981419)))) (node (node (node (lf 873787397950718084) (lf 16040583343) (lf 6241869853) (lf 3522881)) (node (lf 86321931657349) (lf 9150418326558640242840) (lf 6912794663) (lf 105562780467216)) (node (lf 10551960982613844549646) (lf 70922862567457) (lf 1153054011731837104) (lf 13423108168)) (node (lf 125905692598437) (lf 1925339) (lf 141304224686305) (lf 136352327729216))) (node (node (lf 11208302727) (lf 132504104607917) (lf 6510338127) (lf 3473749)) (node (lf 1253401) (lf 106115557187741) (lf 6912811049) (lf 123155503644696)) (node (lf 35736342749209) (lf 9445602264933327044768) (lf 8523833435) (lf 17046683683)) (node (lf 127005875298439) (lf 16040730831) (lf 3514795) (lf 15772221512))) (node (node (lf 92918464454789) (lf 1387141674136125476) (lf 140202699514015) (lf 3490145)) (node (lf 6789122479188201341064) (lf 35738356211743) (lf 1958123) (lf 125354795368476)) (node (lf 106113677910173) (lf 1026932878448541828) (lf 14093884496544365527102) (lf 100067638165556)) (node (lf 10994736881380318609442) (lf 132505178579145) (lf 3522845) (lf 131956697071716))) (node (node (lf 1171471) (lf 101167352037526) (lf 141302345375905) (lf 3449251)) (node (lf 120409073901723) (lf 106115691307167) (lf 132507192058063) (lf 10604077086)) (node (lf 123708011454609) (lf 4899528713) (lf 70926620958785) (lf 123157516910646)) (node (lf 11611185293) (lf 136904298930377) (lf 3457327) (lf 17046683755)))) (node (node (node (lf 13221568645) (lf 62126769446957) (lf 12839366271999406604316) (lf 3260741)) (node (lf 87421443301523) (lf 4228341787) (lf 130857387475110) (lf 131951059927056)) (node (lf 122606218076311) (lf 96718788228421268288176160) (lf 1007667) (lf 15302156388)) (node (lf 6641602578041397330052) (lf 14027432133) (lf 141303956250817) (lf 15033983072))) (node (node (lf 13356032135) (lf 132504104607889) (lf 8523604059) (lf 3408215)) (node (lf 153933775577096) (lf 106115557138589) (lf 8121000009) (lf 15771828248)) (node (lf 18143888220177) (lf 1613893) (lf 16980484317) (lf 105564391079976)) (node (lf 1384489) (lf 8781650092566125265038) (lf 3326217) (lf 139651399532616))) (node (node (lf 110512261111941) (lf 1396149973036711974) (lf 1144036915530023070) (lf 3211625)) (node (lf 7969822190145161576584) (lf 34638576148511) (lf 139104396091597) (lf 136349911810076)) (node (lf 123705863954585) (lf 4899528711) (lf 140754602934462) (lf 123157382692916)) (node (lf 1925293) (lf 132505178546321) (lf 3227941) (lf 15435915366))) (node (node (lf 113810124972175) (lf 136902151184567) (lf 9445746397716005126304) (lf 3219847)) (node (lf 1286173) (lf 140200551866551) (lf 140203773452495) (lf 16912728094)) (node (lf 417827) (lf 972891882211819716) (lf 141304359002353) (lf 15772074038)) (node (lf 1433647) (lf 136354476007624) (lf 3506485) (lf 139654083887216))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xfb2403c35d07d9 0x1e02404c361086e 0x79a405c77b095a 0x5a406c2ef05f2) (w 0x94a407c05300ba 0x1a1431e4811848e 0x180e34286029027 0x91c05d82610b8a)) (q (w 0xb9c0d2825e902b 0x176c2f7819103ae 0x169c2d585a90b5a 0x204c2e241a5800e) (w 0x9822d6c3f10b57 0x1a1c30385530a3e 0x190432285b50b6e 0x205e12382608b6b))) (q (q (w 0xfc240cc6850d05 0x2076223881b8b6a 0x207e10782690379 0x20863cb82950e7d) (w 0x1da43b684d90ec1 0x209629588009047 0x164c3c648278a4e 0x16843cc48298b2a)) (q (w 0x1bfa414c8290f9a 0x20ae3e6879902ca 0x1cfa416c15f01bd 0x79a417c28b0512) (w 0x1eba176c2ed05ee 0x1eea17bc3fd07f6 0xbde17b87cb07f2 0x1b0c35a83f70d6d)))) (q (q (q (w 0x148c3b642f785ee 0x18f434286309063 0x1bf40b287969067 0x20cc1f648358f96) (w 0x18463408610906f 0x1e6241cc2931041 0x1e6a41dc5890afa 0x165641d88050b2a)) (q (w 0x208441c828f0ea1 0x5d40ae86f09043 0x20ee34286529073 0x20cc1f446838d06) (w 0x148241fc3ed107b 0x11ba334c5bb0cd2 0x19dc2fe48418aee 0x200c2c187968bfb))) (q (q (w 0x17e2421c5951002 0x211e12f88458c06 0xbd4424c4f50ab9 0x213618382749097) (w 0x1954427c6810c65 0x1cfc140877090a3 0x9f4147873c90a7 0x9ec358485390a6)) (q (w 0x214e42986af0d56 0x20ee235883b0c79 0x195a42ac1b10941 0x18442fd48578cb2) (w 0x1ac414886c28c23 0x18d2410c8210d56 0x4241f585d50cee 0x1756428846a87d7))))) (q (q (q (q (w 0x18d63c583f90f19 0x1f0242cc2d90aa5 0x17f412c485b894e 0x79a2fec3190c26) (w 0xa3c366485d8462 0xa3c373485f8da6 0x8ec19c48618dda 0x21961ed848290c7)) (q (w 0x20c2433c24704a9 0x13642a348318a4e 0x1d64147873a90d3 0x16dc33c482f905e) (w 0x18b22dbc6570a62 0x75c1c485f30ca2 0x14ac291876a8caf 0x136427e851690d7))) (q (q (w 0x75c2d885f490db 0x211e42388668beb 0x14c42fd86810ce5 0x91c423486f90ce) (w 0x21c60d78270908f 0xe7e1c1839f0709 0x17ea439c1ef03cd 0x1ea400b48758d02)) (q (w 0xa543c147a98e62 0x137c2a348778502 0x19642ff4879885a 0x21f612a887b8c72) (w 0x2144238487f87d2 0x1b0425c86b888e3 0x220e21c88409103 0x79a442c1ab04e1)))) (q (q (q (w 0x196431c488785fe 0x1d7c0ba87588c73 0x60c0c281d09113 0x184c33b86749117) (w 0x223642786728ceb 0x154a447c53107d2 0x136428b48918a6e 0x225611981d29127)) (q (w 0x120a2f9c5f303ad 0x114c24048978826 0x103423e489982be 0x226e0d981d2881b) (w 0x9da1d3c3a70a29 0xe941cc489d8362 0x120424183b90816 0x228611981d4913f))) (q (q (w 0x228e27082330a39 0x22962dd863d07e1 0x22a623788a78ca6 0x17ec13085b30c09) (w 0x145a455c867048e 0x5a456c1d503f2 0x22a2457c0a70142 0x8ec0e948b18872)) (q (w 0x5a416383389167 0x22de04b80e0916b 0x22be05088af101e 0x37c06d8093101d) (w 0x19dc320480f915e 0xc82457c6870c83 0x7e40ea48b985ba 0x18aa45dc4e703e6)))))) (q (q (q (q (q (w 0x10e41f648bd8cde 0x230629186c4917f 0x97a02bc05703a9 0xb240f348c3848e) (w 0x16c42d742bb8576 0x16c632c86448b5f 0xb6446146458c0e 0x231e20d83e6918b)) (q (w 0x11b2464c2eb0665 0xaa419a48cb90a2 0x94c308831c919b 0xed427183988c23) (w 0x233e19e851b0a2e 0x234628d81f30a29 0x98a469c51509d2 0x91c1f788d58c8a))) (q (q (w 0x173e2dc85ce91af 0xce419b82c305d9 0xf3423748d982ae 0x83c104833091b7) (w 0x237e31983e691bb 0x145c28d83a309d1 0x238e077812291c3 0x79a304c5b90c11)) (q (w 0x16e430048e5835a 0x17be2f781d68b73 0x18063a181b10ee9 0xe22473c12b0181) (w 0xad40f3462b8c56 0x19963338664856b 0x23a62be85850ff9 0x23a440285910ffd)))) (q (q (q (w 0x23a607884108b23 0x1a042e348eb88aa 0x18cc1f445fb8bf6 0x216628f88588c67) (w 0x171a476c51f0aa5 0x10641f248ef909e 0x16a42d3800691e3 0x16a617482648b4f)) (q (w 0x1494418818d0fb5 0x23d6179832e91e7 0x17e22d9c5b311bd 0x237e43383f31026) (w 0x20122f5c6670bd5 0xfb445f84310ac6 0x2ea47bc49906b2 0x23e631e85bb0b8a))) (q (q (w 0x9a43cc814f11ee 0xd6446f878504fe 0x2ec2d583f291ef 0x23ee1ac814f0b57) (w 0xfca47ec41b08d9 0x240612388ff91aa 0x167c481c4bd0ff9 0x1e6437f82f30666)) (q (w 0x2ec095814f0272 0x17142fc82590552 0x15722ddc63d0b76 0x16543cc890585ea) (w 0x16ec45f88fb100a 0x6c43a988f311ee 0x20c43ed89010f0a 0x12640d183590a4a))))) (q (q (q (q (w 0x16e412a45959182 0x230647780ba8b77 0x5fc12a48ef87ce 0x58419748f782f6) (w 0x184c33b85c891f7 0xd6445f45c98176 0x165629185948c27 0x174233bc3070ac5)) (q (w 0xc042b145d18cfa 0x1dc40d8873e9203 0x242626187da920f 0x148c29287bd0ea6) (w 0x18ce34086329217 0x22e2485c1b11215 0x54c35186ff0442 0x1b84407812b02ce))) (q (q (w 0x1a143078631118e 0x167c45f87990c7a 0x61425e87fd0b22 0x1f6c2b283fd050a) (w 0x14d429185250ea6 0x6c419e835907fa 0x16564858595050a 0x231a31ec2e91039)) (q (w 0x23fa238c41b08e2 0x91c342c3590346 0x148c2ca88310f0a 0x203e03380e08b2b) (w 0xfca40ec3fd052a 0x29442648b98c8a 0xad615e82b49217 0x1f32486c5231009)))) (q (q (q (w 0x1e12487c36b07ee 0x2446291883111ae 0x2442422c84504a5 0x156c21883590346) (w 0x9a42ae49118932 0x243a134c4991222 0x14d4291855b0772 0x126401f833d04d2)) (q (w 0x2012134c90d0b2a 0x9a42ca87cf0b26 0x17262e483228b27 0x164c2be85870f99) (w 0x9d2134c59504d2 0x145a2bec285014a 0x195a1d1c51b0746 0x2b2072c0e501ce))) (q (q (w 0xfa2073c00b0012 0x111c40145938686 0xfc441983e6921b 0xb043fa82b4921f) (w 0xadc16181e6856b 0x244e229855e9223 0x245601e803f04ed 0x11e248bc3bb0a0d)) (q (w 0xdc06f49198826 0x20ce41983f29237 0xcdc19c82f11221 0x79c48888c8923b) (w 0x232648e8237045e 0x247e21383d50905 0xccc19c823705d9 0x248e02e88b69243))))))) (q (q (q (q (q (q (w 0x1bfa492c51f0aad 0xcda493c805088e 0x8d417649298412 0x79a495c3330672) (w 0xce417582f1046e 0xd64250492d8666 0x9ca498c1a3125f 0x204c3384933836a)) (q (w 0x79a49bc3f1126b 0x3bc153493985d6 0x22be45783f09277 0x126a49ec2f504e5) (w 0x22341f3493f89d6 0x132c25a87b2911b 0x21ce10588729283 0x146a4a1c0390941))) (q (q (w 0x16bc003494587b6 0x42403680e4800f 0xcca036c12f020e 0x1f5a072c2a9059e) (w 0x9da097c4c70982 0x1f404445af836e 0x221e182888680fb 0x251e1a1883d07e1)) (q (w 0xc142ae821304e5 0x185e30c8616860b 0xc0c1388211024d 0x252644382748423) (w 0x1ff24a5c2f504e9 0xe12111c6a30446 0x3c057494d87b6 0xbb419b40af8166)))) (q (q (q (w 0xae40f340b382ca 0xd6449f494f858a 0x7640f082cc927f 0x176630c85d8859b) (w 0x25324a8c3f70a69 0x19d4190495386d2 0x22f430e49558a62 0x1ffa30ec34d0712)) (q (w 0x1ff245ec56b0aea 0x8dc19c49578aea 0xc042af42bd857a 0x159c402495983ce) (w 0x1ef41a187da92b7 0x142626b850892bb 0x14121b6c33d06d9 0xcf41b5450589ae))) (q (q (w 0xd5e19d835686d7 0x6e21aac33b06a9 0x6140de41b9830a 0x6ee0c281ba837b) (w 0x1392283c4d70a0d 0x135427344e589aa 0x13a626a84e889cf 0x6820cfc183033d)) (q (w 0x61440f41a18306 0x23ce29188f2903f 0x245a439c18310e5 0x16744a8491789ae) (w 0x6a60be81a892bf 0x1212279c4cf09e5 0x5ec0c8448589a2 0x226e02a889a8323))))) (q (q (q (q (w 0x227a456c2331159 0x77c467489f8676 0x22ee26a88ba919f 0x692495c1611255) (w 0x16f401941a582f6 0x16f62e0808c8067 0x75a046c5c30119 0x17c40eb45c18bda)) (q (w 0x81e2fb820683af 0xe222e1c6270711 0x18b41c445ed8c52 0xe2631783888be3) (w 0x1482242c65b0909 0x19b429045f78cd6 0x16f634085bc8a43 0xca2fbc6810bed))) (q (q (w 0x199c10340338cce 0x173632c85cc840f 0x175a046c6590119 0x19f42f145d78c32) (w 0x170633e85c08bc7 0x17722e1c67d0b85 0x19fc2f645dd8cfe 0x177e33785de8bdb)) (q (w 0x187a2f2c66f0bc9 0x19840eb46198cc2 0x187e328862283af 0x17c2311c6510c99) (w 0x18342f045f18ca2 0x174e30685d28bc3 0x16fa2f4c60d0bd1 0x1e9400b45bf8c1a)))) (q (q (q (w 0xcee19d80168c1b 0x5a19ec33d002d 0x1d0400b4395872a 0x18a63d080168c4f) (w 0x5a316c79d002d 0x1eac00b462f8f12 0x19463d680168c9b 0x5a32cc7a7002d)) (q (w 0x1e8c00b465b8ee6 0x199e35980168cc3 0x5a335c79f002d 0x541cc40178eb6) (w 0x19b63898398802b 0xe62006c00d0731 0x1ca433640118022 0x1836394860c8733))) (q (q (w 0x189a242c1810909 0x1c7c31446278e0a 0x18b638b862c8c53 0x1932317c7110c5d) (w 0x1ce4328464d8e6a 0x196639686588ca3 0x198232dc70d0cb5 0x1aa433346618e46)) (q (w 0x19ae38d866a8ccf 0x22c200bc709002d 0x14c4a9466d8ad2 0x19f615786e08cdf) (w 0x19fe26584c10f61 0x3400880150f51 0xd4c1c346818fe2 0x28419d46b387b6)))))) (q (q (q (q (q (w 0x2843d4433b814e 0xb5c1304713814e 0x1d0630482608e53 0x1d6e225844f0021) (w 0x682122c20b0489 0x6cc44d81d103de 0x14c433a831c8ee7 0x1e26157856b05ba)) (q (w 0x17c23cec4f50a2d 0x1ca23cfc4450882 0x1da43c087a1848e 0xcec19e83828f47) (w 0x1d823d2c0a1014e 0x1ffa3d3c7690972 0x1e023d5c7dd0972 0x1f723d6c7790972))) (q (q (w 0x1bba44dc7bf097e 0x1ec24a9c6f3097e 0x1dd24b0c4b9098a 0x20124b1c779097e) (w 0x12e43fe49658ad6 0x1f8a4b4c7db12cf 0x1d824b5c4a70972 0x1ef24b6c75d097e)) (q (w 0x21ca4b7c7db097e 0x74c0e8827305fe 0x211440b49718362 0x14c2422c2d7048e) (w 0x6c424e46758cea 0xcda4bac4f512e7 0x8d449c497785f2 0x24e619c8333045a)))) (q (q (q (w 0x8b44bcc2f1066d 0x79a4bdc939129e 0x2242116c235045a 0xf1c1c44235886a) (w 0x8b435043c78786 0x11b2448c7310fe2 0x105421a82350d06 0x10d61278260846b)) (q (w 0x1a0e26384bd0fb1 0x11b42d9c5b30ca9 0xba421e855488db 0x4400a862e92fb) (w 0x69c131462f801a 0x340088650834f 0x16404546518ff2 0x160c2af405980e2))) (q (q (w 0x13e027807c92ff 0xcd203ec41307cd 0xb8c2a9498185f6 0x260e167833485c7) (w 0x13e02c804f0f51 0x157a4c0c58d1301 0x13d42ad4985860e 0x262627a851a930f)) (q (w 0x1e143b885990f01 0x263627082ec9317 0x263e2bf85830f29 0x263c3cd85990ffd) (w 0x1e642c68804931f 0x1cca4c7c98f0ffa 0xf7c28c49918a56 0x265618386fe9327))))) (q (q (q (q (w 0x3400a80110c51 0x18be3c9862e8c53 0x156a4cbc5770f31 0xbec2af499989f6) (w 0xcd44c6851c9337 0x26760da849c931b 0x554027499f89f2 0x556443855e809f)) (q (w 0x195c16985390aa5 0x10b421286809343 0x206442c8260885b 0x20342af48598c06) (w 0x20342ae49a38b1a 0xcd24d2c58d046e 0x26324d3c23f02c2 0x166411f83df02c2))) (q (q (w 0x147c2758556931b 0xf441eb86809353 0x1fe400a86509357 0x8dc11781e68ca3) (w 0x135c2ad87f8845f 0x26be32a846a935b 0x1fb400a80110cb1 0x183c30182609363)) (q (w 0xe7c1ab83828c1f 0x216616c8858873f 0x128424d82130371 0xe1400f837e9367) (w 0x26de1ab837e936b 0x26e63cc85790ff9 0x13f44ddc3090ab9 0x24ce1818932937b)))) (q (q (q (w 0x9ca03fc07f0d01 0x19cc29849bf8356 0x9a424e49c1909e 0xdaa4e1c5490936) (w 0x271e01e89c58772 0x23f24e4c59f0a69 0xf3c24049cb8292 0x85404049cd88a2)) (q (w 0xe4422681230242 0x273e1dc836c842b 0x274602e809b01c1 0x25e24e9c43107d9) (w 0x24b415c894f045e 0x269627a89a493ab 0x147201bc0371285 0x16e412b494389b6))) (q (q (w 0x12e43a749d7830e 0x12640dd49d98e8e 0x15720ddc03f0426 0x213c46344998b06) (w 0x27562cc89d493b7 0x201a4eec41b121d 0x13b42aa49df9026 0x1d0c259874889db)) (q (w 0x169c30d834c93c3 0x13c429c86568b4f 0xfb42aa85530766 0x12721d9c8131032) (w 0x11ba2cac49b0b2a 0x14124f1c13d0876 0x8b446c4505877a 0x157a116c92b056e)))))))) (q (q (q (q (q (q (q (w 0x204c1f949e58b12 0x27a61ed851c93cf 0x25ea08ac1010229 0xf6c240417782ee) (w 0x102620483e692f7 0xfcc49ac9350a61 0x218e143886293d7 0x98429886030ce1)) (q (w 0x22da4f6c2470aee 0x53c05d48b780b6 0x10e42b889ca93df 0x27c643d82529397) (w 0x13f42b049f3918e 0x27de099846c93eb 0x126a4fcc2fb1225 0x27f627f89fb86ce))) (q (q (w 0x3ea4ffc935117d 0x127207dc16b02be 0x160c4cd4a01838e 0x280e11d88b49337) (w 0x281627d84570ac1 0x9824dac9b5136d 0x1d0432349b7859e 0xb5c09b88148e83)) (q (w 0x23e647c83f4940f 0x11fa504c2cf066d 0x5ac23e4a0b82de 0x149401b839e941b) (w 0x11f2507c00906d2 0x8f428d4a1182b2 0x14414781d29427 0x285e2888334942b)))) (q (q (q (w 0x17da4e9c9d308f9 0x103c2064a19848e 0x7341078336881b 0x19d633a83229437) (w 0x139a02ec05d0d65 0x114423d44e783fa 0x27c64f883e88d67 0x287612382d904c1)) (q (w 0x10e416c85710b69 0x28861e8851a943f 0x362511c57f1379 0xa0413b405380a6) (w 0xf6c1c34a258362 0x28a649a83ec944f 0x261a515c1b103a1 0x9f44ea4a2d8b16))) (q (q (w 0x28c60338386945f 0x28ce00f802501b9 0xdaa3c4c1310f11 0x28d6250849d0776) (w 0xfe451bc06701bd 0x266622789989473 0x15720fbc1f7033d 0x8cc2c58a3b910e)) (q (w 0x28fe1068506947b 0x74a42ec22710b9 0x27da0d6c1ad0456 0x13d425149f78836) (w 0xb8417386568947 0x236e2b688da9483 0x2602521c2830a69 0x16642a3498182ca))))) (q (q (q (q (w 0x543334a45858e 0x199e35f800d0022 0x291e1e783d50021 0x1f8e25984c50fc5) (w 0x26c63f6800d1361 0xfc2524c12d0175 0x125c4f54935926a 0x98c01883f29497)) (q (w 0x19ec33886091026 0x181c2d883f0949b 0x24d2528c817149f 0xbc44df4a53888e) (w 0x29561678954937f 0x752529c56b14a5 0x2440564a578082 0x5cc0444a59835e))) (q (q (w 0x11c0604a5b87c2 0x5fc0be826294bb 0x235646a83f082fb 0x14c252fc15d0665) (w 0x13d44704a618aee 0x13ec5104a638b1a 0x270e27a89c29443 0x1cda532c3fb0a69)) (q (w 0x15dc2b4870f1096 0x28f428d470f8aca 0x5e6392817909ea 0x5e439b854b07e1) (w 0x1cac387871907b6 0x129c25c87150e42 0x5fc3348813097e 0x180c0be870b0302)))) (q (q (q (w 0x21d433985310aca 0x5e64c8870711ee 0x5f639985290e39 0x5f40bc84c10e05) (w 0x5f61fc886482f3 0x6061d581fd09c9 0xffa0fec3f9101d 0x139606d80d700ce)) (q (w 0x9520bcc1790e5d 0x5ec0bf81790bf2 0x1ccc29189910e0e 0x5ee1478a5e82f3) (w 0x3620bfc4fd129d 0x14dc2fb40d980ce 0x1c1e43d83e68e07 0x1422385c3590705))) (q (q (w 0x1c3e28b851d076e 0x1c5626f83d90a39 0x21e238cc04111cd 0xeac273471d858e) (w 0x139e2bf88488757 0x19ba38ec5990e39 0xfe402e466f87f2 0x1c86004877280bb)) (q (w 0x5da392c2271435 0xe4422e41778b36 0x154390445b88b6 0x1c862b888b088bb) (w 0x1cae1c18025073d 0x1cbe25a84c10fa1 0x1cce3a880650d41 0x1cde20a84190711)))))) (q (q (q (q (q (w 0x43a3b9c94113c1 0x169a0c0c5470302 0x16042ad45a782f2 0x11fc1ed8404901f) (w 0x16b405d484b88fa 0x21964ad87fc8b5b 0x239e3e085690fb9 0xfca314c7d50c51)) (q (w 0x6bc0e848f786be 0x13043aa494180a2 0x3c004809c92b7 0x17b43278448801f) (w 0xd761ae83f28893 0x49c094815301f9 0x49e127826281fb 0x1c02094c28b09c9))) (q (q (w 0x1ee2327c43b0872 0x25864b087d7097e 0x1ff24c8c5010ac5 0x51c36449e18ae6) (w 0x4ec34846c98d26 0x11fa348c6c90266 0x24f2364c3d90852 0x28f613d8a1b8362)) (q (w 0xb64123860f0635 0x14dc21f85508c1f 0x1896312836494bf 0x5e421f84430cad) (w 0x926124825294cf 0x1b2534c5811309 0x5e4003406d82f2 0x17ce0bc85f2800f)))) (q (q (q (w 0x17ba2fac1790be9 0x5e42e045ef82f2 0x75e0bc81d68b83 0x195a4d0c1791341) (w 0x5e41d9465782f2 0x5e60bc8a408767 0x74a520c0930f51 0x194a535c051035e)) (q (w 0x25c3d449df93be 0x1c4c13b4a6d8126 0x9de0d88a2b00b6 0x10f4476813d0c21) (w 0x1e1221ec2dd0ae2 0x1a8a537c6c50502 0xc72538c7bd0796 0xb7421e868b0c2e))) (q (q (w 0x1f6a21ec13d0ae2 0x110c2aa468b8a4a 0x10cc20a846c94e7 0x34008866a94eb) (w 0x145253bc7c7002a 0xe2253cc4df07ae 0x136428e4a7b800e 0x1b0435b8a7d87b6)) (q (w 0x15942b385690d8a 0x2a060c6825494ff 0x7320bfc17f0931 0x2392541c1d3003a) (w 0x2a1624f88e5830a 0x2a1e0fd81f30669 0xfb24e8c28913a1 0x16b2544c44306b6))))) (q (q (q (q (w 0x7841654a8b826e 0x10cc31541e183b2 0xa0c13a42cb886e 0x18ae15782528867) (w 0x29ea546c5750f31 0x940704a8f8682 0x1fd2548c355003e 0x8ec3a64a938a46)) (q (w 0x1fc425c84c10fda 0x14a43fa4a959526 0x2a5454cc7d5152f 0xe601c836a952b) (w 0x280254dc4910fa9 0xfc24d4a0189ae 0x1fd254ec4d7093a 0x26435f4a9f8a56))) (q (q (w 0x37c04780e09543 0x284053860c811f 0x2a9654987f09547 0x1fd2553c135017d) (w 0x173c05e4aa98b32 0x2ab619f888e9557 0x126a557c4391149 0x126c3f04ab186b2)) (q (w 0x189600386249567 0x27aa1f7c35907dd 0x91c1314ab586b2 0x2ae62b187f8956f) (w 0xfba55dc09701ad 0x246a1f7c49b0862 0xf8428a491b8076 0x135c2ca87c70b3a)))) (q (q (q (w 0x165c3fa4abd89aa 0x135c1f08515157f 0x77c120824309aa 0x27fa560ca9503c6) (w 0x1f1c3fc83590aee 0x90c55e87f11582 0x2a543c981df0482 0xe4c1b549ff83c6)) (q (w 0x158c18386f8957b 0x2b0626b84310876 0xf7c28a857f0fe9 0x135c54e89ff157a) (w 0x77c120824309aa 0x126a120ca9503c6 0x906120824389ae 0xc2e18584530f8d))) (q (q (w 0x158a4ffc4390ff1 0x86421c87f914aa 0x135c2ca87f10aee 0x99252aca950f26) (w 0x1dfc298867b0c12 0x127416783070346 0x27fc55ec4d70ac6 0x15dc52a813d0df2)) (q (w 0x1e4c26b85950fe2 0x25ca4ffc7c7152a 0xd645144a5589ae 0x1fc42bb89ff093e) (w 0x1e4c3e384d70b2a 0x23b412f4ac3952a 0x19ec33886091032 0x68c562c53104bf))))))) (q (q (q (q (q (q (w 0x27fc3fc82d91586 0x90452a877f0aee 0x1f1c26b85950fe2 0x1b6a4ffca950f26) (w 0x53c3b3825b1542 0xc8446182a90292 0x19ec30b86090636 0xb3c0d181c90a62)) (q (w 0x27fc2b18a01093a 0x1fc42bb8a550efe 0x86426b87c70b2a 0x7261208a950f26) (w 0x72426b880f0fe9 0x1fe416c82648393 0x2a543c981a30392 0x135c24e867b0c12))) (q (q (w 0xb3c16c8ab88393 0x724298425b89ae 0x15942b589ac8393 0x2a9454a87930392) (w 0x72452a877e8393 0x15ac56241c98482 0x1dfc2188aa505b2 0x10c4514431b94aa)) (q (w 0xc6c13487f106b2 0x90412181c90346 0x1572190ca950f26 0xc842b285770616) (w 0xc6c3fc82690fe2 0x7940f184d70346 0x29540e48a950f26 0x135c24e82410486)))) (q (q (q (w 0xfe4052882c8393 0x12b43f6424180ce 0xa0405282708487 0xc2e25687e084d3) (w 0x1f540e484a70fc1 0x14b43ea41c9952e 0xc8603387b68637 0x14520e4c1c91549)) (q (w 0x24c30645638b16 0x19ec2e780ba905b 0x17be2ef85ee9187 0xfc2183c3071225) (w 0x129c54c49ad8862 0x129c3ea49ff8fc2 0x279c2fc88109403 0x10e450f83f093cf))) (q (q (w 0x28a60c381cc943f 0x2a561e4843908d1 0x2fa550c4d71209 0x2a9602380bf829a) (w 0x72426a84d70a2d 0x1fb43c98aa90fda 0x19e442b88829573 0x135c28c83c10a62)) (q (w 0x1fe42b281c909aa 0x1f1c55c814f0afe 0x1fc43f687f50b2e 0x135c28b86bf1526) (w 0x1afe3f681c909aa 0x220e33d85cf13dd 0x19c23eac5290fa9 0x12e43ea4aaf955e))))) (q (q (q (q (w 0x2ae601e836a8fab 0x1fe2561c27b066d 0xfca560c4391582 0x1f543fa4ac5805a) (w 0x1afc3eaca930fe2 0x11f41ee84048d7f 0xa7c07447f588fe 0xb6c16985f2853f)) (q (w 0xb6e1798ac285a7 0x2a4c3f884bf0635 0x1fb455f85169587 0x72426a84d70faa) (w 0x54434e47c78f8e 0x1fc41e083df1082 0x14643eac7c71526 0x2afe04c81289083))) (q (q (w 0x72426a84d71081 0x1fc42b488589083 0x21663e384391526 0x2aea563caa90fd9) (w 0x135c4c94abb80b6 0xfc24c9c1c909aa 0x10ec4524ac98876 0x15a455087f89597)) (q (w 0x1f1c54987f10aca 0x5a447e86da9543 0x2b363e386bf0256 0x20b635f80971059) (w 0x10c4560825b0efd 0x255433c88570faa 0x1a740a8822114c2 0x1fb43db85191326)))) (q (q (q (w 0x135c3a684c70996 0x1fc42bb81c909aa 0x11ba12dc7c71526 0x1a7442b81511582) (w 0x14c41e083df0cf2 0x12cc3f687b70a32 0x135c52a87e1095a 0x1fc42bb81c909aa)) (q (w 0x1a7612d87c71526 0x1d9c437848d1531 0x213c35f809907d2 0x1f1c2bb85310ce6) (w 0xc2a3eaca930fe2 0x21041ac87ed0936 0x2a4c3f884d707da 0x73c54b81a08617))) (q (q (w 0x3b40918abd103e 0x1fe40e481df0c1a 0x54c06b825b10b2 0x19c44098ac90df2) (w 0x2a4c3f885770a62 0x1a743bf87d50f8e 0x90c3f040ed8d7e 0x72402c8abd07be)) (q (w 0x1f1c54987f10aee 0x27b20efc6bf02a6 0x77c04080fd059e 0x7940f180ed0016) (w 0x2b2437c83970726 0x1d9c42c87f91026 0x1f1c2bb85310ce2 0x2a4c3f8869d0efe)))))) (q (q (q (q (q (w 0x10c412d86bf00ce 0x19e442b88130616 0x1f1c2bb85310ce2 0x2aca076ca930fe2) (w 0x3b43db836b0966 0x1f54094839309ae 0x204c56486f902a6 0x14c433884610d7e)) (q (w 0x1a743bf87c70aee 0x3b612d8a930fe2 0x1fc40768a9d13fd 0x231c3e340ed9526) (w 0x3f407686da81fb 0x15dc2988673109e 0x3b63e38a930fe2 0x3f63f68aa90a2d))) (q (q (w 0x72426a84d7098e 0x2afa094ca930fe2 0x1f1c23086bf1526 0x211c2b28a0883bf) (w 0x1dfc0d1818710de 0x1445358a1503aa 0x2a4c3f881c9105a 0x139435f8169051e)) (q (w 0x11840b481df0ece 0x1d3414787c71526 0x3b43c986bf0252 0xc6c25c80fc83bf) (w 0x1fc40e484d509ae 0x3f607687931526 0x12b437c8ac705b5 0x2b043f089f7159a)))) (q (q (q (w 0x219c3bf8aa114aa 0x4a43a681c9030e 0x213c32a863b0b72 0x2a4c3f88767118e) (w 0x2a6a0f2c7c70db6 0x19c3db8a91097e 0x7940ea80cf01a6 0x1fc40e484d5071e)) (q (w 0x4a43a6828f1526 0x2a8447e40cf8d7e 0x219c37c877f0876 0x35c0c3812b02ba) (w 0x1d3414781c903aa 0x18ec2dc86bf0252 0x1d9c463884f0caa 0x3f406787c70db6))) (q (q (w 0x33e076879303be 0xf8c26285190fd9 0x34e03080670f6e 0x135c094874d019e) (w 0x72426a8393071e 0x118435f8a930fe2 0x33e07687930f8e 0x1d3412d81290f25)) (q (w 0x1be42db89e281db 0x183428c809f0782 0x12e401d81990fda 0xa2c18d81d303aa) (w 0x1afc0e484d509ae 0x1fc42bb80ed019e 0x1f8207ec7c71526 0x91c24d82631496))))) (q (q (q (q (w 0x204c1f88ac10efe 0x19ec33883590c12 0x15dc26b853113d6 0x4a63e38a930fe2) (w 0x1d9c561832101f9 0x3f607686bf0252 0x2a8c3f0819d1401 0x1afc54987f114aa)) (q (w 0x91c55888fe8253 0x1d9c094877f037a 0x7540d1803b153e 0x7240f184d703a6) (w 0x3f43c9828f019e 0x3b406980ed0d7e 0x13541c9838f09ae 0x1afc54987f10392))) (q (q (w 0x107a067c7c708c2 0x29a2069c5c30c92 0xb4c53940ed88a6 0xe041ed840281fb) (w 0x10405e41298706 0x1e0418386fa8333 0x15942ba88bd0f92 0xd640cc81288393)) (q (w 0xd1c1f24129816e 0x4d414f808c8333 0x13421a824f027e 0xe242e985bf000e) (w 0xe741a1834b158a 0xfa405d80bd0812 0xfc41f983b107ce 0x77e2948778809b)))) (q (q (q (w 0x78e00c83730b4d 0xec400c83730c39 0x10240f2c3f3017a 0xf9c1f4839d07e2) (w 0x1e3c29487988487 0x75e0eb860a849f 0x96212dc5290ec1 0x1d1a0c7c2ad031e)) (q (w 0x165c0be429f8a52 0x3b4353430782be 0xf6c1bf430b8d5e 0xc8622586668637) (w 0xdce1a2835b14f5 0x19a21c7c27d1295 0x6dc250429d853a 0x134c2688668836f))) (q (q (w 0xe5e29486b88727 0xe22171c53905c5 0x14a43c744038a6e 0x13561fc831a8813) (w 0x1f5a26bc2f30665 0x33c3bc871f145e 0x91c0c481a48b6f 0x16fe29487c0834b)) (q (w 0x1e620d2c18d0349 0xa6c2a9460b8ad6 0x13d424d45398a72 0x1f7407686f28c1b) (w 0xd32333c7790f82 0x192c2e1861906b6 0xd6e1ce841f0c92 0x1c422e1c16b02f9))))))))) (q (q (q (q (q (q (q (q (w 0x33c2ae8a3b05ea 0x1f0421586d68c33 0xfa41ce85a68c93 0x14a43ee45a787ce) (w 0x1e3c2db86b88c97 0x96e295825a8b6f 0xdca34ec52b0edd 0x25ea1afc34106be)) (q (w 0x10ac2e1437387f2 0x1afe29487b08b87 0x212a36dc5290fa5 0x14a43eb46f982b2) (w 0x165c2cc878c8e9b 0x261421d86fe8ecf 0x7de01081f68eff 0x9ca3c9c2f512fd))) (q (q (w 0xac412c47b7830a 0x63443341898312 0x1f5627a849c8f8f 0x1b023f0c2f50abd) (w 0x19323f6c6b71096 0x13fc4d847f1814e 0x20b6167855e8ff3 0x1fe640784f50ff1)) (q (w 0x79a406c0cf1019 0x33c44f41e7819e 0xbb606782ec901f 0x2382420c0cf11b1) (w 0x33c15d4857819e 0x216606789108577 0x247244fc0cf11a5 0x33c49048d3819e)))) (q (q (q (w 0x21ce067887291b3 0x24b2443c0cf110d 0x33c49548e1819e 0x2ce06780b291fb) (w 0x256247fc0cf129d 0x33c4a44911819e 0x24860678970923b 0x24e2006c0cf0019)) (q (w 0x33c008492b819e 0x5606780148023 0x26323adc0cf0eb5 0x33c4d1492d819e) (w 0x8be067822e9273 0x27524a4c0cf1349 0x33c464494b819e 0x55606781549193))) (q (q (w 0x5da116c0cf0459 0x33c51d4177819e 0x2176067885c929f 0x298a4acc0cf148d) (w 0x33c5424971819e 0x239606788e492ff 0xa72067c0cf02fd 0x1f54391417f849a)) (q (w 0x9360c287390e5a 0x1db214ec09f0c99 0x594353498d8a5a 0x5a41cc8390d6e) (w 0xb542f94993801a 0x195c16f84489347 0xc2c36349a582f2 0x3400a865a8617))))) (q (q (q (q (w 0x26c600a864c8cb7 0xf541e78959001a 0x54008866092b3 0x109c3fc8661801a) (w 0x165c1b947f98842 0x1c043df87ff02be 0xad627e82b493ab 0x218a4f6c23b05b5)) (q (w 0x293215fc2bf02de 0xaf40594863848e 0xcc215ec5a30476 0x19c51342b5856a) (w 0x54008899293ff 0xce4118880c9327 0x1440de4a018666 0x13740ea81cd0f3a))) (q (q (w 0x1d84384880d032e 0xbd411d858d051e 0x13742484a0985f2 0x182440b4a27832e) (w 0xd5402d81d4945f 0xbb442e832e9477 0x292e15c885c948f 0x293600680150c4d)) (q (w 0x203452ac85d066d 0x280416282b914c7 0x29ce0ba8a698b06 0x217253dc5290e3d) (w 0x2a1619c833305d6 0xae447f885d12f1 0x26f44884979950a 0x26f618489f49223)))) (q (q (q (w 0x29624fac30903cd 0x79c15382730236 0x444d84a59923a 0xfe406c49b1801a) (w 0xaac15685f281b3 0xfe4033894c9523 0x27fe1fc89fe9527 0x334385c70b07e5)) (q (w 0xc261848990819b 0x151a4c8c88704e5 0x1341214a978576 0x440068626809b) (w 0x2a6611e81d28c4f 0x372048c0910215 0xfa206ec06707f2 0x13254dc0d3073a))) (q (q (w 0x18242e7884f1026 0x19ec33986710cf2 0xadc1618a62953b 0x21c215bc58f1402) (w 0x8cc0f340a7814e 0x50405d48718456 0xc2e18586c494c7 0x1baa54dc84f1535)) (q (w 0x1e4c39f4a9f82ca 0x79a550c7530e7a 0x2a12551c30305fa 0x2aa613d816f058e) (w 0x296216dca4b05b5 0xbd419882270462 0x15741de84589497 0x13f454b44598abe)))))) (q (q (q (q (q (w 0x7d42a3450f8a1e 0x15fc11984e103aa 0x115422b8a7694b3 0x1fc63f8878494ef) (w 0xcda54bc01b0b4d 0x163e2c782f50462 0x2ace27a82330a2d 0x1ef2526c0111499)) (q (w 0x2af605b8a6f1472 0x79a32dc0110cb5 0x8040d44abf85d6 0x2b0e09384351583) (w 0x291a562c1b104e5 0xcbc118810b01de 0x291e54f8776865f 0x2aa216dc2db1509))) (q (q (w 0x59416d4a9f8b36 0x168c15f42db8b36 0x2aa611882ec857f 0x2ca0bdc17b0672) (w 0x5ec16282b910ba 0xbc455f4ac78b36 0x14e1fc805285e3 0x6a2547c345151d)) (q (w 0x2ac33541a98bd2 0xd0c121466b8152 0x2a8c1344abf87d2 0x1c0e242870284d3) (w 0x2b3642a891712e5 0x2b3e2cb83d308fd 0x2b462d185970f31 0x43a569c39d01a5)))) (q (q (q (w 0x27fc3ca4ad58576 0x83453c4ad78f16 0x27b256cc2bb0e2a 0x1ff437f882b15a2) (w 0x6840e649ed88c2 0x16645014adb9506 0x1e2c3de87b90daa 0x29ac17e88728dab)) (q (w 0x642053c0a71282 0x1c3814a0383d6 0xd161a28343151e 0x1c0e3a7817d0e89) (w 0x234c547c22710b1 0x2b760b488d3950a 0x36e052815f01b5 0xa256fc64f0f9d))) (q (q (w 0x106c2d940298756 0x1bc1f543ab9396 0x25421f5c41d068e 0xe40e945b38b0e) (w 0x272e1fe8a368073 0x1ea2032c0651531 0x74a51bc09f0146 0x6fc10c82250e66)) (q (w 0x2b8627c849c844b 0xf4c571c4230d01 0x1b26240847d0d92 0x752460c8c107d1) (w 0x4f42364ae58456 0xad42b04ae78876 0x120a15ac58d0476 0x2ba62cb83e187c2))))) (q (q (q (q (w 0x2b3a069c34701a5 0x5044774acf88a2 0x1a02575c6c30dbe 0x6a439b4aed88aa) (w 0x13b427784f104ce 0x90a0d4c55511da 0x181c42785cd0b62 0xe3422f44ed8c0a)) (q (w 0xf6c23c83570772 0x13c62cb89ff1526 0x27fc278842706ad 0x23b61b4872a89e3) (w 0x1932577c59d0a69 0xe1a578c05b00a2 0xe7c1c583b506ae 0x2bce4288a9486af))) (q (q (w 0x98257ac1a303a1 0x2aac3234af78c0a 0x28d400481a09557 0x61c57a4af983de) (w 0x74457c81d295eb 0x28462158a1095f3 0x234a577c3fb15dd 0x8ec3fd48d382de)) (q (w 0x20ce41983e495f7 0x2a4c0ba83db101d 0x4ac4604afd93fe 0x2b8e2148ae295ff) (w 0x8ae27e822b1289 0x2c0626d834f0921 0x2bb2581c431130d 0xc04438445788ae)))) (q (q (q (w 0x2c1609f88ee95db 0x264a583c3fd0a69 0xd72584c421084e 0x29444e435d907a) (w 0xa76051829c9617 0xe0c1c383b506d9 0x2c3e275849e961b 0x28fe0e98367147d)) (q (w 0x1b12588c03d0c99 0xd4c2484b13852a 0xd4c0148b15833a 0x18e41214029833a) (w 0x17e42ff88130b9a 0x28d258cc811162f 0x2a8c2194a358362 0x2c6e45b864c8867))) (q (q (w 0x18aa58ec5fb0175 0x21ee12388c710f6 0x20f61a1883d100d 0x53c58fc4390b59) (w 0x2c8e0a98aba9643 0x7540e882090379 0x2c9e21d8a8a964b 0x10ec594c2d714a1)) (q (w 0xcbc08e810a9657 0x98c57a8866823b 0xcbe12384ed162e 0x232a28cc2330a31) (w 0x232e463841b0286 0x27fa193c32704e5 0x203e1ed8a93101e 0x1752471c30111c5))))))) (q (q (q (q (q (q (w 0x1b7c35088c70796 0xf2e095816902e2 0x1b0c3e582f715f9 0xf6424145d58f76) (w 0x1134228868115c6 0x4d435046c98d92 0x10c43f0878295c7 0x234e13d88d295eb)) (q (w 0x23bc31d8113145d 0x2bba57ec3e7121e 0xfdc4bd4aef852a 0x2cb609b80ba92f7) (w 0x2cbe02083590701 0x6c451a803715f1 0x24c41f940378506 0xda498c81304c6))) (q (q (w 0xc4451740378a4a 0xbfe17f8872945f 0x1e12439c295160d 0x2a3c4204af9943e) (w 0xade0b782b69083 0xce2500c8591401 0x2802547c16910b2 0x17941654a0182d2)) (q (w 0xbe411383368bcb 0x6ac28242279402 0x141649e87e1120a 0x1f860c181850399) (w 0x6c442a837d03a5 0xa4451e850486fb 0x24164ee86e08a0b 0x89a500c8a711b5)))) (q (q (q (w 0xbec37f422782d2 0x28f6218843b13ca 0x2cc60ac845312f5 0x2c3a512c0a51449) (w 0x28444e4b0f86b2 0x2c2e58587e49667 0x22dc31f89db0dbd 0x1f624edca3707e2)) (q (w 0x29c3d44b358a52 0x54c2728abb0126 0x8144d040a7814a 0x1a2408b8555075e) (w 0xe6c32385b10bb2 0x10e43908ae707e2 0xab416e813d046a 0xe6e37e8205887a))) (q (q (w 0x13a1d7ca1f0f05 0xf041e686a10472 0x25c08e841308d2 0x5a43988a37013e) (w 0xd6419f883e809f 0x169c00d83e8823b 0x268643a884f04aa 0x5a42728abb1481)) (q (w 0x8a40388ad49577 0xf34350816700b2 0x204c32989e30782 0x1cc457383f10826) (w 0x27dc36f80970876 0x29438986fd0876 0x10ec527872880b3 0x8a6426880280e3))))) (q (q (q (q (w 0x105407485d10bb5 0x16f415682ab0322 0x94c12a83e70006 0x91c43a884f1342) (w 0xab40c840e990f6 0xf9a2dec25304aa 0x213c31583e901a6 0xb641238af710ea)) (q (w 0xd6a069c43f0886 0xfa41f383f30036 0x213c2d8862b04aa 0x984302860710ea) (w 0x1d041f8435b848e 0x29d41e3846e8ba3 0xf1e15683110bea 0x210c2cd84390f95))) (q (q (w 0x2b4c1f347298f2e 0x188c07e474187d2 0x3f6569841f09de 0x1cca20fc14f0b59) (w 0x74a05fc041017e 0x8e447a4327864e 0x53409c86a10dfa 0xf0c30e46238256)) (q (w 0x2e423780190792 0x188e13d86228787 0x7ac15982e703ad 0x2c642da88670a72) (w 0xfa41e186230f06 0x16e442786530d12 0x18fc40985b10b9e 0xfc420c84150c8e)))) (q (q (q (w 0x1664163890f0ff6 0x1b7c20f87971086 0x9820ebc5651196 0xfa431d8609105a) (w 0x5ac23e82f70686 0x1bf2159c2470856 0x5d45638a69121a 0x1cc40df87971042)) (q (w 0x108434043c38d86 0xbdc48f847d139a 0xbdc48f45398f76 0x1b7a2dac7cb0f76) (w 0x113434042b38566 0x277436f4733939a 0x1bf409d88da91eb 0x8ec0bd86a10ff6))) (q (q (w 0x5a445a82c70472 0x213c32988c70dbe 0x200c1f8863f1026 0x29e422b48db8e62) (w 0x268a486c98709ea 0x14044dd491f85a2 0x261c43c84569347 0x20f44f887e50552)) (q (w 0x1174520483d8686 0x29524ddc4e51646 0x5ec16282b905da 0xb641ad49dd82ba) (w 0xb5c1ad49e3887e 0x57c29c435b8882 0x1cca29cc7cb0d86 0x1eec17b85390b6a)))))) (q (q (q (q (q (w 0x14e63e586c302be 0x10ac36f87070c55 0x40c08a45b58826 0x45621d890e8207) (w 0x11343408ad910f1 0x2b3c364884b080a 0x1b260ac842b0e62 0x2b4a399c4471515)) (q (w 0xc624f8c441088a 0x92416985f50436 0x173443a8615031e 0x2ec0a082af0b8e) (w 0xabc1f583890be2 0x63e21f84430282 0x58c3fa841315d5 0x2dc218818f0d42))) (q (q (w 0x86e2d6818f8dbe 0x1bf2169caa304f1 0x2a5c12c4319964e 0xfae43a884f0c66) (w 0x10c421c89851005 0x101c1d88ad29483 0x1a0446085ab11de 0x1a841ea83cf0296)) (q (w 0x28443fa847f080a 0x56407f80b70862 0x16e44084a118f96 0xfc42e883110c8e) (w 0x18aa52ac2470b5a 0x2a5e1238141163a 0x91c3e585b51421 0x1b7c52a8a070dfa)))) (q (q (q (w 0xab440845b5952e 0xb4416a88750bea 0x205447785c70e6e 0x27be0a789ef086e) (w 0x5e4158c2b11021 0xe741d888750892 0x16ac40a88ef0b8e 0x1b7c09f80bb1182)) (q (w 0xf3c340840711d2 0x11fc20286a107aa 0x10c405b847d0fea 0x5e63e581650222) (w 0x8e4224c2cf1199 0x16e435088171022 0x1b7c31d813f0c12 0x104c21588ef07ce))) (q (q (w 0x5e63e5816502f2 0x27c43fa8ae31181 0x1f2c05b80ff02de 0x17ca07fc4130862) (w 0xb7c17288750562 0x107440a85c70f3e 0x3fc36f812d1492 0x3fe0bc86fd15fa)) (q (w 0x5e621d8a410df9 0x8ec27082f10661 0x292c4bc42b184f6 0xac42a342df84f6) (w 0x243c50084130ff6 0x5b435082df1006 0x25e409580b7058e 0x23d40bc873104f6))))) (q (q (q (q (w 0x50c477416d82f2 0x266c40142e58836 0x10c421d84390dfa 0x23bc54d85c68be7) (w 0x34c4f148cd8176 0x278e141889c9337 0xbc2e980eb0231 0x99c0d48737000a)) (q (w 0x25f417482e309de 0xfec240402f882a 0x466003848481d7 0x25f20d4c9ef14a9) (w 0xcca133c439115e 0x85c47f42e385da 0xf0419c83370a36 0x11a623684690256))) (q (q (w 0x59419c8aa90665 0x6960c581a489df 0xd0e0c6834310fd 0x18c4304817f0349) (w 0x9540c581190c76 0x91c31d85b904a6 0x1274342849a8233 0x15b457983e682ff)) (q (w 0x15741de855e834b 0x1a1629587628ba7 0x69243ec87d118d 0x4e42d641a58836) (w 0x25f61768334915f 0x181427688750f8d 0x2aac1f847c7902e 0x27c6154825893df)))) (q (q (q (w 0x16b2500c44713dd 0x1742096c447025a 0x22ba508c44705d2 0x4ac2d648af8876) (w 0xb8e0b282e29483 0x2032524c4f7093d 0x24ec0f34a4b89c2 0x219c24683e89277)) (q (w 0x191c31f85b9109e 0xb140d04a9b87e2 0x68c19881cd1506 0x2aa62e888d5059e) (w 0x125c199812b0b55 0x205c13182a9059e 0x91c2768b1704a6 0x98c24b83f29557))) (q (q (w 0x91c50c86050c7e 0x2b3e27b851a958f 0x174452282cf142d 0x200c3408439084a) (w 0xb1c0bf84f509ee 0x13dc28a471d8e3a 0x14fc34089ab142f 0x5a438e4425884a)) (q (w 0x1dac123887d0dbe 0x14fe13e87830512 0xdcc34083b91365 0x5f421384210cde) (w 0x9f429f87cb02ea 0x1cac1b487a88e3b 0x34404b80d50126 0x356209890e81a3)))))))) (q (q (q (q (q (q (q (w 0x91c1f885bb0c8d 0x3542a345bb831a 0x10e437e82ed03e6 0xccc45a87311422) (w 0x1b7c16386c302d2 0x148c0c6824710fa 0x135e0ae84d681ab 0x104c42781990765)) (q (w 0x11bc2a386550ca6 0xf340f481f3046a 0xb3c178856d0276 0x24ac19987fb0d42) (w 0x1cc40b488b51296 0x23d426b86fd02f2 0xb1c47a419982f2 0x1b7a0ccc1790332))) (q (q (w 0x7a61e581690836 0x1bf20f9c2471421 0x5a40ae86df13ee 0xece4538a94846b) (w 0x14a43ec818d0e39 0x1b0c14787bb0fca 0x1a0a1e5c8210a46 0x1c763fd84d78a52)) (q (w 0xf2e29188210796 0xf2c395c5990e39 0x1d421e5c5231042 0x148c36180d511b6) (w 0x1e0a06ac4390a92 0x148c36180d50332 0x3562918b350796 0x11844dd88a7009d)))) (q (q (q (w 0x66621c890e809f 0x13c05a80930121 0x106c36f82c71576 0x8d423081990826) (w 0x12f43a8845d0872 0x1f9412884870f76 0x13c0d88326809f 0x1f9425e875100ce)) (q (w 0x16643fd85650f76 0x1b0c1e580d5166a 0x7cc3c1404f8a46 0x24206ac27d0123) (w 0x3540ba87311296 0x1f2c2cd85390dfa 0x135c3a840918d86 0x2d4294845c8333))) (q (q (w 0x19c51c8979011e 0x35404887fb0332 0x166c0ba85390dfa 0x1b0c02787cb05ee) (w 0x1eec12887e50e62 0x14fc3fd404f8a46 0x1b0c4108683031a 0x24629185290fb2)) (q (w 0x13d42738a4b0a2d 0xf344d740b59292 0x106c350843b109e 0x4ac0b886fd118e) (w 0x89c53489dd0dbe 0x1a0c3a886c30122 0x14a439880b50ff6 0x5d43e540918a46))))) (q (q (q (q (w 0x1d44048882114d2 0x14a405a87fb0d06 0x1b0c02788431006 0x13e29187e50e62) (w 0x2084048c4c31669 0xf2e048875081ab 0x135e2a4843911b6 0xfc439289d70c8d)) (q (w 0x8ec19c82a911fe 0x1e0c12383cb0786 0x5d406a87311296 0x2cd21e1c5230d86) (w 0xf0c3fd853f8976 0x1b0c06a84d70f96 0x14455d40d58a46 0x91c017405181be))) (q (q (w 0xbc3898782805f 0x16c430485d90d12 0x276c1f886fd0c8e 0x1b7c1d988b700a2) (w 0x13240d287511042 0x1fec3e583ff046a 0x15942cc859b0e52 0xdbc29186c301aa)) (q (w 0x1f6425d87fa805f 0x210c4018529016a 0x1f94398804f005e 0xe5a017c86b0a46) (w 0x145a027c6ab0982 0xbb42aa84e109d6 0xb1c0ab8335059e 0x213c40c88c70d4a)))) (q (q (q (w 0x15a429886730ce2 0xcd2028c6a90872 0x228c27c82ed11fe 0x1adc41c83db128a) (w 0x214c0f986a700a2 0x35611d81bf0d52 0xbb40d2c1f30d4d 0x252c19b82c50d5e)) (q (w 0x1a9a11ac6a90672 0x228a028c1f300a2 0x9cc178866d0782 0x1aa402886af0362) (w 0x14611d82350256 0x23fc15881f30d5d 0x20e44f4894509f2 0x35411a80510d6e))) (q (q (w 0xe5a028c6a90476 0x14406ac6c10972 0xbc35d86b5009e 0x1461788272809f) (w 0x13c36380b501a9 0x13e01786a90d76 0x35621c85691269 0x1304366842b0e89)) (q (w 0x13844f443b38c92 0x1bcc3e083c385da 0x21841e1874487ff 0xf0e19a83ff0982) (w 0x5f421389cd0c51 0x1bcc3e080f707f2 0x109c4e686268993 0x3d407b83f902fa)))))) (q (q (q (q (q (w 0x132426088610e8a 0xf0c192822f054e 0xe6207ac52903e6 0x5f42138421139a) (w 0x3d438d86e507f2 0x285a07ac1f31072 0x10843bc865b09b2 0x5d40be83db084e)) (q (w 0x3d442987770982 0x14a433f40f584fa 0x35407a43998e86 0x3d60178399009e) (w 0x23fc36b84f91125 0xb1c36686cb0982 0x15a44e088c68787 0x1d1426087c08993))) (q (q (w 0x145c1ed84d909af 0x15144f446278a36 0x13e447f871b02fa 0xca41e184c90c4e) (w 0xe6402780f50656 0x7cc37940f5805e 0x1f040ba82e30b6e 0x1b9c0f9873c8a8b)) (q (w 0x1d140ba82e31296 0x8dc29485450982 0x14a426b45458a16 0x29ea2dbc33902ea) (w 0x1a9e382866d8982 0x13c06a85450b6d 0x3d601786a701ea 0x13e41e184c90c4d)))) (q (q (q (w 0x3d415c88ff045e 0x3d601783990d4e 0x1dda097c12f13b1 0x4ba1e1c83903e6) (w 0xbc07a85458a52 0x1b444fb86ea81eb 0x74c062889c8b6f 0x3541e146d18362)) (q (w 0x8ec19c81750da2 0x13640d043c3851e 0x13e40e68a830a2e 0xb1415c88ff11ca) (w 0x94411d87e10786 0x14a43d643c3851e 0x218629486f28f53 0x222c4ee86fb0972))) (q (q (w 0x1ea2453c28f00ce 0x222c54288a703e6 0x1e92453c28f00ce 0x227451580c9033a) (w 0x7cc25c87770f82 0x229c0ba88390f92 0x32614780671116 0x1bbc54281f30ee9)) (q (w 0x1c5c3d789dd02ea 0xf0c14780d50192 0x326017804f01ea 0x20e6445885d03a5) (w 0x19c453c52912c1 0xb1415c88e51072 0x3d414783c30192 0x1cba064c04f005e))))) (q (q (q (q (w 0xf0e3a480f58a52 0x1b643e1856913ed 0x1dec4bc8add02ea 0x277437a844703e6) (w 0x32439183c3051e 0x1f72064c04f005e 0x14a405a88db92b6 0x1a9e2a286a71293)) (q (w 0x2aa224cc5010931 0x1e1c294843b048e 0x5d436887010f9e 0x1f8419c80b513ba) (w 0x256e14782510476 0x1bec08ac41b0229 0x27da4e0c6dd135f 0x1bcc36b89d78876))) (q (q (w 0x15ce4e084b90ae6 0x27063e484b90f81 0x89c53481750ae6 0x15ce14789dd0f56) (w 0xa3c3ff8a730f91 0x256c294857293b3 0x1c5c033888a8ae7 0x222e280849c8e2f)) (q (w 0x23940e980670f7e 0xb1415c88ff10ba 0x1a9c14787170ae6 0x1bd408a87c28ae7) (w 0x29a44ee86d902ea 0x3d43a4828f044e 0x3242b987e90e46 0x1cea027c02f009e)))) (q (q (q (w 0x14ac064c7610982 0x89e027802f0a52 0x15ce11784f90a2d 0x1b3c444856913ad) (w 0x277445a83390dd2 0x14ac11d86ad051e 0x2226113804f005e 0x256e354828f0fc1)) (q (w 0x2226113823b1112 0x14ac4edc5290f4d 0x1aa41478716942f 0xbc4448a16948b) (w 0x19c41c4889809e 0x2394356875d051e 0x222416282b90582 0x13c342804f044e))) (q (q (w 0x222635383c2844f 0x1a1450b80b50d39 0x13c1138889148a 0x16dc3e0404f805e) (w 0x1b4422381f311ce 0x22d419c895302ea 0x14a435c828f13ba 0x229c2a4823b12b6)) (q (w 0x14a444d422784b6 0x934453825b816a 0xedc1f14227844e 0x145c0ba81710742) (w 0x136443483390a3a 0x1aec3e8823b051e 0x12fc14f82270fc6 0x5c61b784cb098a))))))) (q (q (q (q (q (q (w 0xed435c8a1506d5 0x146c28b897f09b2 0x8ec4ad88ff09f2 0x89e15c82c511ca) (w 0xe8617880a104e9 0x91c0f9887d13b1 0x19640c383a10f02 0x2a0c0e686fb142a)) (q (w 0x1da414789dd10ba 0x89c360872d0dba 0xb1c15c82c511ca 0x9c43bd42278582) (w 0x20e419b81f3018a 0x13f410982170fd2 0x23fc26c86f50a2e 0x1d8c11d828f13ba))) (q (q (w 0x1f8c35d87230fa2 0x5c415c82c1044e 0x132c26284bf053e 0x13e017804f06de) (w 0x24d2062caaf0a61 0x5c63e484390aca 0x5c425c80c50f81 0x40404641718aca)) (q (w 0x91c1f389a104a6 0x14a40b8408d909e 0x1eaa080c59b0b32 0x166408081718a52) (w 0x239441c41018b06 0x13c080802e844f 0x13e26086da805f 0x1df43e2856904cd)))) (q (q (q (w 0xce40d887f702ea 0x133c11d88b3016a 0xa3c4ee86f700ce 0x12e436d41018e4e) (w 0x1d2c08082678fd6 0x1fbc3ef86bd009e 0x13e01787b50a46 0x1fbc027859904cd)) (q (w 0x89a027c02f0a46 0x15ca080c28f00ce 0x1f4c3f584d90b32 0x4043a584c1098e) (w 0x13c16282b911fe 0x1f7c35e87270f6a 0x13e291802f0fde 0x1fbc02784bf0db5))) (q (q (w 0x2cd2017c523005e 0x22d447a404f8956 0x1bf42ea823b0876 0x40639886c313ba) (w 0x89e3fd84a51669 0x13c3a888210202 0x89a080c523005e 0xbc29181010b32)) (q (w 0x1f0447389f68203 0x218422385290dae 0x8ec45a833902ea 0x1d342a4828f13ba) (w 0x68c0c38846844f 0x28243bc883903aa 0x14ac17a82ef00ce 0xb3c29487dd0f62))))) (q (q (q (q (w 0x1d34147823b0662 0xe5c14f8a45044e 0x89c2cc874c844f 0x40425a84ad094e) (w 0x217c3524227805e 0x1ad453f86b884cf 0xa3c381874284e3 0xf9c298841304e2)) (q (w 0x17fc43a86390ce6 0x91c13384c904a6 0xaa4195832910a6 0x1adc1e0847084e3) (w 0x8d44f4851d0256 0x1a9442e84d914fe 0x1ad435586c10d72 0x84c28b42358d52))) (q (q (w 0x23fc26c82ef9072 0x1b5436b885d00ce 0xae436686dd0d96 0x21442344397858e) (w 0x15a421c841b118e 0x1d1c53e8744876b 0x13643e043e38e86 0x20e410989450a2e)) (q (w 0x25e43ba446980ce 0x1ebc377817503e6 0xed41f189dd08d2 0x7cc40543b5845e) (w 0x277441c86fb0356 0xed43dc874f00ce 0x1c121dac2b911fe 0xe5c1da84cf8e2e)))) (q (q (q (w 0xae42498271046a 0x12b425a8227058e 0x8d60178101094e 0x1fb414783e30e9d) (w 0x17b41b083ed0862 0x107420b857b0d1a 0x19cc1f385310826 0x21d440983930c72)) (q (w 0x27cc12985f90bfe 0xca44298267048e 0xb1c15485230656 0x129c25684b5044e) (w 0x99e11a802f0202 0x1ae447f885d10d9 0x1aa435586c10d8e 0x21b43aa42718572))) (q (q (w 0x13643bc432b8e8e 0x6ac0c3851710ce 0xed641c81d50426 0x1bbc084806f00d9) (w 0x19c34886990f6a 0x204c40483b500c2 0x18ec31885b90bae 0x7fc253841b118e)) (q (w 0x1ebc53987be80db 0xcac4ee806d08d2 0x1b625384b5045e 0x1d3c4ee89af13b1) (w 0xae415488ff00da 0x133c25684b5058e 0x8d41338271072e 0x129c25684b5044e)))))) (q (q (q (q (q (w 0xbba036c02f0202 0x208c03388ff10ba 0x1c2439d882f0ed2 0xae4036875d0d5a) (w 0x12b425a82270582 0x1b60178101094e 0x263c36e84c90f91 0x12b403685990b36)) (q (w 0xbc11382c70202 0x1bf421d81e880db 0x4060ba815d0f96 0x208419c84af15f5) (w 0xbc08084b70ea2 0x42629186c300da 0x1f643fd82171125 0x217425484af066e))) (q (q (w 0x40425b87511042 0xbc08482b911fe 0x148c39886c300da 0x42625787fa8203) (w 0xbc29181010b32 0xbc03684b300da 0x27a445787ca805f 0xbc417984e10dfa)) (q (w 0x22bc37e406d8e62 0x4060b781570f96 0xb4a0abc20d1339 0x1f2c0d1847f023e) (w 0xf9c46381c50826 0x171c2e5884f0bd6 0x1b7c4d5813f0182 0x280437e80ef01ee)))) (q (q (q (w 0x8fc35082a7008e 0xc941968237045e 0x6fc12882970432 0x14a43ec818d016e) (w 0x173c55240ef8e62 0x58446386a10c76 0x1b7c09686fd106a 0x1b419a41018202)) (q (w 0x6fc128829701de 0x1eec080871d016e 0x1fea036c523005e 0xbd427380ef8d06) (w 0xa5c03688030a52 0x148c12881bf0fca 0x2802036c02f016e 0xbcc35086fd008e))) (q (q (w 0xb3c3e387831256 0x1cc43f781010666 0x14a405a80ee823f 0xbc036811f1006) (w 0x1b629187e50e62 0x3be3f7843901fd 0x3bc08fca9b1669 0xcba0e2c27b0f06)) (q (w 0x3bc54d89ef0082 0xbac41c41e98fde 0x173c05c804104e6 0x20d422383f10c8e) (w 0x5b44bc81b10256 0x1cc40e281e90f06 0x3fa0b6c02f0a46 0x1e0c54d80ff8be6))))) (q (q (q (q (w 0x200c29482df0fb2 0x2dc036875102da 0x1f9439887ef005e 0x111c41a406d8a46) (w 0x5b609585ad0872 0x1084213807f0111 0x11c35087f507ba 0x21aa03fc0b70082)) (q (w 0x10c403f406d80da 0xb941f880bd0f96 0x17e42ff88130b9a 0x14a43ec818d04b2) (w 0x1dac15487bb0652 0xb1c36f812d0dfa 0x24cc3c1407f8582 0x3042e388751022))) (q (q (w 0xcdc4488047027e 0x4b437e82ed00fe 0xb1415487e50202 0x1b7c39888ff0572) (w 0x1b4160876b058e 0x126203fc02f0a46 0x22647f82c5101a 0x1e0c0778a9b1631)) (q (w 0x1e0a080c7ef04f6 0x239408081e900a2 0x224401807f0ea2 0xb1415c82c10ed6) (w 0x1cc4017806d0552 0x24ea028c5230fca 0x1caa036c279036a 0x75a03fc0510a46)))) (q (q (q (w 0x9ec3b587831536 0x1fbc2cd87cb050e 0x2a6c3118782836b 0x166c3e581d70b5a) (w 0x2fc19341c58fde 0x75c54d87830362 0x173c3f7859b0f96 0x1d440da83f10c8e)) (q (w 0x2fc412876a817f 0x1fc2918729005e 0x148c3dd87e500a2 0x13e291804e80a3) (w 0x1fe13d8a4112f1 0x2fe398811f0f06 0xb6a0dac02f0a46 0x1bf43c181e984f6))) (q (q (w 0x10e422380ef0f96 0x148c398802f036a 0x13c3a8886b01df 0x3fc08f41b58a46) (w 0x1e0c43580ff8fde 0x1d440da880305be 0x1cc401780b7009e 0x12c43fd404f8a46)) (q (w 0x148c028804f0b32 0x47c0e28750823f 0x13c394802f0ed6 0x13e295852300a2) (w 0x1fec3ec822f14f9 0x1f2c39884b10956 0xbc16386df05ca 0x1eec028804f0572)))))))))) (q (q (w 0x5b419b40518a46 0x4b408086fd05da 0x1b7c01782c50552 0x2174160876b058e) (w 0x40615c85230e62 0x200c05f80ff15e9 0xb043b5802f0202 0x13c02887510a46)) (w 0x518a46 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,224851335888900),(6,119860593524869),(7,98966516703367),(8,119860593524871),(10,119860593524883),(11,810728206269186100),(20,623994323798522638502382862469),(23,139101173448728),(25,15680047735518695325703),(27,9187518990184724463785),(28,62267059304100379047043238),(38,8702000573723570721616755046023193),(39,9334921799387262287936),(40,9445872482555940896832),(41,68009493665100585403318407),(43,6789194545579271790725),(44,2821381861122674891883483854048354253807558721),(46,8892362091551219982469),(50,8892235968219517862033),(54,4685707092484730117363032642527382),(56,436884901674237983),(62,2785501),(63,633901771793472790146952445977),(68,9408979015304142626978),(70,8702186255050308402453238331449350),(71,7969822190145161552008),(72,1139547053220241449),(83,5030592234460554087301751596327032),(87,100066162573463),(89,633893309312739995191319216287),(90,77380661434357071432130722),(98,70377267994721),(100,1026919682362253364),(102,103370574050975667736207496),(103,77078356138407532741238946),(104,5030609578919952253229668907524216),(105,314468810239381078182229106741),(106,8523817057),(108,68009493705636830541693076),(109,68010047175525681025196180),(110,68009493773195772754575508),(114,9445602261633180622909),(115,86871620378757),(116,69288037761431235726594631099306196998),(117,77380439947316950446899353),(118,1148557008301383839),(119,633901771793409716659606257717),(122,139103656943657),(125,8302016706409154158738),(126,34894779011850233023444365628635693675580976627740),(127,5192923331155228051443367419486233),(129,86441664509200697687007261),(132,1117024657037123657),(138,6509813789),(140,56660919448825822471165950429157801990),(142,13356277854),(147,170427993604115),(148,84633958043562626435833881),(150,69821068976153),(151,131956697530489),(170,9445881505702342918306),(171,127005875380399),(184,1144053409680179321),(187,76472859994754360032903313),(188,9445849959060246110303),(189,5192774760216294470220711923540121),(190,77380144799410671112683673),(191,130857386303538),(192,5192923328738667914020240177209492),(196,1387137825308483613),(199,23386791795979616288159721283862272389126897967129),(200,10773348923201055662084),(204,1139547056441852017),(207,810742502202318980),(208,1026919682631049348),(210,5829855744258258411544),(211,1396146124410396679),(212,3911146628528099205145),(214,8892371076208741654664),(219,127006882062471),(220,819750800968704134),(221,131404995559591),(222,1035927981531652230),(228,72540308981837103379169310),(235,349852315060547480115408151605770335985689),(239,139100435546166),(240,864795044384989340),(241,30225949715258441121996806),(242,6937277362911095094437766213705753),(243,102266259734690),(244,76472859994753809337565343),(249,69822679785503),(251,98967322140813),(254,68009493773195773224362132),(258,38690312178097746994438175),(259,128452426897000134244352014),(264,67102172214685994126139542),(266,557139212270719285252192338054),(269,23386791795979616288159721283862272372633418072089),(273,1135039057156775977),(274,5030535289218230437442800056803377),(276,74960190042172286997348472),(277,77380661380305077797249193),(278,77378373727300121617735825),(279,1085473625552068770),(288,68009493773203470409785497),(289,12619104324229381521433),(290,8855301951524280041616),(292,169328817692725),(294,89618654298214),(295,12885721152),(301,5192923329041009959319096093819001),(303,113945981437170503245029414),(308,55314702688530248192221337),(315,614088081740857431961468346488),(334,1134994527540666500),(335,139099496022056),(344,5192923329041231288720035847413922),(345,191585238111962933671202103209527211656729749497282584),(346,5172611203132615799008517957165218),(347,77077322904561673680732317),(349,1139514621251829917),(350,4888617845835191006764427119952031),(351,8892344059559182409885),(357,1783483733065326668),(358,1135011022027219100),(361,6752283041383941660822),(367,5192928284426542553085788671983768),(369,633893309312758013987875209375),(370,6509797401),(374,869299742987010207),(376,869299743725289634),(379,977347096280104984),(383,1148522920622301349),(386,1153061704688918703),(387,76473450434699699231645849),(388,1148544913472086175),(389,8301719449585515216920),(396,9150296695278269898777),(397,8892344072204908544196),(400,77077323039681759478480920),(413,7268841412844082880644),(414,896305396087570564),(417,454903698096013353),(418,69288585408782522452176451848590475270),(426,112163609419908),(427,8412688188944011034756),(429,262473515016193723862635421727),(430,6912811076),(431,3911115107729827995666),(437,113263121064070),(438,126457663250566),(441,77380144799411770624311449),(446,69823472874997517238272169),(452,1837526928123871308),(455,1148524020133732502),(457,27716837426),(458,986377388634980484),(460,1139520668162793544),(461,5030428809448340686458878169718837),(463,8412688185645274824836),(464,58337460022478283476246675),(465,1153054011731583152),(467,9445818464105330745541),(469,69825498456093),(471,9150404785519161253953),(473,76472970801310791602274332),(481,1139537160837210214),(483,3925105398290748809472283222101536839272144942),(485,1139547056441851977),(496,77380144799410672119316625),(501,126034206367931995449868294),(503,188032462151903),(511,2854839791214862011962053637053794012181037086),(513,15053115188926749458508),(516,139101106634816),(518,9445746396066468855963),(527,53332622712857),(530,42540427928838137595110652076425977976),(534,9335169515514481582200),(537,75262384554053699334561942),(538,170428463505427),(542,4685909879624235917343),(548,9445602257235134111805),(555,9408956492908697215096),(556,9445881506804203503774),(557,139653010940062),(558,69823878703367138647023751),(566,576514084926357536),(568,576514083986341917),(578,224307217989731),(593,1148550411634393254),(612,69827109330973),(618,8892344063958369992857),(619,1026943871618064480),(626,614085966120610051017088876692),(627,1148557009375518910),(628,1135037413527748780),(630,170981172477977),(631,633893309312758013987673882783),(632,345768926515665459991283141704777471303812),(633,13503521126143398363182),(642,77380661416342120616616105),(643,1144046262788145326),(644,1144045712428351662),(647,5192928284428313670220789434302621),(652,8892402629995650195625),(656,237502699683890),(668,633901773822506524921481986072),(671,1139547053220569161),(674,139104328417401),(689,9408924975959790854352),(702,1121500773102117017),(711,631417429234169238489878831264),(712,141303955308656),(713,22817841225),(714,136905171460193),(723,12544236369668858757124),(724,1396185707164516383),(725,4697882649),(726,6308495385),(727,1040432681274491015),(728,3514711),(729,1148554809278275768),(730,42540427928801562976818264737225023513),(732,3547445),(733,454915243102347305),(734,762659319474267695125717385220),(735,139103254118496),(736,1751958533056086060),(737,77380587593328782958895257),(740,4722659249833994616857),(742,3514649),(743,3547417),(744,51681207705650),(745,140754602811582),(747,3547421),(748,3547423),(750,3219749),(751,3252517),(752,3350821),(753,3186983),(754,1328620170700906572),(756,3350823),(758,1769972933713313868),(759,1319612968828518444),(760,1824016129241759820),(762,1842030525603495980),(763,229256362475570),(765,2531609),(766,19647332235247981995261984),(768,8523296573793340145704),(769,3383607),(772,3547447),(773,1135012667871715449),(774,140203907670214),(775,38690311993429820636045360),(776,38688024583653881635291168),(777,188029844054113),(779,3547457),(780,9445881514498435940416),(782,262473514794756239832910438404),(783,3318087),(786,30830486416546749686530052),(787,5192923329041268218230382208688224),(788,1026940575633997924),(789,1387144422915194909),(790,900800198816596040),(791,981897982156210240),(793,3416132),(794,8006751703237483102272),(796,3514709),(798,70377267453983),(800,3449175),(802,2810167),(804,9335079443514820132892),(805,139654956302436),(806,138548264091780),(807,139648580722783),(808,1144034165945630846),(811,32039854985043497118449708),(813,981897982156128310),(816,1035947774888738918),(818,3481969),(819,76472970373431441928667166),(820,227057339220018),(821,8264965591174996852832),(822,139099160649769),(823,8892371098750474723463),(826,4722911454162711871520),(827,1148548761762848927),(830,1134992872366907445),(831,125357748330537),(832,1117012568181407864),(837,16913473636),(851,77380587548275192284299385),(857,68010194893607205894095007),(863,139101643505736),(868,5192923331156999191097469991846008),(877,16979419236),(892,5192910949640395843681497596010648),(899,2531420),(901,1540349833306996872),(903,77380624486822979638263982),(905,9150409303414520447096),(906,9445872508951267483824),(907,828755251108716616),(908,153942433538073),(912,572010484359241760),(914,77378373727307269114462368),(916,9482766000939929952320),(919,126459139006505),(921,69823350693913),(923,1837526928593756238),(928,12544263404465594941468),(934,139104327958628),(941,1148541615004549255),(947,1157564208629153856),(953,126457260343417),(959,77380661429843023222284383),(964,4686017966014822866973),(969,1148557008100139191),(974,9445881516151260635312),(975,1824016129577287711),(976,1396151622304178207),(977,93700606277043237369159711),(978,534850852245957912112554639492),(979,1080989266975072308),(980,1139542659334873142),(981,1144046262049292409),(982,1080989267109290038),(987,104465954168995),(995,3910988997043448782873),(1002,140203907670182),(1008,101166882300067),(1009,131956831363145),(1016,9297848146915528572982),(1018,633900261816965561000775581841),(1020,631425892895669319290288210022),(1027,188023401332809),(1029,1080990366620917814),(1030,1148524020670759074),(1031,633898146196754203357199204505),(1032,169328817659957),(1033,3383639),(1034,279253417023766553),(1035,170428463505461),(1036,3383679),(1037,576530577600528439),(1038,9187383865151929393300),(1039,1035932930072174726),(1043,1482872),(1044,141303955062848),(1045,1134995623226376222),(1046,140754602934335),(1048,2039860),(1049,6174588996),(1051,22884892742),(1053,12654903335411828523040),(1054,23386869886714225626022987411846828186240245211186),(1055,6308806724),(1056,633883637758609121719283343517),(1057,141295700869184),(1058,292766964819337247),(1060,1153061708514517182),(1061,633900262407274883261901570200),(1062,1148519072331456662),(1063,3416405),(1065,833201119059836952),(1066,127006882062505),(1067,77380550699847784177467564),(1068,869298643609600157),(1069,1026943868463800416),(1070,869296994543542434),(1072,139098824933406),(1073,207261633257479),(1074,1144052859924390009),(1075,169328482099236),(1076,9445872508951536042172),(1077,16979525684),(1079,576527276448325668),(1080,1085469776657326242),(1081,1153058407294771353),(1082,3416373),(1083,833258850064728118),(1084,9445872508949925167261),(1085,436884901674262557),(1087,37386952523812),(1088,1080989265096024088),(1089,207264451928089),(1090,7010591510958125162646),(1091,1148522920622260386),(1092,77380587377124659730260070),(1093,140203236122790),(1094,3088476),(1095,8590925892),(1098,8892159400978538610824),(1099,9445746394416664543325),(1100,77380661308242536426627225),(1101,1144039663100477561),(1102,1040432681274646678),(1103,77380550699847784177729740),(1104,8892159400978538594440),(1105,9445872508950126370985),(1106,3383390),(1108,576514084926259232),(1109,34088551882788),(1110,77380144857937673180225672),(1112,576530577802002464),(1113,8892199939422498898056),(1115,65288783422205409042309253),(1116,2547782),(1117,76171182140342292813521032),(1118,1144046255405473857),(1119,188025011970118),(1120,4563664921),(1121,25300303897),(1122,11437553318590417379366),(1123,22817808413),(1124,633898145016018457555637633181),(1125,576514084925841433),(1126,32040076400016674928164889),(1127,77380144857956366622785709),(1128,1153054011731607725),(1129,77379554359464781218594973),(1130,51680737902630),(1131,423376851571220518),(1132,633898145016036472503902929055),(1133,1144039660952993913),(1134,9445602263833815408807),(1135,38486598393892),(1136,633898145016036472505312231584),(1137,77077212197062438848536726),(1138,1040433780048076967),(1140,999920078253449373),(1141,1148538865956675741),(1142,69823878770930476825772167),(1143,6174277657),(1144,186923486912580),(1145,16710443045),(1146,1116978477548707934),(1147,22951829511),(1148,51681744388121),(1149,58337681405931764137058449),(1150,77378373745326614956466321),(1151,1139516821281816738),(1152,1148548761762881695),(1153,138554572054569),(1154,138548934877278),(1155,8523260544995784310824),(1156,138553766518825),(1157,1148519072331456665),(1158,5192928284428571933651067399823480),(1159,770140),(1160,77380661380303426583543967),(1161,1153061707440439455),(1162,109413756493959),(1163,1144046262788087982),(1164,9445746397715736690781),(1165,7969822193993922060423),(1166,9408668240540165488790),(1167,14905446628856175190060),(1168,9408879910273145970824),(1169,65289410679057909577621637),(1170,14093884489946221756467),(1171,139654889455711),(1172,77378373754333815083688096),(1174,626470505075494616231021109393),(1175,15503507527),(1176,1860157085908918322),(1178,8590925918),(1179,3088478),(1180,9408924967160811716770),(1182,1148524020201087142),(1183,15503056967),(1184,6789226070776663449735),(1185,9445818459157528420528),(1186,9445818464106471563440),(1187,6778765385),(1188,5192923329041009927780154806878329),(1189,76473450290564718738555040),(1190,8892344072204908544136),(1191,9445881514498435940514),(1192,1153058408905646264),(1193,1026930676807442462),(1194,4722911454162846089248),(1195,1135039056150732865),(1196,1135030815786934473),(1198,138553767559237),(1199,1121528813467541688),(1200,131956697792633),(1201,1026930678418055222),(1202,1144052852475240513),(1203,138554572218469),(1204,138554573095033),(1205,131956831363173),(1206,1026930678283837492),(1207,138553767559289),(1208,631425591254550762235765325996),(1209,130857387352233),(1210,1148550411634270377),(1211,77380661164109754017374368),(1212,633901771793477301443631530144),(1213,77380440019376194692128928),(1214,633883637721679606424112726175),(1216,77077913344492169539747999),(1217,9445602263833278414911),(1218,1153061707239055519),(1219,1153061708514517214),(1220,9445881516150924902576),(1221,1157525167309062198),(1222,16913309748),(1223,141295700803648),(1224,9408668240540165521570),(1225,981897982156111924),(1226,1148556456263868446),(1227,1135012667871666273),(1228,1153061708514468047),(1229,38387305914905898114277429),(1231,132506654793903),(1232,126034206367928146957844486),(1233,1153061707842969759),(1234,17614218290707897049534107580780363820),(1235,77380144655278989489987729),(1236,14094388902450336088115),(1238,2801887),(1240,138553096519884),(1241,1040440377788924038),(1242,8412688189493968707782),(1243,170437120548914),(1244,1135039060378656865),(1245,185596734874207572886550653189670537126138028938674296),(1246,9445881516150320652447),(1247,869295895434617001),(1248,1080989269927862368),(1249,140204444623079),(1250,122608969900166),(1251,122608969900183),(1252,1121528812863496376),(1253,75263048690883548272599190),(1254,77379554463060768935116959),(1255,126458804101254),(1256,65289410719601851297374341),(1257,103372603323447410662047814),(1258,5152358504997671086913338638663710),(1259,70375253991453),(1261,1139542659200655412),(1263,194070715285577),(1264,1135039056150732897),(1265,1121523313090568342),(1266,1148554809076883646),(1267,38486933954613),(1268,9445818463006959935664),(1269,8590925894),(1270,623989788998452445540180819998),(1271,6308438024),(1272,169337474687012),(1274,9408699767386824523935),(1275,576514084925857821),(1276,1153061707440464031),(1277,130857387548873),(1278,140203236384969),(1279,8892344063958235553945),(1281,10773348932546904498180),(1282,9445881516149314142367),(1283,292764215905869849),(1285,77379554490089513994952861),(1286,77379554490089514531528857),(1287,1121523315305422983),(1288,69822679760927),(1289,9445818464105330450577),(1290,7121235938906178003079),(1292,1878068121399910453),(1293,9408879915221015519401),(1294,1396185707835744309),(1295,69825498456119),(1296,9445881516149314232496),(1297,1148557009375060127),(1298,1040432130579226777),(1299,1085493417432424617),(1300,828759099802173477),(1301,8523224525001905701000),(1302,1148550411634614494),(1303,15975173135347046850593),(1304,7969930299079092674713),(1305,7969880750134456926341),(1306,1040441477367668870),(1307,9150301217023463555192),(1308,68009493773195773224362134),(1309,505139989588261807758943486105),(1310,9408974521600119152735),(1311,42207857236281117026579572864329236616),(1313,1153058408301519017),(1315,7121262956101197283358),(1316,1085494517682454694),(1318,981897982156013608),(1319,2547806),(1320,51681207705653),(1321,69827109068831),(1322,423374102792151065),(1323,828759099802157065),(1324,631425893485956102106559881352),(1325,72846082459332233862955144),(1326,1261030437799796753),(1327,1720445434923434075),(1328,206716306989121),(1329,153935990202393),(1330,1153058408905506969),(1331,38387305910391852656607276),(1333,6789226074625289691271),(1334,9150292209824074612856),(1335,1135008822264774680),(1336,1135017066924613713),(1338,70375254482976),(1339,9408848406517640323168),(1340,9445872508952139899081),(1341,16979877988),(1342,77380587593330983593124016),(1344,1387164214124494889),(1345,828759099802173573),(1347,9445800424966601416864),(1348,188025011822665),(1349,51681408835609),(1350,1135012667871666289),(1351,633883637574105654933947916441),(1352,14905446628856040955950),(1353,8892344063958369771673),(1354,106390195064589518612693065),(1355,292764215905853465),(1356,8892159398779313856648),(1357,55531645886517),(1358,1697915337326264345),(1359,76472859994753809337565341),(1360,9408839369072419717160),(1361,860288145685758111),(1363,1261024939771830280),(1365,5192774759004490661258916744568857),(1366,13221494905),(1368,15973802055),(1369,77380661380311127124451497),(1370,13355712633),(1371,170427993727014),(1372,113263121064087),(1374,623989788112905138417150001206),(1375,12619104324229381300249),(1376,10847144917140509089798),(1377,93702598165046503502143494),(1378,1040435979876753577),(1379,549495785965150261),(1380,22952026143),(1381,27716755487),(1382,9372026980360896495785),(1383,9445818460257040064688),(1384,141303419248704),(1386,626464157218677832465591206028),(1387,557132262127893157295816245312),(1389,68915560930597689567289510),(1391,1144037461258649695),(1392,132506654728358),(1394,8892159402078050222216),(1396,76473450434699700238286993),(1398,77077913191360984840945823),(1399,1121528813467279513),(1400,1135000025098764425),(1404,1135007170179113025),(1406,414361405844873241),(1407,10805084185),(1408,1085493418036633764),(1409,1153061708514517087),(1410,50579481239569),(1411,1153058407294894233),(1412,9335065932723052249140),(1413,614073876825520416028166652006),(1414,8486475161939978813574),(1415,127004733988935),(1416,1135016517638963332),(1417,1135044007711547416),(1418,1062975419631083653),(1419,169881660850201),(1420,3911160136578202247193),(1421,5111702065834015653545581921583238),(1423,69825498185753),(1424,69825498456089),(1426,69520023849408354581545094),(1428,423374102792151071),(1429,436884901674262559),(1430,153935990218777),(1431,936859236565573641),(1432,633902378322679173284340424861),(1433,8523224525001905610899),(1434,139104864895076)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1652298,get4 s1652298 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1652298 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x166c39488cb0f95 0xb1c36f80510aca 0x13e0178523009e 0x213c12a824b0b4d) (w 0x11402181c30b72 0xfc44f786470c7e 0x6fc1cc40438982 0x6fc29480c8808b)) (q (w 0xeca021c0430a56 0x212c34d8413160a 0x14a44308165125a 0x16fc2238431016e) (w 0x11407a86a70872 0x13043368043037e 0x10e26384c10e9a 0x14611784f90c4d))) (q (q (w 0x13040df83c30e9a 0x354022866d098e 0xae447f8889096a 0x6fc25a866d0086) (w 0x11620782a68087 0xcd41b3822f149a 0x137c19f82f10702 0x151c42583e909c2)) (q (w 0x104c0958041109e 0x243c2d689ef0c7e 0x1d241ed80b707e2 0x1d1454d873d094e) (w 0x2fe0218743053e 0x1ddc12a89a91289 0xfa415882cf091a 0x213c3448547066a)))) (q (q (q (w 0x16c4209812b0b72 0x243c2d686470c7e 0x3d654d823b07e2 0xcd41ed88a305d9) (w 0x8ec52387770dd6 0x2a0c01a806a8203 0x9ec0bb889d03a6 0x1ecc30089630f5e)) (q (w 0x2dc2438a9b01ea 0x4ac19a40f58476 0x77c0f985ad07fe 0x8ec29489e90562) (w 0x3d435f811f8b7e 0x34008862c81eb 0x10841e9816d802a 0x1ec426c88690a3a))) (q (q (w 0x129c2df811f0e2a 0x10c05f823b01ea 0x1b7409686fa817f 0x1d3207aca9f03d2) (w 0x3d43c0811f9536 0x10c05f874f0f92 0xb3c49285d0817f 0x1a242d6812b066a)) (q (w 0x13ac3ab83f10b62 0x8ec4f489450562 0x1cec3ae87690ebe 0x14ac02180d5017e) (w 0x73c02089ee817f 0x614382872d0476 0x2fe02180bf0306 0x2fe05f85671269))))) (q (q (q (q (w 0xa7c4a484a70785 0x2d43b740f58e0a 0x2d43bd41778ec6 0x2a6c03f81b58f0e) (w 0x260a0e2c4a702ee 0x91c2d685d10256 0xb7c29481df0ec2 0x8ec05b81c50c96)) (q (w 0x2a6c38f41c58a56 0x9ec29487090e1a 0x8ec0e287e1050e 0x14ac3b440f581ea) (w 0x1ffc16f8781023e 0x2dc07a874f0e5a 0x219c501881081eb 0x18842f089db023f))) (q (q (w 0xfa400c839d069a 0x16e442789ef121e 0x142c1f886470c7e 0x1ea200cc0f50972) (w 0x142c444801900fe 0x29ec29580f5095a 0x10c05f80f50972 0x1b9c0b288d88033)) (q (w 0x17da05fc2970e8a 0x205c45586050912 0x3d6123854f0a96 0x716437848d111d) (w 0x13dc58440f581ea 0x1d7c0b289451096 0x3d43ae87630dd2 0x2dc12e80bf0476)))) (q (q (q (w 0x10c421c84470086 0x299a05fc4a70032 0x1bc2a7854d040e 0x68c03b810703da) (w 0xefc07181050a62 0xa9c2eb8673093e 0x18dc427836709ee 0x4fc52682990c76)) (q (w 0x108410c822f07ce 0xcd420984270766 0x24b4179847f0d2a 0x1cf437383db02ca) (w 0x1d2c3a187490e8a 0x1be21c84470862 0x1bc203bc1010ee9 0x151c28e82f308ea))) (q (q (w 0x9ec15888e10662 0x2fc037823b00ee 0x111c0218487094e 0x18a2037c0190872) (w 0xbb445183d30a52 0x59442583350842 0x16fc430823b0e2a 0x14ac0374077853e)) (q (w 0x10c402180b700ee 0x1be00c8439088e 0x223c1a485db023d 0xb842a789a50b82) (w 0x219c40b81eb05ce 0x3d458c8b1709da 0x13bc3c082870ed2 0x1d3c3e486fb03d2)))))) (q (q (q (q (q (w 0x111c021806f0fd6 0x6421f84430872 0x1de50c876480df 0x204c02684d309a2) (w 0x19e430485cf109e 0x14c433d86730ce2 0x1f040f486f2817f 0x406461853081c7)) (q (w 0x1ea413d89790256 0x142c02180bf053e 0x14ac03785670972 0x9ec17987b680df) (w 0x1b9407a81058e1a 0x41e3848a7b088e 0x10c03787050a56 0xa5c555406f8032))) (q (q (w 0x1cec5508793094e 0x2dc3a587551112 0x1bc00c84310086 0x47e291802f009e) (w 0x2fc232846711dd 0x594451897c827f 0x1efc3e7870107b6 0x260437a41e98476)) (q (w 0x8ec0f480b50f86 0x212c1a38afe816b 0x2dc3fb87cf0f3e 0x151c27089390862) (w 0x5dc05a8afd0826 0x1fd434f40b58862 0x20543fc812b026a 0x27e416784ff0df6)))) (q (q (q (w 0x25ac3d3855f0ab6 0x1a3c05a87ff0f92 0x2dc09f80bf0af6 0x1bc00c84310086) (w 0x121c08f8523005e 0x2d602784b9094e 0x8ec0da827b0661 0x1ffc16f87ac83d3)) (q (w 0x1efc4f48ade83db 0x7a416f82b105e6 0x2d40f6823b036a 0x2dc24384a70972) (w 0xbc027806f0032 0x4fa05ac11f0a46 0x13c29180190086 0x44c460413f805e))) (q (q (w 0x13b42f68817073a 0x1d84222844115fa 0x1a3429488610fa6 0x8ec2df857b1302) (w 0x47c037850b0c96 0x6409f80bf016a 0xbc02785230086 0x4fe41688168227)) (q (w 0x1b6c276817113b6 0x4fa0f4c02f0862 0x44c0f441ed89da 0xbc027806f0032) (w 0x192a089c0b50a46 0x2d408981df05be 0xbc027806f016e 0x1cb205ac11f0a46))))) (q (q (q (q (w 0x129c25c8723130e 0x1e4c38681ed0227 0x2d439387390e12 0x13c03780190862) (w 0x662958523005e 0x4bc3a484c900a1 0x129c24387430d9a 0x1be27c894480a3)) (q (w 0x2d63ae87630ebe 0x129c49a8a9b0ad2 0x1ddc037877a823f 0x6ac56d406f92c6) (w 0x354037412f84f6 0x121c09784a7023e 0x1da454d87ac823f 0x121c09784b9023e))) (q (q (w 0x1bc07a80b4823f 0x1be21c84a7090e 0x1bc3b480f50f59 0x14442e812f023e) (w 0x1d7a028c4870972 0x1d743b0806f94fa 0x15a432385b91022 0x1de205ac93507e2)) (q (w 0x29f43bb411f825e 0x14a408f41ed8eea 0x1d8205ac0b5040f 0x1eca106c7d31632) (w 0x2b1a113c7c314fa 0x1d7211acb1909a2 0x13e4113823500de 0x152c10684d90a2e)))) (q (q (q (w 0x1bc2037c439017e 0x21c0358a7d0cd6 0x22140e98a83006a 0x9ec17881ab1296) (w 0x47c26c81ed0a3a 0x2d4223843900de 0x1fac58c4035816e 0x1ae05f85670ed2)) (q (w 0x81a037c5fb04b1 0xa7c42e803500d6 0xb1415488ff00a2 0xd616082c70572) (w 0x1b9453d8a9b0209 0x1c243658107025a 0xb1c02180350e0a 0x5dc3d340358582))) (q (q (w 0x132028c4a7090e 0x204c1c985cd0c72 0x20442fc85ff0c06 0x6d43d6404d848e) (w 0x21740978051009a 0x14624384a71112 0x1d7c256822b0ed1 0x1b3c04482e50ec6)) (q (w 0x13439d875d0ede 0xaa416082c711fe 0x186427e874e80d7 0x1d54444873d095a) (w 0x29f417287ce810f 0x145c27e87bf0dc6 0x22440540b589b2 0x1fdc58b41058f0e))))))) (q (q (q (q (q (q (w 0x1fc218879304b2 0x41c182876e820f 0x9ec0d581cd030e 0x217408f80b5020a) (w 0x23fc028806b010e 0xae416282a90086 0x6401a82c1058e 0x146291802f009e)) (q (w 0x134386827b1279 0x61439c87050e12 0xaa4160803500a2 0xbc29180430032) (w 0x3143e44019809e 0x79201ac5650972 0x24d421c843f0f8a 0x213c40983e7073a))) (q (q (w 0x19ec33986710b9e 0xbc01a8531111e 0x166c2cc8565009e 0x12b43e840358032) (w 0x5c402740438fae 0xd400c85830b32 0xd629180910033 0x1dac01a80ef0ea1)) (q (w 0xddc41f40358a46 0x17da027c9ef06f6 0x205c30284ed09a2 0x2fc027854f0a96) (w 0x14625f84cb048e 0x77a035c52912d9 0x132c14f8a7b00fe 0x14a4071407f897e)))) (q (q (q (w 0x1fc223843903be 0xa7c035805114f6 0xbc01a84cb097e 0x27ba01ac01906de) (w 0x12ec0eb404b8096 0x1fec3e5804b0ea2 0x148c3f7876b0e52 0x166c2cc8019005e)) (q (w 0x140c01c404b806a 0x2b344b981b102ae 0x1d3c4c5885504f6 0x132c26287e3017e) (w 0xd42b285990096 0x152400c836f005e 0x3fc3c140358a56 0x33c08487e48073))) (q (q (w 0xe416f82f50112 0x2dc3b580910ea2 0x210c401852b0e62 0xd400c802f0a46) (w 0x13b409f87e88073 0x10c40f486db04b6 0x12cc035824d009e 0xe4262898f097e)) (q (w 0xbc00c836f006a 0x77c16f87e88097 0xb7c3ff404f84b6 0x2dc025804f0f52) (w 0xa7c259824d005e 0x132c01a898f097e 0xe400c836f098a 0x41c0d58a288097))))) (q (q (q (q (w 0x217402681df04f6 0x12c15482b911fe 0x12cc126802f00d6 0xd44c784bf053e) (w 0x641b784c50996 0x102200cc52b0072 0x57c407402f8982 0xd63c5878d0c6a)) (q (w 0x15a429481c50f1d 0x1ac4017873f006a 0x1e5c3ac81f30dda 0x102201cc0190a46) (w 0xe4025c7950972 0xe600c85230f2e 0x1b4c23684130219 0x1e342b489f70276))) (q (q (w 0x9cc56b8447054a 0x8401180270dda 0x21c434b81a104d2 0x28ac0e98a990466) (w 0x121c25387910362 0x1e543c580670e22 0x1dc4358873f0812 0x1e5c017803910a6)) (q (w 0x25ca027c0190a46 0x1e440d88855147e 0x214c027850b095a 0x1ac403380390ee2) (w 0x148c3cb802f0e7e 0xe600c878b0a92 0x2b2027c0f51535 0xa9c31780f901ee)))) (q (q (q (w 0x151c16784df04f2 0xf9c28f84130aae 0x16e4427868904aa 0x1234323863f0b62) (w 0xda40f3883f07da 0x2b8427584f706b2 0x2dc388849d0942 0x13c3b884a70f22)) (q (w 0x14629180190f2e 0x18ba035c3671491 0x18ba03fc421084e 0x212c26f811b0822) (w 0xb4c035807f0a8e 0x14421884470dda 0x3543c683db1146 0x1e440278771120e))) (q (q (w 0x1cfc3ac8711094e 0x1e2c2918797005e 0x102401c80b70032 0x148c3cb804b0032) (w 0x12fc20440398032 0x148c3cb8039009f 0x15a401a40398032 0x1d640f986ed038a)) (q (w 0x12e43ca802f0e7e 0x6435885230f2e 0x21c41508272806b 0x1dc4429890703a6) (w 0x1c443588067006a 0x1e2c01c802f0e7e 0x129c3c884b90f2a 0xd600c85230f2e)))))) (q (q (q (q (q (w 0x18cc028c48d04b1 0x1ae323863f0b72 0x1fe1f9835910a9 0xd4026877100d6) (w 0x1cfc3ac84a70f22 0xaa42918797005e 0x6420480190072 0xe62708ab2806b)) (q (w 0x10c454d87710c32 0x129c3c8898709ea 0x1e6c017873f0eb2 0x148c3cb804f006a) (w 0xbe00c824f0032 0xd60f388e51115 0x643cb802f0095 0xf44567402f8a46))) (q (q (w 0xbe295802e8097 0x1e544c780d50ecd 0xbc29187970972 0x6600c84090032) (w 0x253a017c05511d9 0x2a8c036404f89c2 0x10c437c818e80db 0x2c843e5812907da)) (q (w 0xcfc209890d1006 0x2cb41f483e70dfa 0x17fc40985cd0c72 0x1fbc05b82590bf2) (w 0x145a043c18d0032 0x1e0a044c4e103e2 0xb3c044894f14a2 0x261c27a84e70862)))) (q (q (q (w 0x18c52d40898e62 0x88402586a10106 0xb7409885fd0432 0x19bc37e86df03c2) (w 0xc3c3e585390b86 0x20e361876b0552 0x43c07880750d01 0x13c2a340758216)) (q (w 0x1a04107840b0372 0x126c53c849d06d2 0x13d4273808913fa 0x13e398857f130e) (w 0x27ea044c0f30821 0xbf422d409189ee 0x79c0798089054e 0x1094340854709c2))) (q (q (w 0x11841d586df10f2 0x148c40187310032 0x222056c99f0122 0x1ccc0f386fd089a) (w 0x1b0c2a3868109c2 0x642e1842b10f2 0xc6a05ac5230e62 0x111c19f83ed06b2)) (q (w 0x204c31c86fd07d2 0x17e42ff82f70a72 0x1b7c1578259010e 0x267c05687cb016a) (w 0x200c435818d0032 0x2b629187bb0122 0x1f1c37e8a1f0a71 0x2b43c182d903e6))))) (q (q (q (q (w 0x200c43580190fde 0x82428b40ad8a46 0x1b7c15d84f915c2 0x150404380830756) (w 0x1cc400c80ad0552 0x200c435818d0f76 0x16bc53640838a46 0x54c036807501a2)) (q (w 0x1fbc1cd8731014a 0x1b0c1d586df0122 0x159440187cb1642 0x14ec29e87cb075e) (w 0x13c40180830b2e 0x148c43587bb0fb2 0x13f44a7404f8032 0x2c22036c2bb0592))) (q (q (w 0x20e0af817d139a 0x21e2238a4f0b51 0x1f6402784ab0fc9 0x26b423c404f8a46) (w 0x2d620f8018815b 0x2c3a027c529009d 0x148c3a840cf8346 0xc044fa404f809e)) (q (w 0x13c29183ca81c7 0xa1405280de809f 0x3d6427874081df 0x3fe0c089a30575) (w 0x2a2a082c645100d 0x6643fd41078862 0x1e0a027c523009e 0x6429c80ed0b6a)))) (q (q (q (w 0x4263e585810fde 0x112c34083d5070d 0x42e2c0855f0ba6 0x2662086c2811281) (w 0xa04535410f8b02 0x47e2cb85c28237 0x902097c5770391 0xa544e541318502)) (q (w 0x55e2ce897a827f 0x163a0b8c56d1529 0x1674598417784f6 0xa602f802882fb) (w 0x203a0c0c5890a09 0x4c1d0419987f2 0x1b62bf806c8027 0xad20dac13d0e41))) (q (q (w 0xc3c4f641c9850e 0x77e14382bc83af 0x5ea0f0c57f0a1d 0xa0413b417b82ba) (w 0x160028ac283cb 0x332041c3f90105 0xfe427840cb8196 0x78e01681e2819b)) (q (w 0x77a009c27d0025 0xa3c0bd416582ca 0x20e2cb808282f7 0x2d20efc15f1399) (w 0x134429040b58872 0x205c4cd860909a6 0x287c16c824714aa 0x52c02480c083d3)))))))) (q (q (q (q (q (q (q (w 0x7b614a8a648093 0x1432103c4210ca1 0x118c3328657043a 0x2ec47785cb0832) (w 0x10c421b867709d6 0xab40a7857914ea 0x9242fa42098556 0x1cdc10f821d10ea)) (q (w 0x2ec47785c90b8e 0x8762bc814f086e 0x25d442a86131005 0x15fc0bc841e844f) (w 0x6a43c18b211006 0x5e629180190fde 0x213c104848b07d1 0x2ec2d685c7043a))) (q (q (w 0x5e43fd80b51006 0x1fbc0d48783029e 0x148c29487d90032 0x1b0c00c87cb0632) (w 0x1fbc10d40b58a46 0x1bf436486df0282 0x1b0c00c85970e66 0x2d459a85230ed6)) (q (w 0x1bf20bcc5230ed6 0x424443855f020e 0x1b7c0a085ac820f 0x200a0c7c6c9031e) (w 0x16d43c18179020e 0x1cc41ed85971146 0x11841b787ef0032 0x1dac361804f016a)))) (q (q (q (w 0x14dc07e41078a46 0x1a241f48553068e 0xc4431f85b1109e 0x15bc2d683f1121e) (w 0x3f41ce8a6681fb 0xab415583e707d2 0x18fc035884f055e 0xd6448b81ff07e6)) (q (w 0x1e0c0d88855093a 0x1f94084880303d2 0x1fec3f78019094a 0x1fc3c140fd8a46) (w 0x17142c088130b6a 0x1bf43998b2d1006 0x1f6425287e501fa 0x118408387fb0a52))) (q (q (w 0x13c3b5836f016a 0x148c3f786c30032 0x1fec2cb818e816b 0x1fbc36180190976) (w 0x3f629180ed1006 0x16d440185810f95 0x148c3f781e90352 0x3f43e541078032)) (q (w 0x204c59682270dfa 0x18c43f287fb0b9e 0x164c25484bb0c76 0x41c3c185290fb2) (w 0x6402780b50f76 0x2d6291876b0d86 0x29c36f83ab0451 0xa0429180190f96))))) (q (q (q (q (w 0x29e05a80a5009e 0x2cd414084a91615 0x2d405381310f76 0x2432053c523009e) (w 0x194c1e340fd8afe 0xb4416a881300d6 0x15e412385d107e2 0x1d44718034820f)) (q (w 0x3fc083853d0862 0x54c39889bb01a2 0x3f43fd8487016a 0x287c40189fd085a) (w 0x21ec36f87ef009e 0x6405387830f96 0x2b5203ac5230ed6 0x5fc04b80730a02))) (q (q (w 0x23ac3408075146e 0x287c40189fd085a 0x1b7c0a982470e62 0x29c3c187cb10f6) (w 0x2d4291876b0032 0x15fc581883c80e7 0x287c25d88030ff6 0x1b7c12380730f76)) (q (w 0x29c3c187cb10f6 0x1ce291876b0032 0x13ec5108aed0ac1 0x10b40f088a280eb) (w 0x115c03a89110ab6 0x15fc51182bb10f2 0x1fec3dd8a1f1006 0x1cc3f284a50952)))) (q (q (q (w 0x21ec36f804f0e62 0x6405387830f96 0x148c59a85230ed6 0x1fbc06985d080e7) (w 0x1dac123807308c2 0x29c3c1801905b2 0x261c3fd40a78a46 0x114c25484bb0fca)) (q (w 0x29c40181090b02 0x1cc23085230ed6 0x812039c523166a 0x1f2c40185710fde) (w 0x1cc37e80190ed6 0x4744ff40a78a46 0x40c36f40d19526 0x5ac30b85d9063e))) (q (q (w 0xfc40fe86470256 0x8943898023121e 0x1f940d8889d1456 0x3443fd84a50ade) (w 0x29c4a387bb00ce 0x13c05a878310ee 0x1bf440182dd088e 0x2cd400c852300e6)) (q (w 0x1cc37e880303e6 0x2ae2053c5230ed6 0x25cc42a889d0776 0x296427d842c81a7) (w 0x116207ec57f115a 0x221c0aa81e7008a 0x1cc4036830501fa 0x10ec03388f50afe)))))) (q (q (q (q (q (w 0x1e0c03986fd0f96 0x13c05a88770a46 0x271c2514045814e 0x1f9444e81b1130e) (w 0x15fc02287bb0952 0x21dc2918783014e 0x2272022c04f016a 0x15e43f287bb00b2)) (q (w 0x1143fd84a50976 0x13c05a878310ee 0x2cd429187cb0032 0x1bf43e5843b1652) (w 0x148c00c876b00e6 0xdb401e891c808b 0xf6c54989211146 0x166087858100ce))) (q (q (w 0x1c4c54182ff03c9 0x1f9444e81b109ce 0x1f6402c87bb0952 0x21dc3c187310a52) (w 0x684013810a80b3 0x28ac0e981ef110e 0x121c25287e50362 0x19c1fc8b350e62)) (q (w 0x1643fd878310ee 0x1b429f87ba80db 0xd6a02cc0590ff6 0x2ca415784310566) (w 0x11842c08059108a 0x2dc37e80a7008a 0x1dac02780b500e6 0x14ac00c85230fde)))) (q (q (q (w 0x13e49f8554808b 0x3ec23c8543054d 0x9bc0f383910772 0x28ac0e88ae506da) (w 0x9c00580091466 0xf6c4ff80cd1146 0xe0202cc067129a 0x56423f406d8082)) (q (w 0x29e33f874280e7 0x1cbc3a384a70e91 0x3162b580c4816b 0x3ee25f84cb0e8d) (w 0x1e2420983070de5 0x135c08f86d707ce 0x213c07d80a7018a 0x3242b585310ce6))) (q (q (w 0x223a07ec0450032 0x155207fc2af00a2 0x10e445f825f019e 0x33e33888191026) (w 0xfb2081c3cf0d65 0x298433888131562 0x261c21884f50032 0x41e02280b50afe)) (q (w 0x112c31484c11499 0x29e408384d7021e 0x2d42bf84f5130e 0x2d602280fb014e) (w 0x135a067c2d9019d 0x41e0228019018a 0x1f4c084c2430d71 0x213c33d85cf0982))))) (q (q (q (q (w 0x14c433888130ce6 0x6405a88db0ad6 0x4a44f5410b808a 0x1aac08ec88f067e) (w 0x19ec2e7852f0216 0x15ac07d80a70a62 0x11400c80b511b6 0x130407f86cc8217)) (q (w 0x324085811f01fa 0x19ec2dc80fb014e 0x41c00c856b0a62 0x14ac02280b511b6) (w 0x13c1f640a78a52 0x1512027c2dd088e 0x2152053c045014e 0x29c02280b5956a))) (q (q (w 0x204c32783f08193 0xe444340fb8ce2 0x1f3a01cc57f09ce 0x7143c340fd81f6) (w 0xd207fc7dd0ede 0x126c22a8871119e 0x139c27a89870602 0x61424e40358afe)) (q (w 0x11407f84f5006a 0x261a01ac0c9014e 0x15fc064c4f507de 0x19c4409803501fa) (w 0x1b1a07ec0450a62 0x223c596833f13fe 0x29c00c889b0e02 0x114298867b0b9e)))) (q (q (q (w 0x3f42cb80350192 0x11429886711026 0x2ca453b86f0806b 0x1ebc218877714f2) (w 0x12fc27a89870072 0x1d7c38d87c10f9e 0x29c01a85770aca 0x2ea01cc0450032)) (q (w 0x191c03585cf062e 0x32449783f28193 0x9740d881310616 0x32608880a70032) (w 0x13418983171029 0x10c44ea86c701fb 0x44406487871536 0x142c05381bf0032))) (q (q (w 0x1b1a064c045097e 0x66207fc0d11516 0x16614083f900b2 0x213c157805107d1) (w 0x4dc2e388cd10ea 0xd441034051965a 0x27fc066847906ce 0x14436383f91526)) (q (w 0x3fc21884450882 0x1dbc1ed80c90e02 0x15943ee87f71136 0x6405380350aee) (w 0x5a064c039008a 0x1d6c006801514a2 0x5e22584310cb6 0x5c1ec84df0a29))))))) (q (q (q (q (q (q (w 0x261c08782cf12ea 0xe406484e709ea 0x5e05380350aca 0xd63ee84a70fd1) (w 0x204c2bf89ad1309 0xe602285310ce2 0x3263b084a70ec5 0x33625381c50ef5)) (q (w 0x3a207fc0450192 0x1de425980e990c6 0xe407f87d10f82 0xd405381bf0222) (w 0x5c06485310ce6 0x1bd201cc0450032 0x3fe25387c31592 0x1bca083c2811239))) (q (q (w 0xe407f87c11592 0x5c29886711026 0x216c3e14039808a 0x11400c80390aee) (w 0x3340224039802e 0x192403986d6819b 0x218c3d8808d07b6 0x3343e886670966)) (q (w 0x15fc08880ed08a6 0x19cc01c8461006a 0x14c433d85b90cf2 0x23602280170192) (w 0x3fe44389ad0abd 0x1ecc085c3db1146 0x11425f84a70e46 0x1ec2094c57f014e)))) (q (q (q (w 0x1f4438f84b30216 0xd42bf80a70252 0x1e843bc410b808a 0x23408580cd0de6) (w 0x19ec33886091026 0x6400b80c90a62 0x1b62046c039008a 0x57c0ac86bb152e)) (q (w 0xf6c03a87f908fe 0x129c089877b0f66 0x29c0228019097e 0x114c076857f0a16) (w 0x13b418982608227 0x4a612387d3041a 0x1ae40bcc15f0331 0x1de425987b10252))) (q (q (w 0x29c07681130fa2 0x5c06480350afe 0x23401c80450032 0x151c154806a811b) (w 0x112c330842709be 0xf6c45188870abe 0x12fc25387230f66 0x1ae2087c10f0afe)) (q (w 0x157c21880d11516 0x1ec41ed88a3110e 0x1f4438f86f30966 0x15fc053810b021e) (w 0x6400b80c9006a 0xd60468039008a 0x47c43a862b0db1 0x281c40b86bb0c0a))))) (q (q (q (q (w 0x1ecc37a82d7048e 0x6425f84a70ef6 0xd6c59440d1808a 0x3443e986f30ef2) (w 0xe4230808d006a 0x11400c80170192 0x173c297811c802f 0xd62b585310cf6)) (q (w 0x19c13482811129 0x1c6c3d780350d6e 0xe625f81b1018a 0x236409892f117d) (w 0x14c401c86710f82 0x1dda01cc56b0362 0x3462b580c5038a 0x42e3ab80cf0ebd))) (q (q (w 0x3443e080cf0ef1 0x33e2b585310216 0x1bc44098819009d 0x15ac29880c50ce2) (w 0x5c05380cf0072 0x2d201cc0450032 0x6400b80a70ad6 0x71435740cf808a)) (q (w 0x5e402280190ad6 0x29c0228019006a 0x7144b140d18b2e 0x15ac067803901a2) (w 0x3460228019002e 0x1d5c04180bf0d59 0x6fc06780d112da 0x6400b856b014e)))) (q (q (q (w 0x422041c039008a 0x173c3e980390262 0x204c339884f0cf6 0x15ac04185310ce2) (w 0x29c0228019002e 0x104c0b18ae881a3 0x101402483e70d36 0x1ae2024c7b1016e)) (q (w 0x14bc0688049144a 0x19ec2e78039014e 0x20c2988673109e 0x11400c80170ad6) (w 0x12450e87788093 0x1d84298867b0c12 0x6400b856b0106 0x6943574049808a))) (q (q (w 0xf9421889188107 0x27fc1ac833f07da 0xd404183f91526 0x7cc4a9408387b6) (w 0x1ba2041c08312c6 0x204c04187570c7a 0x14c43398671109e 0x5c2b580a7019e)) (q (w 0xe42cb80450032 0x3143e140398092 0x6400b8039094e 0x3143e04049808a) (w 0x11400c80170092 0xd409886ba8093 0x12fc25380cd0f66 0x6400b856b014e)))))) (q (q (q (q (q (w 0x12402280390192 0x1ec40bc8108818b 0x3143e887d30966 0x213c33d85cf014e) (w 0x14c433888130ce6 0x6400b856b0072 0x3160248597008a 0x1ecc01a80590d75)) (q (w 0x12fc25380830e46 0x19cc4278549014e 0x15ac29886711026 0xd62cb80450032) (w 0x31401a8a530de5 0x5c01c80c90092 0x5e29480450032 0xfb201ac0671141))) (q (q (w 0x14ac00b4039892a 0x12fc25387b2802f 0x1ec425987d08093 0x12fc38b40498092) (w 0x4bc29840598e3e 0x213c2e78673165a 0x220c53040838c76 0x32629587a6818b)) (q (w 0x5c44080c50031 0x25ac02140c5808a 0x111422080508087 0x12e43f586fb1516) (w 0x15d409b810080a3 0x3b402887d70cce 0x97406289c10f56 0x11400c80171102)))) (q (q (q (w 0x173c3e9824280a3 0x14c433888130cf6 0x110c31240c58ad6 0x2f41f889eb005a) (w 0x12341a582550496 0x173c2dc8813018a 0x15ac298867b0ce2 0x124c4b0836f00a2)) (q (w 0x97404183e90086 0x11400c80171102 0xb602280170192 0x14ac3d380fd017d) (w 0x29c0df802d0f5a 0x11400b80191102 0x29844c880fa805b 0x27ac2af88bc80a3))) (q (q (w 0x11cc1ac8477048a 0x7f41c1838702e6 0x9c02889c107f2 0x6418781a10046) (w 0x28ac0e981ef04d2 0x10c0d8896100ce 0xb41408059002e 0x9e29580a7008a)) (q (w 0x1c40e280e90ce5 0x146123857714c2 0x19c419f88130e15 0x11f202cc531111e) (w 0x57c22981df0ff2 0xabc07a407187f2 0x211422284410c0a 0x1c437d87a31652))))) (q (q (q (q (w 0x159445e85750fd6 0x1444e083f900b2 0x124c1b781bf0f4e 0x29c4b080670086) (w 0x5c01387ad005a 0x5e29580450032 0x2b3200cc1b11321 0x14a400b4027842e)) (q (w 0x28e40b5800e802f 0x2152016c36d01ba 0x79a022ca35007a 0x113442540518416) (w 0x1c619e885480b3 0x9ac55181951455 0x20e05580a900e2 0x232013c02712e5))) (q (q (w 0xa04599408d8362 0xa3c03388b2814f 0xabc03780c0817f 0x30617d8a0480df) (w 0x1be0a0818d00dd 0x247a062c1750331 0x326191831d043e 0x3362a8820309e5)) (q (w 0x3262f88a910191 0x1b02067c61f0bcd 0x297a068c6bb095a 0x12cc3ae40398072) (w 0xbac15340dd8ec6 0x3b611c88fa81d3 0x212200cc2810031 0xcc207ac2f50b1a)))) (q (q (q (w 0x168c50540fb90b2 0x42613f89c881fb 0x3ee0d5823b01f5 0x42e3e6859d0ff9) (w 0x128427b891506d5 0xfc0dc410f893a 0x2afa089c49d0936 0x4762e686390b62)) (q (w 0xfaa08fc20f1251 0x4dc34941298496 0x4d434b412f8296 0x2a9a097c12f0dda) (w 0x27142b04135808e 0x1f520a0c58b0c1a 0xda01fc60d007e 0x16c03840378a4e))) (q (q (w 0xa040d881d1021a 0x5c39a4071814e 0x5e62c28b0682e7 0x5fe149859f160d) (w 0x63e2d0829112a1 0x183a0ccc35911bd 0x52c52e41a58ade 0x126c10985068297)) (q (w 0x5c32641ab8942 0x77e1b389b4838b 0x78600285e507e1 0x7640f781f90e1d) (w 0x79600b880483b3 0x8e419b81f505d9 0x2b120b0c16111fa 0xd841f641e984f6))))))))) (q (q (q (q (q (q (q (q (w 0xa1c11d81cc83eb 0xe1c1ea88ba83f3 0x249a0ffc353162a 0x14c2088c5490222) (w 0x57c23d8413111a 0xfe421881110dfe 0x2622088c93507b6 0xedc0ef42038b16)) (q (w 0x6ae24d81ab0716 0x79a0efc0170ed9 0xa4429a4205842e 0x146c0fd8204840f) (w 0x15a0fdc2a10a3a 0x25dc54740578472 0x13e442b420582d2 0x1572104c8590586))) (q (q (w 0xf5c4a1420b85f2 0x183401f836a841b 0x84e0a88954841f 0x23c210dc3df1425) (w 0x3342a9421d8682 0x85e10b8506819b 0x576147815d09c9 0x14210fcb130ea5)) (q (w 0x2a62028c2a103e2 0x26c20f8c061052a 0x6da081c103089a 0x85c24e41b786d2) (w 0x2a344ab8794842f 0x7dc1d642259002 0xd940678ac083ef 0x89e0b9880c819f)))) (q (q (q (w 0x98a114c49704c9 0x26fa115c2611582 0x1634060423584f6 0x3162d180c48183) (w 0x5820ebc01703ad 0x1440fd41618306 0xc601880ce80a3 0x3ea067c03f0281)) (q (w 0x17c0ff40fb84f6 0x1ef425987e68283 0x7fe00b86c483f7 0x9063f384a70fb5) (w 0x90e0cb8a3b144d 0x9163ba84b30ef5 0xf44328aad0705 0x5c04e81c5056e))) (q (q (w 0x5044b4403d82e6 0x37c04780e1007a 0xfe400b8067051e 0x131c3fe403d82ea) (w 0x5c01e80df8ea6 0x38600b80de807b 0x23c021802f0389 0x38403381fd0a5a)) (q (w 0x5d401e828913a2 0x5c4b4402f87f2 0x1ff425687e6807b 0xf6296803c8283) (w 0x173c05e81e313d5 0x213c1f3839d0cf6 0x78e44785310ce6 0x134c26880770ef9))))) (q (q (q (q (w 0x92654e878480ef 0x644100829b0bdd 0x7ac130801b04c6 0x134123886709da) (w 0x1dc1f4876d0f0a 0x1de00b8875109e 0xfcc1f883b10061 0x12b4123881704c6)) (q (w 0x5c3b687fd0f0a 0x1da100c63f0c0a 0x1de00b86c512ce 0x92600b82490d89) (w 0xfc400183b10c39 0x19c440989eb03c6 0xbc03b40038a62 0x9ca03bc03d037e))) (q (q (w 0x502013c1b1004e 0x24f401341e3802e 0x1dc0f1827b0362 0x5dc38c81d4804f) (w 0x10c07f8231032e 0x5cc13d8a1b01a2 0x159431f85c7005e 0x9c339853110ca)) (q (w 0xf40138201002e 0xfca013c36f037e 0x18fc2e380bd165e 0x5c01380de805f) (w 0x36455680ca804f 0x14c4338881303fa 0x14bc00b8027044a 0xda40a0403d81c2)))) (q (q (q (w 0x223c0e2833f0706 0x89401e8093012e 0xfe400b852f004e 0x263201ec0e100ce) (w 0x61c0384043802e 0x19f440882590f0a 0x5cc021c0430f32 0x894298867b0b72)) (q (w 0x3842978017004e 0x5c4b481e3007a 0x25a40218140807b 0x16e40b9803d02d6) (w 0x9c11285310cf6 0xf6070852f002e 0x922021c52d12d1 0x204c3f9814100fe))) (q (q (w 0x5c11285310ce2 0x38401e81bf0a5e 0x112c4d84027804e 0xf64b28a2d13fa) (w 0x314549860b1569 0x1b1403bc027002e 0x27f4190407f802e 0x28b204bc6c7145a)) (q (w 0xf444740cb8896 0xcfc00a80cb0f36 0x17433781c506ce 0x25c0628a9313fe) (w 0x9c00b8b0100fe 0x5c03b8804807b 0x1f5203fc0170d8a 0x1fc04bc203038e)))))) (q (q (q (q (q (w 0xf601383db007a 0x22ac2fc854f1149 0x1e1403fc86710de 0x7a2068c01703be) (w 0x182c4f540d985e2 0x34442a835901b2 0x65c04b8805002e 0xf6c00b8183030e)) (q (w 0x73204bc52d004e 0x201206cc23b04f6 0x264a070c01712ea 0x68c218865b11ae) (w 0x28b44fe80cb06b2 0x3840f2860d0faa 0x9c04b8b010a5a 0x3fe00b878481c3))) (q (q (w 0x1fcc00084ed0455 0x13412381eb0322 0x77c0688785002e 0x178c32f85dd002e) (w 0x142c0df84cd0cba 0x124c1b78487004e 0x6070803d0a5a 0x36401ec60b0169)) (q (w 0x25c07080010362 0x1282000c027002e 0x1f44254097956a 0x10c4223882b06e6) (w 0x2c0203ec01708c2 0x39a05ac4db03ee 0x17413c82a701ee 0x9640cf82f10552)))) (q (q (q (w 0x27a40c38237045e 0x27c419a40d18922 0x23e405e812b0386 0xbc4139827d0d8a) (w 0x26c406884dd0a22 0xf9c19f8413016a 0xfb432385cf07d2 0xf6c43a884f00fa)) (q (w 0x5c3b687530e6a 0x34431f83f281a3 0x25c2b2860b0ad6 0x14bc250849d06b2) (w 0x2442968001002e 0x11c05e4097804e 0x1a8c13a827d0d8a 0xa8c09240d1802e))) (q (q (w 0x111c493882b05c6 0x34413683f10862 0x5c23085c70c7e 0x3460c282f10a92) (w 0xe04248801d00d1 0x213c1f4833f09aa 0x8fc117808101a2 0x145428e81bb046e)) (q (w 0xf6c2b2860b0ad6 0x9c04881b7133e 0x43a98097030a 0x1f41f8401d802e) (w 0x9c297830f0b46 0x1134474867c80d3 0x2d40c389b104b2 0xf9c19f84130922))))) (q (q (q (q (w 0x1e6402786ff111e 0x213c409881900d2 0x19ec33986710b72 0x2441ed801d0a62) (w 0x14b43b68001004e 0xe74001401d802e 0x444362888f07ce 0x1fcc013836f0c16)) (q (w 0x16437f4003802e 0x3a2027c4611056 0xca02cc85901e6 0xfb42e0864300f6) (w 0x18741a683630c36 0x94c0c581c30252 0x121c15382a904b2 0xa6420380170fe6))) (q (q (w 0xfa41f3839d10ea 0x1743624033909e 0x3e437f864d025a 0x1b840c4803301ee) (w 0x168c178807d00b2 0x21d44278003061e 0x6dc243836f0a5e 0x1db400087530346)) (q (w 0x136c4d884070a5a 0x13740f38091002e 0x614013899f003a 0x4c1ca4003812e) (w 0x123c017401380ba 0x14c430580130d8a 0x13744d880030ce6 0xf6c00b801d09b6)))) (q (q (q (w 0x6140138091036e 0x40c23d4003812e 0x4640e081268027 0x18240d385b910ce) (w 0xfa400ec2470c76 0x1db43f98487067e 0x121c00e402f802e 0x1fcc00087530926)) (q (w 0x5c3b680030f0a 0x13b40e08262803b 0x4a019c24700fe 0xcc36283f902be) (w 0x741f38413016a 0x1db40f986ff005e 0x5c3a987f30f0a 0x124c243802707b6))) (q (q (w 0x2512000c0030002 0x155c35184eb047e 0x16c42e28689026a 0x2b441f8851f114a) (w 0x111c50882e90f32 0xe013801714a6 0x1832000c52d0001 0x54008800d067a)) (q (w 0x13d42b140118ca2 0x24400884db100a 0x5cc01383db002e 0x32c40240138002) (w 0x5c00080270026 0x108c22680728003 0x1d4c25a87e68027 0x5c0ff8077002b))))))) (q (q (q (q (q (q (w 0x66c0fc401d8002 0x68c3b6860b0ea6 0x21c0f9863d0006 0x243a001c027002e) (w 0x104c27682610a9e 0x5940ef804f048e 0x14bc2b2860b0ad6 0x1cd405b8487004e)) (q (w 0x1d4c00186ff0fe6 0x5c00087e7096a 0xbc54e8530805f 0x5c3f987e7096a) (w 0x79400e80ff0002 0xcfc2098832803b 0x2a4c4ff847906b2 0x2ea017c3db07f2))) (q (q (w 0x1db40e48799062a 0x99413182cf048e 0x19cc1f98531092e 0x213c30485cf1026) (w 0x1d4c39a863b0c62 0x20b41324033896a 0x16424b85aa80b3 0xf9c209847f0256)) (q (w 0xbc362803309da 0x1fcc3f384b50ea6 0x424383db002e 0x7422580270b16) (w 0x5200ec0170f0a 0x221c26e89e90466 0x162c225855f02e6 0x2a4c19d802c802b)))) (q (q (q (w 0x1d4c5188a6f0a5a 0x1b1425a83f900ba 0x9741ed87350fce 0xe440008027002e) (w 0x4b4370402d803a 0x1e6456888d303ae 0xce00b87350a16 0x2a8c28484dd0a31)) (q (w 0xd4c1c040598606 0x2a41b6864d00be 0x3c402c81230156 0x173c53186e102b2) (w 0x14c437f867b089a 0x1d4c019896514a6 0x1cd440287e7096a 0x401383db002e))) (q (q (w 0x54016801d0722 0x40138017003a 0xd3c5138154802b 0x1cd42ad84fb1362) (w 0x72c0e38990803b 0xd3c580820d144e 0x162c00e844f1362 0x5ac370401d8e6a)) (q (w 0x1e643d28789157a 0x314033876d0dfe 0xfe402e852d0262 0xb612e873506de) (w 0x7d201cc43f0071 0x298c01c87410886 0x173c42788131032 0x14c433d86730ce2))))) (q (q (q (q (w 0xb4362803312ca 0x9c230801d100a 0x12d43a987f3002a 0x7600b80010fce) (w 0x3f410684511361 0x1bfc2b2860b0476 0x1b1412480030a62 0xfa4209833f13fe)) (q (w 0x5401383db07ce 0x1f9c25a87530fe6 0x5c00e87850002 0x91c24b8262805b) (w 0x182c15f876d07e6 0x182440986730a62 0xb431d8631109e 0x1f9c25a8753004e))) (q (q (w 0x5c00e87850002 0xef4415847e805b 0x251400189b1085e 0x31411d86c5041a) (w 0x11842b2860b0ad6 0x1d4c00a802707b6 0x1e1400087e7096a 0xe0168017003a)) (q (w 0x1dc00b87f30491 0x12d43a980030a62 0x5c00e80010fce 0x273c1a7875a8007) (w 0x162c54989ff005e 0xb3c11485aa805b 0x8f42b08075025e 0x288427d844f0476)))) (q (q (q (w 0xc4c40b402f8b16 0x8ec3b68799009a 0x26c4580820d0336 0x9242768531005e) (w 0x20142c5802d0d8a 0x1d4c00e87850006 0x1cd43f987e7096a 0x42438027002e)) (q (w 0x5cc4434001802a 0x13b422482608007 0x1b200ac247009a 0x173c44780bd067e) (w 0x27ac1ac85310cf6 0x400b8240803b 0x9c55a8a92805b 0x1d4a017c0170d8a))) (q (q (w 0xbc01cc7db0982 0x227a017c001002e 0x25943cd4059874e 0x27fc02c84f500bb) (w 0x15941ed8039018a 0x182c062803880b3 0x5c01786c500b2 0xbe0168001004e)) (q (w 0x5bc469830d150d 0x201202cc1dd0026 0xf6c00b823b0406 0x16b2034c02d004e) (w 0x86c2188453025e 0x1a402e84f5145a 0x401380170072 0x1762b2802f005a)))))) (q (q (q (q (q (w 0x3f419a82ed08bd 0x138c1c6816f0412 0x132034c51d0752 0xbb43b683350552) (w 0x4b437f882b02ca 0x118427180690dc2 0x1f6c26087350a92 0x8ec02583db0a3a)) (q (w 0x1e1401685650c16 0xe4017856b0066 0x5c02e80270002 0x152c2448668809b) (w 0x243c03f82470c62 0x594209876d07ce 0x1b8409686ff009e 0x1344d884e900b2))) (q (q (w 0x2514025878509f2 0xe411d80330a3a 0x182c2b587350fb6 0x5c2b2805d0a92) (w 0x401383db0a5e 0x601780b7005a 0xbc01383db0039 0xf6400840018002)) (q (w 0x13d406588d107a6 0x460ed858b0a92 0x73c0ea881f0abd 0x24006801f0896) (w 0x14741e983d906aa 0x8cc26e8a27032e 0x162c00887730092 0x4627a80ce801b)))) (q (q (q (w 0x7ea00ec4b30f79 0x3400b80030022 0x5c00e40038002 0x83c00b87e70002) (w 0x156a008c001089e 0x219a00ec0110b16 0x12cc0b6401f8e0e 0x211437f40278cc2)) (q (w 0x5c3cc80170cfa 0xbe2118088805b 0xbc016852d01b9 0x9c00182450092) (w 0x89c0088a2d09f6 0x7427e81e701c6 0x157c0008173001a 0x372006c0110b16))) (q (q (w 0x14b40b5815f005a 0x14bc23f8479080a 0x250c11d8003048a 0x34024858b07b2) (w 0x40088a2d0ee6 0x66c00f80dc803b 0x104c1d28491030e 0x91400684db003a)) (q (w 0x4451687730092 0x1ff2001c0010006 0xc006c7bd098a 0x32001c001002e) (w 0x9ec01e4011802e 0x7943c2801701a6 0xd14447401d802e 0x19cc12385e9000a))))) (q (q (q (q (w 0x204c544867b0c12 0x223a002c5310ce2 0x14dc1c480278682 0x2a2400284851432) (w 0x14c433986711026 0x1fcc0df84870056 0xae00b80010f7a 0x8ec50a80150d89)) (q (w 0x15944b2860b1056 0x11840f987f30056 0x121c2498011002e 0xc00e81b3037e) (w 0xc00b88050002 0x7600b852d0eda 0xae3de84cb0ea5 0x25bc00b8001003a))) (q (q (w 0x33200ec001002e 0xb63318389087e 0xbe000801712dd 0x1401384030059) (w 0x44285852d0eda 0x206426587f30926 0x23dc00188051512 0x1e1429886711026)) (q (w 0x74017802b146a 0x1600080170f7a 0x2cc02883d90485 0x1b140bd828f066e) (w 0x7cc37f882b002a 0x182c296823b0eda 0x1e14002856512ca 0x201401584cb146a)))) (q (q (q (w 0x121c39a87f30f7a 0x5c230801d005e 0x7ec00080030022 0xf82000c0170002) (w 0x108c50640038b3a 0x9840728252800b 0x26dc4894011848e 0x543d086fe802b)) (q (w 0x91c50e88050b0e 0xb644898804802b 0x103410a401d859e 0x274a013c95907ba) (w 0xfa4209841706be 0xae3f987bd07ce 0xac013800f00a5 0x180c4098639086a))) (q (q (w 0x57c31585f90bfe 0xae370824704a2 0x287430385b11359 0x26c2017c76d005b) (w 0x15bc30840338852 0x5d40b587990cfa 0x1ef201cc2470256 0xf6292895d06ba)) (q (w 0x5f40ab802d1009 0x2bc54b86e102b2 0x1ff40858a430f0a 0x20c423080b7094a) (w 0x1e641fb85250fb6 0x12943fe402d831e 0xf401686c515de 0xb63a985250fb6)))))))) (q (q (q (q (q (w 0x2c404182831589 0x85a005c00b01ce 0x6c456285870b3a 0xf61fb8a430506) (w 0x16ac4f38a2f0c8d 0xd6401e878507e6 0xfdc292839f06ae 0x126418818f0f32)) (q (w 0x1cd402480090015 0x161c493400b816e 0x1e141f88a430152 0x204c1f4848d10ce) (w 0x171c2e28875109e 0x15402f80bd0c9a 0x14943ed800b0082 0x81a005c83107ee))) (q (q (w 0x24c2020c7991052 0x91c31d86310c12 0x1ef402287850b26 0x14943ed88310016) (w 0x1174047864c8017 0x22dc2c987bd00ce 0x21d442782530cfa 0x5416c86050072)) (q (w 0x20c42978827048e 0xfec02085250fb6 0x201457787fd08c2 0xf200ac1ed0b0e) (w 0x1e1442a804506ce 0x2c362821f002a 0x2e3a9802d0fce 0x5f40ab802f1009)))) (q (q (q (w 0x1b843de87fd02b2 0x2a5c25484a50dfe 0xa0c3cc8785140e 0x209c3a9821f0522) (w 0x14943ed88310a5e 0x1ef40858950802b 0x5423084a9094a 0x22e200ac5250fb6)) (q (w 0x20140d58a1d06b2 0xfdc2d9895f0082 0x1e14418852508c2 0x12ec085402d93c6) (w 0x18c2017c5250fb6 0x4742c986071262 0x1ef401781ed0d8a 0x14943ed84610fe6))) (q (q (w 0xca017c831048e 0x273401384830026 0x1b8450386ff02b2 0x14cc10f8a97141e) (w 0xbc1fb802d0082 0x543f389e30f0a 0x20c43a984610016 0x4e29788268017)) (q (w 0x1db412383430d15 0x5600580138026 0x5400289590f79 0x114c418801d0056) (w 0x1b8200ec3fb1132 0x256431584830852 0x5430287bd10ea 0x1e143cc82470f42))))) (q (q (w 0x20c41428293018e 0x113c22589b107f6 0x17f2013c3fb0a6a 0x19f4167802b828a) (w 0x88c0c6855f0dc2 0xf743ed80050d46 0x1ef40ab852512b2 0x1e143cc80eb002a)) (w 0x29941428293018e 0xb61fd88310016 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1843321),(1,75264524615085071063580817),(2,77379554490088964775714969),(3,224851335888900),(5,138555177050152),(6,138554572865657),(7,98966516703367),(8,767615921090648358517089951797),(9,1135044000194420777),(10,1135044010395115575),(11,253),(12,77077544220447964851880089),(14,42540468503563282842733591326089551927),(15,50581226299428),(19,5192928284126377300173562219520031),(20,76171182104311845520310405),(21,160950945671151468505186148369),(22,633902378433395666525025935511),(24,30830486416546752706707495),(26,72845197051656489550512281),(27,1121523314231533737),(31,140203907670151),(33,138554572710009),(43,7121271967703062683781),(50,8892235968219517862033),(53,188573022650421),(55,30527775260712291088408584),(56,8523220013705361375385),(70,15238051037014668599393),(71,7969822190145161552008),(83,1040432130579177619),(86,12618725991631763996880),(95,8892235973167320187033),(96,1148550410023739551),(100,3568293475114258821871715882302754211884285984),(106,8523817057),(108,8892199938872743084196),(109,68010047175525681025196180),(111,138554572603513),(117,77380439947316950446899353),(118,58337681405931763667296401),(119,75263602088697212062343304),(122,1148550411634352311),(125,5192893603971444565228516766138525),(128,70376864612377),(130,170980971102281),(131,77075773283475643096572054),(132,1121528812863496375),(133,1157563659410341984),(134,824251651548455047),(135,8892371085005438771366),(137,1071983717122425000),(138,6509813789),(141,824255500174696583),(143,9445602261634188107936),(147,170427993604115),(159,9187383865151929393302),(160,138554573111417),(165,1261043632543309841),(171,9187564039927510933664),(174,614085966452651443794104991892),(176,77378373727303970311102609),(184,12987079847173117673545),(188,9408961006403728113817),(189,77378373745318368619258009),(191,1121528811856863385),(192,9408961005853435420841),(204,109405098385444),(208,1026919682631049348),(210,38387564029692099474923568),(212,3911146628528099205145),(214,8892371076208741654664),(218,572010484359241759),(220,819750800968704134),(222,1035927981531652230),(236,9445877012551230136485),(240,6937351639313526013230056263188499),(243,102266259734690),(244,1040437629546848425),(248,9187564009137426866321),(249,69822679785503),(253,138553901777017),(258,633902376256387104909458383001),(261,1153061708312879279),(264,67102172214685994126139542),(265,38690090776618873446072337),(270,186923486912585),(271,1135044007710490648),(273,1135039057156775977),(275,140200686117036),(278,77378373727300121617735825),(282,106115154436265),(288,138553902006393),(292,1697957125278220328),(334,1134994527540666500),(357,1783483733065326668),(358,1135011022027219100),(376,869299743725289634),(388,1148544913472086175),(446,69823472874997517238272169),(455,1148524020133732502),(465,1153054011731583152),(469,69825498456093),(518,9445746396066468855963),(537,75262384554053699334561942),(538,170428463505427),(542,4685909879624235917343),(558,69823878703367138647023751),(566,576514084926357536),(568,576514083986341917),(626,614085966120610051017088876692),(702,1121500773102117017),(712,141303955308656),(714,136905171460193),(726,6308495385),(728,3514711),(732,3547445),(733,454915243102347305),(734,762659319474267695125717385220),(742,3514649),(743,3547417),(748,3547423),(751,3252517),(759,1319612968828518444),(760,1824016129241759820),(772,3547447),(774,140203907670214),(777,188029844054113),(800,3449175),(806,138548264091780),(826,4722911454162711871520),(827,1148548761762848927),(830,1134992872366907445),(837,16913473636),(914,77378373727307269114462368),(923,1837526928593756238),(959,77380661429843023222284383),(974,9445881516151260635312),(976,1396151622304178207),(1002,140203907670182),(1016,9297848146915528572982),(1027,188023401332809),(1033,3383639),(1034,279253417023766553),(1035,170428463505461),(1036,3383679),(1037,576530577600528439),(1038,9187383865151929393300),(1048,2039860),(1051,22884892742),(1053,12654903335411828523040),(1056,633883637758609121719283343517),(1057,141295700869184),(1060,1153061708514517182),(1062,1148519072331456662),(1063,3416405),(1068,869298643609600157),(1073,207261633257479),(1075,169328482099236),(1079,576527276448325668),(1080,1085469776657326242),(1081,1153058407294771353),(1082,3416373),(1087,37386952523812),(1095,8590925892),(1099,9445746394416664543325),(1106,3383390),(1108,576514084926259232),(1110,77380144857937673180225672),(1112,576530577802002464),(1115,65288783422205409042309253),(1119,188025011970118),(1122,11437553318590417379366),(1123,22817808413),(1124,633898145016018457555637633181),(1130,51680737902630),(1134,9445602263833815408807),(1136,633898145016036472505312231584),(1143,6174277657),(1145,16710443045),(1152,1148548761762881695),(1153,138554572054569),(1154,138548934877278),(1156,138553766518825),(1157,1148519072331456665),(1159,770140),(1165,7969822193993922060423),(1166,9408668240540165488790),(1169,65289410679057909577621637),(1171,139654889455711),(1178,8590925918),(1179,3088478),(1182,1148524020201087142),(1196,1135030815786934473),(1204,138554573095033),(1207,138553767559289),(1208,631425591254550762235765325996),(1223,141295700803648),(1226,1148556456263868446),(1227,1135012667871666273),(1232,126034206367928146957844486),(1235,77380144655278989489987729),(1240,138553096519884),(1241,1040440377788924038),(1242,8412688189493968707782),(1244,1135039060378656865),(1246,9445881516150320652447),(1249,140204444623079),(1254,77379554463060768935116959),(1259,70375253991453),(1263,194070715285577),(1264,1135039056150732897),(1265,1121523313090568342),(1266,1148554809076883646),(1269,8590925894),(1287,1121523315305422983),(1288,69822679760927),(1290,7121235938906178003079),(1295,69825498456119),(1304,7969930299079092674713),(1310,9408974521600119152735),(1323,828759099802157065),(1328,206716306989121),(1330,1153058408905506969),(1335,1135008822264774680),(1336,1135017066924613713),(1338,70375254482976),(1344,1387164214124494889),(1345,828759099802173573),(1351,633883637574105654933947916441),(1352,14905446628856040955950),(1371,170427993727014),(1378,1040435979876753577),(1381,27716755487),(1382,9372026980360896495785),(1400,1135000025098764425),(1404,1135007170179113025),(1411,1153058407294894233),(1414,8486475161939978813574),(1416,1135016517638963332),(1421,5111702065834015653545581921583238),(1423,69825498185753),(1424,69825498456089),(1426,69520023849408354581545094),(1429,436884901674262559),(1430,153935990218777)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1652298 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0xb422980270dfd 0xb64e187fc804f 0x21d42928a810fb5 0x1e6412387a10c0a) (w 0x299414282930f0a 0x1e62017c8310016 0xa141498785003a 0x9c01786ff14ca)) (q (w 0x1a8c110802a803b 0x19f4479838700c6 0x120c21483a50dc2 0xfec00589591362) (w 0x1e1416c828d0eda 0x20141498799050a 0x88c0d24027803a 0x55c33e83dd0ffa))) (q (q (w 0x9c22680050902 0x1e1400e88050016 0x1db41498799050a 0x57c1fd89cd051a) (w 0xa1400a8784804f 0x25643de85350057 0x543de402f87f6 0x540138534802b)) (q (w 0x214040401587f6 0x3bc1088121001e 0x294142852701b6 0x1420680150f0a) (w 0xfec0178391089a 0x10c4487400582be 0x1424180eb0826 0x2422002c3fb02be)))) (q (q (q (w 0x1ef4005800f8a4a 0x1f9c50789b2802b 0x6fc29287db0956 0x249c1fd83f506b2) (w 0x181c2d8802b0f7a 0x2c146876d102e 0x1bfc00e880505d2 0x29941428785000a)) (q (w 0x2c25e87da800b 0x149423080050216 0x76255868a800b 0xe944da40278fce) (w 0x74005402b86fe 0x23cc0cc89b2805f 0x6fc1fb8a0f1062 0xbc3f3825d0016))) (q (q (w 0xbc00987bc805f 0x225c1f340138016 0x171c370884f02b2 0x2c023814b00de) (w 0x1db4084879907b6 0xfdc29287db0a4e 0x42c00987850ffa 0x14362801508c2)) (q (w 0xf9c1ac8836805f 0x55c209802b0862 0xbc35181630006 0xfdc3fe852507b6) (w 0x204c0564003802a 0x2cb447785c50826 0x1e6400186ff026e 0x1ff408583db0212))))) (q (q (q (q (w 0x1e1400286c508c2 0x12f400a83f70026 0x1bfa001c68b0016 0x1616782dd0afa) (w 0x2e0d8837d021d 0x4e3fe84a50d15 0x4c3f382351599 0x7640d040138302)) (q (w 0x8ec49e80d91506 0x2e40ec8a56802b 0x232407d812b05e2 0x191c20d85cf0dc2) (w 0x201421c83f1121e 0x1b1400187cd0e6a 0x1f9c25487bd02fe 0x42400580150fb6))) (q (q (w 0x167c29285270476 0x2412015c2830026 0xbd44f280fb0862 0x8ec00580150056) (w 0x167c29285270212 0xc3e687350026 0x10c43bf400b8506 0x5e4362814f0b5a)) (q (w 0x14943ed84a90f7a 0xa0c00187cd0b0a 0xc00088008027 0x1f3406a88008003) (w 0x40440040038002 0x16b423288ee802b 0x5600087cd002a 0x26f41d184551361)))) (q (q (q (w 0x8fc060885909fa 0xae17d8735134e 0x131c298827b0491 0xac3fe89e101be) (w 0x2dc39a87f3045a 0x53c3cc814d0d46 0x4e437f81430dc2 0x200400087cd002a)) (q (w 0x37c0f482488057 0x163429884c70282 0xbec0158565131e 0x2dc40087f30a92) (w 0x4e437f814f0f32 0x5600087cd002a 0x54001c0031009 0x15941028996802b))) (q (q (w 0x1db40ea818710de 0x1cd4049809915e2 0xbe55b87848057 0x7540d9819b0481) (w 0x26c04a8af10c9a 0xbe0d1802f0eda 0x61c04a801f0ed9 0x285454181cd0c9a)) (q (w 0x19cc5308799005e 0x231c31d884f0c12 0x1f3401586e10836 0x5436288010002) (w 0x49a00fc7850006 0x74430489a10346 0x61c33d867310c6 0x1314437853100ce)))))) (q (q (q (q (q (w 0x1ff44f0800d0972 0x5436280010f9a 0x17ba015c2471002 0xb542dc85bd055a) (w 0x19ec246801b0cea 0x21bc44781510426 0x265c351829914c2 0x8ec11e88710f32)) (q (w 0x1cd43f982470056 0x6fc40080010f9a 0x8ec021402b8432 0x213c3398a610f32) (w 0x1db404c86e1118e 0x1f343c2801f0056 0x5436288010002 0x46c0f7891c803f))) (q (q (w 0x1cd432687f1021a 0x30c083402b84ba 0x7ec0a08b0d0466 0x8c012807103aa) (w 0x1cd4578802b0012 0x1bfc4cb89d68013 0x24c426838f0dc2 0x1f3400f80090142)) (q (w 0x5436288010002 0xb2c1f840098006 0x16f41f385df0832 0x6c2dc884f1026) (w 0x19ec3398671091a 0x2984437888f048e 0xa2c3cc89970eda 0x1fcc004828f14de)))) (q (q (q (w 0x1b1440080010f9a 0x2982004c1bf002a 0x43e68801126e 0x1b14147801f8f32) (w 0x1cdc1f3402f802a 0x10dc42787f3000e 0x29843398863005e 0xa3c3cc828b0eda)) (q (w 0x200400a8a6f0d8a 0x223a003c0010f9a 0x8740f0401b8036 0x10d44f584970062) (w 0x219c00d8007024e 0x213c409802f086e 0x19cc33886090b72 0x265c3b68a610cf6))) (q (q (w 0xa3c537828b0f32 0x200400087cd0fe6 0x1e0df80150d8a 0x61c0c988670ed9) (w 0x24040f3887103aa 0x19ec2dc87350862 0x29843388acb0dfe 0xc27a80010f9a)) (q (w 0x19c0038241035a 0x25a400a86c512de 0x231c370401b9002 0x5436284e502a6) (w 0x19cc42780070012 0x29843388acb0dfe 0x20043cc80010f9a 0x1834014800c805f))))) (q (q (q (q (w 0x28c02d819d164a 0x27ac1ac802f053a 0x2b2c37f801f0036 0x1b1412e8a610ce2) (w 0x1c0048003002a 0x1f3440089970f32 0xd40a0401b8002 0x7e39a807103f6)) (q (w 0x65c01580a70481 0x24d200fc01f032a 0x242c017c6ff0876 0x1f344cb801b0f0a) (w 0x5436288010002 0x75200dc0070006 0x2bc4015823b033a 0x6405081410482))) (q (q (w 0x6639a801f020e 0x6f410282cd11b9 0x14b411d858d0076 0x7ec0a08241017e) (w 0x89a00cc0190e6a 0x16343ce884909ba 0xa74017401f8476 0x7c4f0800d0052)) (q (w 0x6400480010f9a 0x1b1400180070036 0x25c2006c801002a 0x163427a8067115a) (w 0x344b4896f0476 0x5436288010032 0x3600d80070006 0x5a437f81150dc1)))) (q (q (q (w 0x6c00684e502ba 0x43e68009000e 0x6e2003c0150d8a 0x13d42c680f50416) (w 0xc2433b81128013 0xfb4218843b0dfe 0x265c29886711026 0xfc3ea83590012)) (q (w 0x12d43f384f50c1a 0xc003875301be 0xe00087cd1002 0x12f401640078a4a) (w 0x1d4c00180070fb6 0x263a98003004e 0x36001801d0ea5 0x154a003c0070fb5))) (q (q (w 0x18c428f8819000a 0x1f3200ac3e910fe 0x184a00cc0011642 0xcfc343837f0c82) (w 0x13ac00280150aaa 0x165441888f30a26 0x1b141fe82850a6a 0x1f9c21c80030032)) (q (w 0x1ef400087cd0ae2 0x3400488050ea6 0x1c25e84c30ffa 0x1f6a006c7850ea6) (w 0x56292817f1206 0xc3a984bd0d15 0x4ac15488e08033 0x1f6c1f885ad00d6))))))) (q (q (q (q (q (q (w 0x643fe859f0a4a 0x5436285270eda 0x1e6413f800f0f7a 0xc39a8785001a) (w 0x2440284390ea6 0x1db2006c0010f9a 0x201421c85270b76 0x3400087cd0012)) (q (w 0xc34580030ea6 0x361d586e08013 0x3e3de84bb0d15 0x210a00ac6c510e6) (w 0x43e6830f1162 0x662b280030a5e 0x2c6a007c00f0005 0x2cac37f401b811e))) (q (q (w 0x2b143c2801b02a6 0x1f9c2ca845d0ab2 0xff429287db094a 0x16943cc800f00ce) (w 0x1f3423886e10032 0x87c36282510002 0x542b2850b037e 0x1bfa00cc0030012)) (q (w 0x59c0ad86e113ae 0x2c4200ec0010f9a 0x207409f808f004a 0xff41c28387003a) (w 0xf2435187bd00c2 0x159400c83c1079a 0x1b1400087cd002a 0xc00481bf043e)))) (q (q (q (w 0x246c012864c802b 0x20741ef8a31011e 0x1840df821f07fa 0x3200cc6c503e2) (w 0x3600087cd0126 0x28437f81f30f09 0x1b1400680d7013e 0xc00481bf043e)) (q (w 0x22c1e088a8801b 0x164421c85650042 0x8f40ea80010f9a 0x1b1403081bf043e) (w 0x7e00180090ffa 0x1e143f381051189 0x7c32681af0366 0x68c00c87bd001a))) (q (q (w 0x1b14004806103e2 0x10e43fe859f0f32 0x1f3400180150b22 0x287c3e6400d8002) (w 0x277c23740198002 0x278c3de8a710fce 0xc00087cd027e 0xff445b401f8012)) (q (w 0x106c0da86e114e2 0x1fc4052846d0dfe 0x643c2801f0142 0x16443cc8439001a) (w 0x43e685650b3e 0x240df821f0d8a 0x3600a87fd0006 0x663ed84a90fcd))))) (q (q (q (q (w 0xc0048525006e 0xdd4235401f8f7a 0x213c4098655117e 0x22fa010c4390c62) (w 0xf941b883791076 0x95a010c4390042 0x2a3c1548725030e 0x15c43cc823b0672)) (q (w 0x106c370873508de 0x204c32986470b72 0x941bc83e8804b 0x7c3c282470042) (w 0x3458387bd0872 0xc00481bf043e 0x1f3436280150ffa 0xfc431f884f0002))) (q (q (w 0x7e00087cd0872 0x201429289c30031 0x2c1c3de801f004b 0x6fc10f86c5001a) (w 0x543fe80030012 0x270c00c87bc801b 0x87c36281790a4a 0x1ff40018009037e)) (q (w 0x6d437f4019802a 0x59c0a9879914e2 0x8420d86e102d2 0x7e00087cd0f7a) (w 0x10f408b80791521 0xf1437f80050be2 0x194c370846f02a6 0x106c20c87850bb2)))) (q (q (q (w 0x287c3238813082a 0x7435183f108da 0x21cc0bf85650f32 0x644028439003e) (w 0x1fcc00a87fd001a 0x2400180010f9a 0x8e435140058d8a 0x74c09e813b0f32)) (q (w 0x6c14e803b0dfe 0x36033812b1246 0x8c3cc80570d45 0x1b8404e8149028e) (w 0x207409f808f001a 0x36095806707fa 0x210c2cf81710ff9 0x18411c81d502c2))) (q (q (w 0x213c37f86a30caa 0x231c09981470f32 0x1ef4297841b0292 0x6fc10f8005001a) (w 0xc00482510d8a 0x5ea00ac0010f9a 0x3c3fe40199082 0x1b140df821f001a)) (q (w 0x43e680030012 0x240d88af8801f 0x1e1200dc0010f9a 0x182414e8433118a) (w 0x1f6c323819d032e 0x6c3f384a9100e 0x343de87350872 0x94436281bf043e)))))) (q (q (q (q (w 0x4f437f80090006 0x68c00087cd000a 0x7c411e81d5004a 0x1ef40a886a300c2) (w 0x1b140df821f001a 0x43e680030012 0x361288005001e 0x47c09d81f10d45)) (q (w 0x8ec00c8a8f0dfe 0x3c00687990b3e 0x94400087cd0e6a 0x240df821f0d8a) (w 0x1b84002812b0006 0x18540644005802a 0x173421b82d50832 0x2ec2d6881511de))) (q (q (w 0x3b2006c14f14ea 0x1bfc03586a30552 0x28441f8814d059e 0x1e1412385ad1036) (w 0x1f3421c856d0016 0x1c3fe80050002 0x3e00180090522 0x191c2fc86090021)) (q (w 0x16b41f888a50256 0x451e87cc8023 0x1e1400880158006 0x3c40288430302) (w 0xc297830f0522 0x2652007c0050012 0x20141f88ac50876 0x2ec2e28813011a)))) (q (q (q (w 0x12943c287e70506 0x1e644dc814f001a 0x1fcc3fe8007001e 0x2400180010f9a) (w 0x270c3f34007800a 0x2c7c402400d8026 0x53c0d48785001a 0xc00087cd0fe6)) (q (w 0x3600380050012 0x24006800b0f31 0x54402400b8006 0x1e6400087cd0872) (w 0x194351400f801a 0x16b446a814d0346 0x2c3c28247001e 0xa442cf85350802))) (q (w 0x2dc003800d0f32 0xc00087cd000a 0x5c00188310012 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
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
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h11 h28 h33 h42 h43 h44 h52 h58 h59 h62 h122
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u107 := (R u43 Z2170 43)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have good : Claims4 f s1652298 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4165 u62 62),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1140 21),(R (R Z2271 u106 106) u107 107),Z3570⟩,⟨(R Z349 u69 69),Z1428,Z2486,Z3875⟩,⟨Z681,Z1595,Z2850,Z3980⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1867 u116 116),Z3293,Z4061⟩⟩,⟨⟨(R u65 Z67 65),Z1199,Z2358,Z3641⟩,⟨Z541,(R u85 Z1475 85),(R (R (R Z2644 u113 113) u116 116) u123 123),Z3915⟩,⟨Z772,(R Z1631 u28 28),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),Z4003⟩,⟨Z934,(R u101 Z1933 101),Z3309,Z4088⟩⟩,⟨⟨Z141,Z1229,(R u43 Z2395 43),Z3719⟩,⟨(R (R (R Z591 u10 10) u28 28) u44 44),Z1539,(R u52 Z2662 52),Z3936⟩,⟨Z789,(R u42 Z1723 42),(R u122 Z3202 122),Z4021⟩,⟨(R u52 Z993 52),Z2011,Z3403,Z4133⟩⟩,⟨⟨Z184,(R (R (R Z1364 u11 11) u28 28) u59 59),Z2435,Z3823⟩,⟨Z617,Z1566,Z2794,(R Z3959 u62 62)⟩,⟨Z811,(R u43 Z1782 43),(R Z3261 u125 125),Z4042⟩,⟨(R u85 Z1066 85),Z2057,Z3496,Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1156 85),(R u37 Z2278 37),Z3579⟩,⟨Z404,Z1432,(R u52 Z2545 52),Z3885⟩,⟨(R Z697 u10 10),Z1599,Z2858,Z3984⟩,⟨Z894,(R u37 (R (R Z1888 u5 5) u33 33) 37),Z3297,Z4066⟩⟩,⟨⟨Z87,Z1214,Z2370,Z3663⟩,⟨Z550,Z1500,(R u52 Z2650 52),Z3921⟩,⟨Z776,Z1643,(R u122 (R u121 Z2977 121) 122),Z4008⟩,⟨Z959,(R u101 Z1939 101),Z3318,Z4098⟩⟩,⟨⟨Z159,(R u57 Z1242 57),Z2406,Z3742⟩,⟨Z598,Z1546,(R u52 Z2666 52),Z3940⟩,⟨Z793,(R u42 Z1730 42),Z3211,Z4027⟩,⟨Z1020,Z2028,Z3434,Z4137⟩⟩,⟨⟨Z188,Z1372,(R Z2456 u44 44),Z3833⟩,⟨(R Z642 u5 5),Z1572,Z2804,Z3964⟩,⟨Z815,Z1801,Z3270,Z4046⟩,⟨Z1076,(R (R (R u42 (R (R Z2141 u10 10) u41 41) 42) u44 44) u58 58),Z3506,Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1167 85),(R (R Z2325 u105 105) u125 125),Z3615⟩,⟨(R u65 Z443 65),Z1438,(R (R Z2590 u113 113) u116 116),Z3896⟩,⟨Z724,Z1609,Z2889,Z3988⟩,⟨Z906,(R u101 Z1895 101),Z3301,Z4072⟩⟩,⟨⟨(R u1 Z104 1),Z1219,Z2382,Z3707⟩,⟨(R Z562 u107 107),Z1517,(R u52 Z2654 52),Z3925⟩,⟨Z780,Z1654,(R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59),Z4012⟩,⟨Z971,(R u37 Z1969 37),Z3328,Z4106⟩⟩,⟨⟨Z175,Z1288,Z2417,Z3756⟩,⟨Z605,Z1554,(R u37 (R u21 Z2719 21) 37),Z3945⟩,⟨Z797,Z1751,(R Z3232 u59 59),Z4031⟩,⟨(R Z1039 u116 116),Z2043,Z3441,Z4141⟩⟩,⟨⟨Z284,(R Z1388 u89 89),(R Z2461 u44 44),Z3858⟩,⟨Z648,Z1584,Z2815,Z3972⟩,⟨Z820,(R u52 Z1821 52),Z3274,Z4050⟩,⟨(R u85 Z1104 85),(R (R (R u43 (R (R Z2193 u11 11) u41 41) 43) u44 44) u59 59),Z3522,Z4157⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1182,(R u42 Z2340 42),Z3620⟩,⟨Z497,Z1447,Z2639,Z3906⟩,⟨(R Z750 u11 11),(R Z1627 u28 28),(R Z2908 u116 116),Z3999⟩,⟨Z923,(R u101 (R Z1904 u69 69) 101),Z3305,(R Z4077 u62 62)⟩⟩,⟨⟨(R u65 Z118 65),Z1225,(R u43 Z2388 43),Z3713⟩,⟨(R (R (R Z587 u10 10) u11 11) u44 44),Z1530,(R u52 Z2658 52),Z3932⟩,⟨Z784,Z1658,(R u57 Z3118 57),Z4016⟩,⟨Z983,(R u101 Z1995 101),Z3339,Z4110⟩⟩,⟨⟨Z180,(R (R (R Z1314 u10 10) u28 28) u58 58),(R Z2430 u107 107),Z3763⟩,⟨Z613,Z1560,Z2790,Z3954⟩,⟨Z807,Z1765,Z3246,Z4035⟩,⟨(R u85 Z1060 85),Z2051,Z3467,Z4145⟩⟩,⟨⟨Z308,(R (R Z1393 u89 89) u123 123),Z2482,Z3863⟩,⟨Z663,Z1588,Z2839,Z3976⟩,⟨Z830,(R u52 Z1830 52),Z3284,Z4057⟩,⟨(R u85 Z1109 85),Z2267,Z3563,Z4161⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4166,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1144 21),(R (R Z2272 u106 106) u107 107),Z3572⟩,⟨(R Z352 u69 69),Z1429,Z2487,Z3880⟩,⟨Z687,Z1596,Z2851,Z3981⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1868 u116 116),Z3294,Z4062⟩⟩,⟨⟨(R u65 Z69 65),Z1201,Z2359,Z3649⟩,⟨Z543,(R u85 Z1481 85),(R (R Z2645 u116 116) u123 123),(R Z3916 u62 62)⟩,⟨Z773,(R Z1632 u28 28),(R u122 (R u121 Z2973 121) 122),Z4004⟩,⟨Z936,(R u101 Z1934 101),Z3310,Z4090⟩⟩,⟨⟨Z149,Z1230,(R u43 Z2399 43),Z3721⟩,⟨Z595,Z1540,(R u52 Z2663 52),Z3937⟩,⟨Z790,(R u42 Z1726 42),(R u122 Z3203 122),Z4022⟩,⟨(R u52 Z1005 52),Z2019,Z3408,Z4134⟩⟩,⟨⟨Z185,(R (R (R Z1365 u11 11) u28 28) u59 59),Z2437,Z3825⟩,⟨Z618,Z1569,Z2795,Z3960⟩,⟨Z812,(R u43 Z1783 43),(R (R Z3263 u123 123) u125 125),Z4043⟩,⟨(R u85 Z1068 85),Z2059,Z3498,Z4150⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1157 85),(R u101 Z2304 101),Z3602⟩,⟨Z405,Z1434,(R u52 Z2553 52),Z3886⟩,⟨Z720,Z1600,Z2859,Z3985⟩,⟨Z897,(R u101 Z1889 101),Z3298,Z4067⟩⟩,⟨⟨Z88,Z1215,Z2371,Z3665⟩,⟨Z555,Z1501,(R u52 Z2651 52),Z3922⟩,⟨Z777,Z1644,(R u122 (R u121 Z2979 121) 122),Z4009⟩,⟨Z967,(R u101 Z1941 101),Z3321,(R Z4100 u62 62)⟩⟩,⟨⟨Z161,(R u57 Z1245 57),Z2411,Z3746⟩,⟨Z599,Z1547,(R u52 Z2667 52),Z3942⟩,⟨Z794,(R u42 Z1732 42),Z3214,Z4028⟩,⟨Z1026,Z2029,Z3436,Z4138⟩⟩,⟨⟨Z189,Z1373,(R Z2457 u44 44),Z3835⟩,⟨(R Z643 u5 5),Z1580,Z2806,Z3965⟩,⟨Z816,(R Z1813 u107 107),Z3271,Z4047⟩,⟨(R u21 Z1081 21),(R (R u42 (R (R Z2142 u10 10) u41 41) 42) u58 58),Z3512,Z4154⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1168 85),Z2329,Z3616⟩,⟨Z486,Z1439,Z2594,Z3897⟩,⟨Z734,Z1610,Z2893,Z3992⟩,⟨Z920,(R u101 Z1896 101),Z3302,Z4074⟩⟩,⟨⟨(R Z113 u11 11),Z1221,(R u43 Z2383 43),Z3708⟩,⟨(R Z563 u107 107),(R Z1524 u62 62),(R u52 Z2655 52),Z3927⟩,⟨Z781,Z1655,(R u122 Z3091 122),(R Z4013 u62 62)⟩,⟨Z972,(R u37 Z1970 37),Z3331,Z4107⟩⟩,⟨⟨Z176,(R (R (R Z1311 u10 10) u28 28) u58 58),Z2418,Z3758⟩,⟨Z606,Z1557,(R u37 (R u21 Z2720 21) 37),Z3946⟩,⟨Z804,Z1754,(R Z3234 u59 59),(R Z4032 u62 62)⟩,⟨(R Z1040 u116 116),Z2045,Z3449,Z4142⟩⟩,⟨⟨Z291,(R (R Z1389 u89 89) u123 123),Z2470,Z3859⟩,⟨Z654,Z1585,Z2829,Z3973⟩,⟨Z821,Z1822,Z3281,Z4052⟩,⟨(R u85 Z1106 85),(R (R (R u43 (R (R Z2194 u11 11) u41 41) 43) u44 44) u59 59),Z3524,(R Z4158 u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1190,(R u42 Z2342 42),Z3632⟩,⟨Z499,(R u21 Z1449 21),(R (R (R Z2641 u113 113) u116 116) u123 123),Z3910⟩,⟨Z751,(R Z1628 u28 28),(R Z2910 u116 116),Z4000⟩,⟨Z924,(R u37 Z1907 37),Z3306,Z4078⟩⟩,⟨⟨(R u65 Z128 65),Z1226,(R u43 Z2389 43),Z3715⟩,⟨(R (R (R (R Z588 u10 10) u11 11) u28 28) u44 44),Z1536,(R u52 Z2659 52),Z3933⟩,⟨Z786,(R u101 (R u65 Z1692 65) 101),(R u122 Z3196 122),Z4017⟩,⟨Z985,(R u101 Z1996 101),Z3341,Z4111⟩⟩,⟨⟨Z181,(R Z1335 u89 89),(R Z2431 u107 107),Z3774⟩,⟨Z614,Z1562,Z2791,Z3956⟩,⟨Z808,(R u43 Z1770 43),(R (R Z3258 u123 123) u125 125),Z4037⟩,⟨(R u85 Z1061 85),Z2054,Z3488,(R Z4146 u62 62)⟩⟩,⟨⟨Z319,Z1425,Z2483,Z3864⟩,⟨(R Z666 u69 69),Z1589,Z2840,Z3977⟩,⟨(R u21 (R u1 Z836 1) 21),(R u52 Z1834 52),(R Z3288 u62 62),Z4058⟩,⟨(R u85 Z1111 85),Z2268,Z3564,Z4162⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4167 u62 62),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1145 21),(R (R Z2273 u106 106) u107 107),Z3574⟩,⟨Z386,Z1430,(R Z2511 u33 33),Z3881⟩,⟨(R Z693 u10 10),Z1597,Z2855,Z3982⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1869 u116 116),Z3295,(R Z4063 u62 62)⟩⟩,⟨⟨(R u65 Z70 65),Z1202,Z2365,Z3651⟩,⟨Z544,(R u85 Z1487 85),(R u52 Z2648 52),Z3918⟩,⟨Z774,Z1637,(R u122 (R u121 Z2974 121) 122),Z4006⟩,⟨Z941,(R u101 Z1936 101),Z3314,Z4094⟩⟩,⟨⟨Z155,Z1232,(R u43 Z2400 43),Z3722⟩,⟨Z596,Z1541,(R u52 Z2664 52),(R Z3938 u62 62)⟩,⟨Z791,(R u42 Z1727 42),Z3204,Z4025⟩,⟨(R Z1010 u28 28),Z2020,Z3432,Z4135⟩⟩,⟨⟨Z186,(R (R (R Z1366 u11 11) u28 28) u59 59),Z2438,Z3829⟩,⟨Z621,Z1570,Z2802,Z3962⟩,⟨Z813,(R Z1788 u33 33),Z3264,Z4044⟩,⟨(R u85 Z1073 85),(R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58),Z3501,Z4151⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1159 85),(R u101 Z2311 101),Z3613⟩,⟨(R (R (R Z429 u10 10) u11 11) u41 41),Z1436,(R u52 Z2557 52),Z3888⟩,⟨Z722,Z1605,Z2883,Z3986⟩,⟨Z898,(R u101 Z1891 101),Z3299,Z4070⟩⟩,⟨⟨(R u1 Z92 1),Z1216,Z2375,Z3668⟩,⟨(R Z560 u107 107),Z1511,(R u52 Z2652 52),Z3923⟩,⟨Z778,Z1649,(R u122 (R u121 Z2981 121) 122),Z4010⟩,⟨Z969,Z1957,Z3322,Z4102⟩⟩,⟨⟨Z164,(R u57 Z1248 57),Z2412,Z3747⟩,⟨Z601,Z1551,(R u52 Z2670 52),Z3943⟩,⟨Z795,(R Z1735 u33 33),Z3219,Z4029⟩,⟨(R Z1037 u116 116),Z2031,Z3437,(R Z4139 u62 62)⟩⟩,⟨⟨Z261,Z1375,(R Z2458 u44 44),Z3841⟩,⟨Z645,Z1582,Z2811,Z3966⟩,⟨Z817,(R Z1817 u107 107),Z3272,(R Z4048 u62 62)⟩,⟨(R u21 Z1084 21),(R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59),Z3517,Z4155⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1169 85),(R u42 Z2330 42),Z3618⟩,⟨Z488,Z1440,(R u52 Z2600 52),Z3900⟩,⟨(R Z747 u11 11),Z1616,(R Z2906 u116 116),Z3993⟩,⟨Z921,(R u101 Z1898 101),Z3303,Z4075⟩⟩,⟨⟨(R u65 Z116 65),Z1222,Z2385,Z3710⟩,⟨(R Z564 u107 107),Z1527,(R u52 Z2656 52),Z3928⟩,⟨Z782,Z1656,(R (R Z3103 u116 116) u123 123),(R Z4014 u62 62)⟩,⟨Z980,(R u101 Z1985 101),Z3333,Z4108⟩⟩,⟨⟨Z177,(R (R (R Z1312 u10 10) u28 28) u58 58),Z2424,Z3759⟩,⟨Z607,Z1558,(R u101 (R u85 Z2736 85) 101),Z3949⟩,⟨Z805,(R Z1760 u106 106),(R Z3236 u59 59),Z4033⟩,⟨(R Z1041 u116 116),Z2048,Z3454,Z4143⟩⟩,⟨⟨Z293,(R (R Z1390 u89 89) u123 123),Z2476,Z3860⟩,⟨Z656,Z1586,Z2837,Z3974⟩,⟨Z822,(R u52 Z1824 52),Z3282,Z4053⟩,⟨(R u85 Z1107 85),(R (R u43 (R (R Z2196 u11 11) u41 41) 43) u59 59),Z3525,(R Z4159 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1191,(R u42 Z2347 42),Z3635⟩,⟨(R Z510 u106 106),(R u21 Z1456 21),(R (R (R Z2642 u113 113) u116 116) u123 123),Z3913⟩,⟨Z762,(R Z1629 u28 28),(R Z2911 u116 116),Z4001⟩,⟨Z925,(R u37 Z1910 37),Z3307,Z4080⟩⟩,⟨⟨(R u65 Z129 65),Z1227,Z2392,Z3716⟩,⟨(R (R (R (R Z589 u10 10) u11 11) u28 28) u44 44),Z1537,(R u52 Z2660 52),Z3934⟩,⟨Z787,(R u101 (R u65 Z1698 65) 101),(R u122 Z3197 122),Z4018⟩,⟨Z988,(R u101 Z1998 101),Z3345,(R Z4112 u62 62)⟩⟩,⟨⟨Z182,Z1341,(R Z2433 u107 107),Z3793⟩,⟨Z615,Z1563,Z2792,Z3957⟩,⟨Z809,(R u43 Z1773 43),(R (R Z3259 u123 123) u125 125),Z4038⟩,⟨(R u85 Z1062 85),Z2055,Z3489,Z4147⟩⟩,⟨⟨Z331,Z1426,Z2484,Z3866⟩,⟨(R Z669 u69 69),Z1591,Z2841,Z3978⟩,⟨(R u21 (R u1 Z842 1) 21),Z1853,Z3291,Z4059⟩,⟨(R u85 Z1112 85),Z2269,Z3566,(R Z4163 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z1154,Z2276,Z3578⟩,⟨Z397,Z1431,Z2541,Z3883⟩,⟨(R Z694 u10 10),Z1598,Z2856,Z3983⟩,⟨Z883,(R Z1870 u116 116),Z3296,Z4064⟩⟩,⟨⟨(R u65 Z71 65),Z1213,Z2369,Z3661⟩,⟨Z546,(R (R Z1496 u89 89) u125 125),(R u52 Z2649 52),Z3919⟩,⟨Z775,Z1641,(R u122 (R u121 Z2976 121) 122),Z4007⟩,⟨Z944,(R u101 Z1937 101),Z3317,Z4096⟩⟩,⟨⟨Z158,(R u57 Z1239 57),(R u43 Z2401 43),Z3724⟩,⟨Z597,Z1542,(R u52 Z2665 52),Z3939⟩,⟨Z792,(R u42 Z1729 42),(R Z3208 u125 125),Z4026⟩,⟨Z1016,Z2025,Z3433,Z4136⟩⟩,⟨⟨Z187,(R (R Z1367 u11 11) u59 59),Z2445,Z3830⟩,⟨Z622,Z1571,Z2803,Z3963⟩,⟨Z814,Z1797,Z3269,Z4045⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R (R u42 (R (R Z2140 u10 10) u41 41) 42) u44 44) u58 58),Z3505,(R Z4152 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1166 85),(R u101 Z2317 101),Z3614⟩,⟨(R u65 Z434 65),Z1437,(R u122 Z2584 122),Z3891⟩,⟨Z723,Z1606,Z2888,Z3987⟩,⟨Z901,(R u101 Z1892 101),Z3300,Z4071⟩⟩,⟨⟨(R u1 Z100 1),Z1217,(R Z2380 u106 106),Z3670⟩,⟨(R Z561 u107 107),Z1512,(R u52 Z2653 52),Z3924⟩,⟨Z779,Z1653,Z3052,Z4011⟩,⟨Z970,(R u37 Z1962 37),Z3327,Z4105⟩⟩,⟨⟨Z174,(R u57 Z1251 57),Z2416,Z3752⟩,⟨Z602,Z1553,(R u37 (R u21 Z2716 21) 37),Z3944⟩,⟨Z796,Z1750,Z3221,Z4030⟩,⟨(R Z1038 u116 116),Z2042,Z3439,Z4140⟩⟩,⟨⟨Z262,Z1384,(R Z2460 u44 44),Z3854⟩,⟨Z647,Z1583,Z2814,Z3969⟩,⟨Z819,Z1818,Z3273,Z4049⟩,⟨(R u85 Z1103 85),(R (R u43 (R (R Z2192 u11 11) u41 41) 43) u44 44),Z3521,Z4156⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1170 85),(R u42 Z2336 42),Z3619⟩,⟨Z496,Z1444,(R u52 Z2604 52),Z3903⟩,⟨(R Z749 u11 11),Z1622,(R Z2907 u116 116),Z3994⟩,⟨Z922,(R u101 Z1901 101),Z3304,Z4076⟩⟩,⟨⟨(R u65 Z117 65),Z1223,(R u43 Z2387 43),Z3712⟩,⟨Z565,Z1529,(R u52 Z2657 52),Z3931⟩,⟨Z783,Z1657,(R u57 Z3117 57),Z4015⟩,⟨Z982,(R u101 Z1987 101),Z3337,Z4109⟩⟩,⟨⟨Z179,(R (R Z1313 u10 10) u58 58),Z2428,Z3762⟩,⟨Z612,Z1559,(R u101 (R u85 Z2742 85) 101),Z3953⟩,⟨Z806,(R Z1763 u106 106),(R Z3237 u59 59),Z4034⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2049,Z3458,Z4144⟩⟩,⟨⟨Z300,(R (R Z1391 u89 89) u123 123),Z2481,Z3861⟩,⟨Z660,Z1587,Z2838,Z3975⟩,⟨Z823,(R u52 Z1828 52),Z3283,Z4056⟩,⟨(R u85 Z1108 85),Z2266,Z3540,Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1197,(R Z2353 u62 62),Z3637⟩,⟨Z539,(R u21 Z1461 21),(R (R Z2643 u113 113) u116 116),Z3914⟩,⟨Z763,Z1630,(R u57 Z2925 57),Z4002⟩,⟨Z930,(R u101 Z1932 101),Z3308,Z4086⟩⟩,⟨⟨(R u65 Z130 65),Z1228,(R u43 Z2394 43),Z3718⟩,⟨(R (R (R Z590 u11 11) u28 28) u44 44),Z1538,(R u52 Z2661 52),Z3935⟩,⟨Z788,Z1712,(R u122 Z3201 122),Z4019⟩,⟨Z989,Z2009,Z3359,Z4113⟩⟩,⟨⟨Z183,(R (R Z1363 u28 28) u59 59),(R Z2434 u107 107),Z3794⟩,⟨Z616,Z1565,Z2793,Z3958⟩,⟨Z810,(R u43 Z1774 43),(R (R Z3260 u123 123) u125 125),Z4041⟩,⟨(R u85 Z1064 85),Z2056,Z3491,Z4148⟩⟩,⟨⟨Z335,Z1427,Z2485,Z3868⟩,⟨Z671,Z1592,Z2849,(R Z3979 u62 62)⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1865 u116 116),Z3292,Z4060⟩,⟨Z1129,(R (R Z2270 u106 106) u107 107),Z3569,Z4164⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
