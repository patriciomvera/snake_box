import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1465863 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 828759099802157192) (lf 12544308438262509879316) (lf 2072701)) (node (lf 112710479126669) (lf 846777897163571348) (lf 68725987057755) (lf 3211543)) (node (lf 10256524826167014998022) (lf 17114325167) (lf 123709622460577) (lf 3473751)) (node (lf 8191210140627843104918) (lf 6241787981) (lf 1974385) (lf 139648178307096))) (node (node (lf 13221798021) (lf 15906218149) (lf 52232641372183) (lf 139104127525053)) (node (lf 82814444134824463330082835) (lf 104465954029718) (lf 123709890928797) (lf 3408169)) (node (lf 18143619768341) (lf 125908377215173) (lf 15369535652) (lf 3457381)) (node (lf 88521357631633) (lf 6375989319) (lf 1153054011731837104) (lf 117658348077086))) (node (node (lf 1122313) (lf 62125695688745) (lf 999917878962077846) (lf 140204578824383)) (node (lf 46731190542357) (lf 12819325107) (lf 53332690001951) (lf 3522869)) (node (lf 7969822190145161576584) (lf 118210990497927) (lf 62129722662957) (lf 3449251)) (node (lf 99517145063557) (lf 62128917192783) (lf 811059) (lf 1736788))) (node (node (lf 110512261111943) (lf 12550840499) (lf 1794139) (lf 3162371)) (node (lf 99516071190661) (lf 103915996946589) (lf 9371954918371161194702) (lf 3539273)) (node (lf 103914386186381) (lf 110514274869385) (lf 139104127393965) (lf 3539327)) (node (lf 1384615) (lf 1728595) (lf 2097336) (lf 138552693194836)))) (node (node (node (lf 9798992004) (lf 1532079) (lf 121510599237843) (lf 14020088513050675347516)) (node (lf 918828892453707908) (lf 12819308723) (lf 68725987057749) (lf 3473689)) (node (lf 10671562903) (lf 46734412161093) (lf 9445746397715736690848) (lf 3277149)) (node (lf 1318945) (lf 14027432133) (lf 13577312605488510992464) (lf 1277980))) (node (node (lf 4764803079) (lf 3288719399) (lf 12618104419007622332438) (lf 1139548160517701820)) (node (lf 10403111059) (lf 12416524441) (lf 139103053717709) (lf 3522857)) (node (lf 10330320810210796666888) (lf 125907840311429) (lf 1949894) (lf 3162479)) (node (lf 88521223381137) (lf 100949364644900102929432590) (lf 974965) (lf 1376296))) (node (node (lf 22541666164741) (lf 97318524493969) (lf 15101272279) (lf 1153061709118423230)) (node (lf 29139004465157) (lf 9224227824150620029082) (lf 69825364418639) (lf 3350935)) (node (lf 50029725442067) (lf 963883583378350214) (lf 68726792429613) (lf 3391869)) (node (lf 125905692565637) (lf 62128917192777) (lf 2056371) (lf 1966192))) (node (node (lf 92919001325701) (lf 12550824083) (lf 104576584825608357357961242) (lf 3252619)) (node (lf 117110136283269) (lf 851282596235411612) (lf 53332555735073) (lf 3293515)) (node (lf 8117414157133615939732) (lf 119310502109321) (lf 69826572574799) (lf 1179664)) (node (lf 1384489) (lf 6107619411) (lf 8523849851) (lf 138552827412566)))) (node (node (node (lf 10000343173) (lf 4094009381) (lf 121510599237781) (lf 14020088509751603462204)) (node (lf 927837191354310790) (lf 12416508055) (lf 68725718556749) (lf 3375389)) (node (lf 10671546515) (lf 55530236715013) (lf 59930162274341) (lf 3408225)) (node (lf 53328528793625) (lf 15906480325) (lf 13577312604388730732592) (lf 125354795368476))) (node (node (lf 10134560903) (lf 16040468655) (lf 119311441748119) (lf 14093884496544902398014)) (node (lf 7748434236364146507923) (lf 12416622745) (lf 9298167940976811344076) (lf 3309867)) (node (lf 1261025489527668744) (lf 1026932878649892996) (lf 15973531814) (lf 3342703)) (node (lf 1351717) (lf 14966972615) (lf 1007735) (lf 125355600674856))) (node (node (lf 40133852274697) (lf 132503030833321) (lf 15101272277) (lf 141304359002353)) (node (lf 99516071190675) (lf 68723570810925) (lf 140202833862875) (lf 3227975)) (node (lf 120407194837147) (lf 44535120453641) (lf 132507057823949) (lf 3506557)) (node (lf 1026915284316102788) (lf 132505178595529) (lf 8389566549) (lf 117661166649416))) (node (node (lf 110512261177481) (lf 11363716799950764785700) (lf 14832853147) (lf 3416479)) (node (lf 7822230218758660702340) (lf 1135011022027194524) (lf 1585320401457250336) (lf 3391829)) (node (lf 1302559) (lf 972891882211819656) (lf 17114734831) (lf 131951059927056)) (node (lf 10920940892388331929608) (lf 14295916691) (lf 8523833403) (lf 138554572243056)))) (node (node (node (lf 11074117765) (lf 11879686285) (lf 972894631594852500) (lf 139105067180253)) (node (lf 7674638256168252850316) (lf 12819161239) (lf 123709890977949) (lf 3227943)) (node (lf 14429708439) (lf 11953940565911115702276) (lf 107598678076773038304034852) (lf 3514795)) (node (lf 53328528777233) (lf 15906480269) (lf 141303419363537) (lf 92369580261406))) (node (node (lf 11208417415) (lf 16040583343) (lf 118211661586583) (lf 141304358985919)) (node (lf 46730922074131) (lf 4094124059) (lf 53332690034775) (lf 3391797)) (node (lf 6789122479188201341064) (lf 47833655336967) (lf 62129453998121) (lf 3482023)) (node (lf 55528088969221) (lf 16040714383) (lf 1007715) (lf 109963242962996))) (node (node (lf 92918464454791) (lf 1466419) (lf 15101272265) (lf 17249050865)) (node (lf 117110136283283) (lf 11658900734477227884572) (lf 122610245099679) (lf 3408201)) (node (lf 1286173) (lf 12101532530700077023240) (lf 132507057627309) (lf 3408255)) (node (lf 11745435815) (lf 132506252353741) (lf 7852433461) (lf 139651399532616))) (node (node (lf 7379454317793297612932) (lf 11363716799950764670996) (lf 16846119067) (lf 3547567)) (node (lf 47830836387863) (lf 1432179320012783646) (lf 123710025179297) (lf 3539285)) (node (lf 87421577519247) (lf 1794253) (lf 17114718415) (lf 109961363914776)) (node (lf 6789194545579406164104) (lf 981902380739747986) (lf 17114816731) (lf 6789194545579406164104))))) (node (node (node (node (lf 1106053) (lf 163831125229612) (lf 12544308434414017740820) (lf 68727731888189)) (node (lf 95118293049477) (lf 828761849185206420) (lf 53332555816989) (lf 3375385)) (node (lf 87421443301523) (lf 17114325151) (lf 141302345441441) (lf 3490135)) (node (lf 8191210140627843104910) (lf 5436448781) (lf 62129856946257) (lf 86871887822876))) (node (node (lf 7231862348606289805445) (lf 15906349229) (lf 12618104422856248672326) (lf 1153060609606910172)) (node (lf 10134659219) (lf 104465551376534) (lf 139103322218701) (lf 3424553)) (node (lf 13745439023113) (lf 117111478853765) (lf 129757741613220) (lf 3539301)) (node (lf 123705863954589) (lf 7449731143) (lf 1085498367919390896) (lf 125354929586206))) (node (node (lf 22541666164743) (lf 62125695672361) (lf 999917328870719638) (lf 140203773386943)) (node (lf 29138736029701) (lf 16845889723) (lf 69825498701903) (lf 3178813)) (node (lf 7969822190145161560200) (lf 13490512007) (lf 68727060930605) (lf 3187075)) (node (lf 125906229469349) (lf 62127843418185) (lf 679987) (lf 1753174))) (node (node (lf 84122371432581) (lf 12148170899) (lf 6376104027) (lf 3187075)) (node (lf 99516339626117) (lf 139100905971885) (lf 8265145767599913156766) (lf 3195211)) (node (lf 121506572181645) (lf 119311039013063) (lf 1080994217999302828) (lf 83572547584016)) (node (lf 11342766215) (lf 5839167571) (lf 17181638840) (lf 123159664394326)))) (node (node (node (lf 1089541) (lf 12483674284) (lf 119311307530437) (lf 14020088513050675216444)) (node (lf 87420906365063) (lf 12416606375) (lf 53332555767837) (lf 3490073)) (node (lf 118208171548823) (lf 55530505183301) (lf 9445746396616225063072) (lf 3211615)) (node (lf 18144022470681) (lf 14832771277) (lf 13577312605488510992432) (lf 109961632350236))) (node (node (lf 2617434119) (lf 7449600047) (lf 12618104422856248573974) (lf 1153060608667254972)) (node (lf 12013723795) (lf 1515689) (lf 121510330736797) (lf 3162411)) (node (lf 1261025489527685140) (lf 125908377182341) (lf 1949862) (lf 3211631)) (node (lf 123705863938201) (lf 14027448519) (lf 1007733) (lf 109962437656616))) (node (node (lf 40133852209157) (lf 132503030849705) (lf 123709622509721) (lf 1153061708313116862)) (node (lf 46732801187861) (lf 1548349) (lf 69825364418591) (lf 3547567)) (node (lf 10404369013426501156891) (lf 1646665) (lf 13429734148748914294828) (lf 3416479)) (node (lf 125906229436549) (lf 53331750363153) (lf 1728691) (lf 2064508))) (node (node (lf 110511187370117) (lf 1482805) (lf 14967087323) (lf 3293443)) (node (lf 6641530511650192507012) (lf 1135011022429913260) (lf 1585320401457348688) (lf 3342667)) (node (lf 8117414157133615939724) (lf 972891882211819716) (lf 69826572574767) (lf 109960827043856)) (node (lf 57727112224777) (lf 5839151123) (lf 8389615707) (lf 131956697071716)))) (node (node (node (lf 11074084997) (lf 7315365933) (lf 119311307415701) (lf 141304224768237)) (node (lf 6493974569610265067656) (lf 12819259559) (lf 68725718556701) (lf 3522845)) (node (lf 118208171532435) (lf 55531042086981) (lf 107598678076773038304280644) (lf 3440993)) (node (lf 53328528793617) (lf 13758931085) (lf 141303419363565) (lf 131951865233436))) (node (node (lf 11208302727) (lf 12819226791) (lf 122610110881991) (lf 14093884496544365527102)) (node (lf 1220629) (lf 12416524441) (lf 8265136760400524181660) (lf 3326251)) (node (lf 119307817394327) (lf 1026937276964839556) (lf 62129454227529) (lf 3375473)) (node (lf 29140078370853) (lf 16040714439) (lf 974947) (lf 131952670539816))) (node (node (lf 40134926016521) (lf 132503030833297) (lf 123709622493337) (lf 141304359002337)) (node (lf 117108257235091) (lf 68723570810909) (lf 123710025162911) (lf 3293511)) (node (lf 102814874558611) (lf 12101532530700077023300) (lf 132507057823917) (lf 3539325)) (node (lf 1026919682631049348) (lf 114912858284177) (lf 8389566517) (lf 125357748158536))) (node (node (lf 110512261243017) (lf 11363716799950764785684) (lf 16846151899) (lf 3449251)) (node (lf 7822230220957885309060) (lf 1564735) (lf 1585320401323032608) (lf 3424597)) (node (lf 88521357582479) (lf 972891882211803272) (lf 16175194319) (lf 85772107743256)) (node (lf 10920940892388331913224) (lf 14698602707) (lf 17114833147) (lf 139654083887216)))) (node (node (node (lf 13221601413) (lf 15906250925) (lf 990909030104334484) (lf 139105067180221)) (node (lf 7674638256168252850312) (lf 104465954128038) (lf 139103053766869) (lf 3309863)) (node (lf 14429642887) (lf 117111747322053) (lf 130307497435301) (lf 3539297)) (node (lf 53328528744465) (lf 1695823) (lf 141303419363505) (lf 1294366))) (node (node (lf 13355901063) (lf 16040452239) (lf 999917878962176198) (lf 141304358887647)) (node (lf 46732801122323) (lf 12819341499) (lf 69825498701915) (lf 3424565)) (node (lf 7969714099905612644488) (lf 1468216364308684806) (lf 1941613) (lf 3539313)) (node (lf 55528894275589) (lf 1712209) (lf 1007699) (lf 117659824472116))) (node (node (lf 110510650499207) (lf 3959857203) (lf 15101272217) (lf 17249050849)) (node (lf 86321931657349) (lf 103916399665309) (lf 140202699612319) (lf 3424585)) (node (lf 85837127663781805736280084) (lf 12101532530700077006856) (lf 139104127590605) (lf 3441023)) (node (lf 96218610196615) (lf 123709085524113) (lf 8523800663) (lf 117661971955796))) (node (node (lf 9887797121270329483268) (lf 103916265447589) (lf 9224371956933029675162) (lf 3383707)) (node (lf 47830433718279) (lf 12819325087) (lf 123709890961617) (lf 3359063)) (node (lf 122608365592731) (lf 1794255) (lf 17114718383) (lf 116558433779736)) (node (lf 828759099802173604) (lf 1744981) (lf 17114816699) (lf 828759099802173604))))) (node (node (node (node (lf 1204357) (lf 1433773) (lf 102762974726246480931749908) (lf 68726792364093)) (node (lf 112711552966797) (lf 846776247694688404) (lf 68725718605909) (lf 3408153)) (node (lf 10268893331) (lf 1144019321196232862) (lf 8302034753247350751392) (lf 3539287)) (node (lf 8191210140627843072142) (lf 6241755205) (lf 62129856946225) (lf 92369446043676))) (node (node (lf 1105927) (lf 15906218125) (lf 12617996332616565440534) (lf 1153060609606910140)) (node (lf 12013707411) (lf 12416622745) (lf 123709890863261) (lf 3457321)) (node (lf 18143619768329) (lf 125907571875973) (lf 129757741613220) (lf 3178861)) (node (lf 88521357598865) (lf 5302181903) (lf 1153054011731607728) (lf 131951999451166))) (node (node (lf 40133852209159) (lf 62125695639569) (lf 119311441764553) (lf 1153061709118554334)) (node (lf 46730922074117) (lf 12550824091) (lf 69825498701855) (lf 3244349)) (node (lf 1269787) (lf 14430101703) (lf 62129722466349) (lf 3219847)) (node (lf 125905424130181) (lf 62128917192781) (lf 111830139851395718072385586) (lf 1835104))) (node (node (lf 92918464454789) (lf 1532083) (lf 6241869907) (lf 3195139)) (node (lf 117108525670533) (lf 139100905971869) (lf 1843297) (lf 3244363)) (node (lf 6936696433977169445004) (lf 119310502125705) (lf 1135039063399170220) (lf 85771570872336)) (node (lf 1433767) (lf 6107603027) (lf 1769656) (lf 125358687682646)))) (node (node (node (lf 4630585349) (lf 1417261) (lf 117112149942421) (lf 14020088513050138345532)) (node (lf 96217938927759) (lf 12416606359) (lf 68725987057741) (lf 3522841)) (node (lf 10268893319) (lf 55531042054213) (lf 1876069) (lf 3318163)) (node (lf 53328528793629) (lf 15906513101) (lf 111225344864161882050265136) (lf 116558702215196))) (node (node (lf 4764917767) (lf 11879702695) (lf 122610110882003) (lf 2089087)) (node (lf 14161207443) (lf 1515673) (lf 139103053717661) (lf 3195179)) (node (lf 1261021641035644936) (lf 1026937276964864197) (lf 1622182) (lf 3244399)) (node (lf 123705863938193) (lf 14966989007) (lf 958547) (lf 116559507521576))) (node (node (lf 40134925950981) (lf 132503030849681) (lf 14564384969) (lf 1148555359906676926)) (node (lf 46732801122309) (lf 68723570860085) (lf 105785658223678075989245982) (lf 3178821)) (node (lf 87421711769747) (lf 44535120453701) (lf 13429788193594314162220) (lf 3441021)) (node (lf 810742502202318980) (lf 62127843385361) (lf 16778936498) (lf 2080894))) (node (node (lf 110512261111941) (lf 33538661834789) (lf 14832853203) (lf 3326211)) (node (lf 7822122132367603810436) (lf 1135011022429913244) (lf 12986944728738600452128) (lf 3359055)) (node (lf 8117414155484147122316) (lf 936859236700815496) (lf 1648379043718479918) (lf 116557896908816)) (node (lf 10920688686960707141640) (lf 14430150867) (lf 8389615675) (lf 138553766936676)))) (node (node (node (lf 13221568645) (lf 11879686309) (lf 990910679573217476) (lf 141304224768221)) (node (lf 7674566190327676371080) (lf 12819259543) (lf 105181121517887267174711324) (lf 3326241)) (node (lf 14429642899) (lf 55531042021381) (lf 107598678076773038304280612) (lf 3473761)) (node (lf 18143888220177) (lf 15906611405) (lf 132507192107217) (lf 138548935098396))) (node (node (lf 13355786375) (lf 11745419407) (lf 119311441649815) (lf 14093884494345342271550)) (node (lf 15944596496403) (lf 1531963) (lf 9298154428528259072156) (lf 3178801)) (node (lf 119307817394325) (lf 1630279) (lf 62129454227497) (lf 3441009)) (node (lf 29139809902597) (lf 13893165199) (lf 974931) (lf 138549740404776))) (node (node (lf 40134926082057) (lf 132503030800529) (lf 14564368585) (lf 17249067249)) (node (lf 99516339626131) (lf 68723570745373) (lf 123710025097375) (lf 3342663)) (node (lf 981886983818403986) (lf 12101424440460528091144) (lf 139104396091597) (lf 3359103)) (node (lf 1368103) (lf 123709085573265) (lf 7852564565) (lf 131954818023496))) (node (node (lf 6198790635083801870468) (lf 11363716796102272647188) (lf 14967070875) (lf 3482023)) (node (lf 1237015) (lf 69823216705567) (lf 123710025212121) (lf 3473749)) (node (lf 122606352326799) (lf 181425459019852) (lf 16175194287) (lf 98966247473176)) (node (lf 101716168335525) (lf 14430134419) (lf 16980599003) (lf 139654889193596)))) (node (node (node (lf 11074183301) (lf 12684992677) (lf 990910679573102740) (lf 139105067049149)) (node (lf 7674638256168252833928) (lf 104465954128022) (lf 121510733455517) (lf 3326247)) (node (lf 7895918115861830975622) (lf 125907840344261) (lf 15839568068) (lf 3391845)) (node (lf 10625473221738958618640) (lf 5436465223) (lf 141303419347121) (lf 109961766567966))) (node (node (lf 13356032135) (lf 8781505959783715618958) (lf 999917878962176150) (lf 141304358887615)) (node (lf 15944596496389) (lf 12685107355) (lf 53332690001999) (lf 3473717)) (node (lf 7969822190145161576596) (lf 13893181639) (lf 68727060930661) (lf 3359091)) (node (lf 99517413531813) (lf 53331750412361) (lf 1007667) (lf 131953475846196))) (node (node (lf 92919001325703) (lf 3557187603) (lf 14564270233) (lf 17248952545)) (node (lf 99516339658901) (lf 139100906021045) (lf 122609976598687) (lf 3457353)) (node (lf 85837127663781805736230924) (lf 114912455614661) (lf 139104127590573) (lf 3473791)) (node (lf 11745435815) (lf 132505178546321) (lf 17248755897) (lf 125358553464916))) (node (node (lf 86321394720901) (lf 101716973625493) (lf 1810525) (lf 3244301)) (node (lf 47830836371475) (lf 17114325179) (lf 141302345474265) (lf 3408215)) (node (lf 7010483411371519295630) (lf 14631420108) (lf 16040714415) (lf 117657945423896)) (node (lf 828755251310133384) (lf 12544308438262509879364) (lf 16846119099) (lf 828755251310133384))))) (node (node (node (node (lf 1204359) (lf 1532077) (lf 12544308438262509764628) (lf 14020088513050675347548)) (node (lf 918828891648401540) (lf 846777897163456660) (lf 53332555767885) (lf 3424537)) (node (lf 87421443301511) (lf 1613893) (lf 9445746397716005126304) (lf 3359067)) (node (lf 8191210140077751713934) (lf 7315497029) (lf 62129722499121) (lf 98966515908636))) (node (node (lf 1543577607) (lf 1433647) (lf 12618104422856248672278) (lf 1153060609606779068)) (node (lf 14161191059) (lf 1515701) (lf 139103322218653) (lf 3506473)) (node (lf 18143619751945) (lf 125908377247941) (lf 16040648871) (lf 3342701)) (node (lf 123705863954585) (lf 7449731087) (lf 1153054011597390000) (lf 98967321215016))) (node (node (lf 40134925950983) (lf 11216124826914795126800) (lf 14564384981) (lf 1153061709118554302)) (node (lf 46732801155093) (lf 16845856923) (lf 69825364451415) (lf 3211583)) (node (lf 50029859676187) (lf 14430036103) (lf 68726792429645) (lf 3375485)) (node (lf 125906229502117) (lf 53331750395921) (lf 2056403) (lf 1867876))) (node (node (lf 110510650499205) (lf 1466515) (lf 6376087635) (lf 3227907)) (node (lf 117110136348821) (lf 139100905906333) (lf 53332690051105) (lf 3260747)) (node (lf 8117288054694580748428) (lf 119311039013061) (lf 1957999) (lf 92368640737296)) (node (lf 1368199) (lf 5704933395) (lf 2056315) (lf 131955757547606)))) (node (node (node (lf 9463472261) (lf 4094042157) (lf 121510599237829) (lf 114852565098911132447113276)) (node (lf 113810124972175) (lf 12819308711) (lf 68725987057693) (lf 3162395)) (node (lf 14429659287) (lf 46734143692805) (lf 59930162520101) (lf 3375457)) (node (lf 18144022437905) (lf 14832738501) (lf 13577312605488242360368) (lf 117658213859356))) (node (node (lf 4765048839) (lf 12819243183) (lf 119311441748167) (lf 14093884496544902529118)) (node (lf 14161240211) (lf 12416622761) (lf 139103053652125) (lf 3244331)) (node (lf 1261025489527685128) (lf 954875284611965060) (lf 15973531814) (lf 3285391)) (node (lf 1008894837687255184) (lf 16040730831) (lf 958515) (lf 117659019165736))) (node (node (lf 22541666230281) (lf 97318390276241) (lf 14564384921) (lf 17249067261)) (node (lf 86321931657363) (lf 68723570860061) (lf 123710025195735) (lf 3227973)) (node (lf 102815008792731) (lf 40136939708425) (lf 139104396091621) (lf 3473789)) (node (lf 1026919682631073957) (lf 62128917192721) (lf 8389566565) (lf 116561655005256))) (node (node (lf 110511187435657) (lf 11363464594523139899412) (lf 16846135515) (lf 3350935)) (node (lf 7822230220957885309074) (lf 1135011022429847708) (lf 1585320401457348640) (lf 3375445)) (node (lf 8117414157133615890572) (lf 972888033719779464) (lf 1648386740299874350) (lf 125353990062096)) (node (lf 10920940888539839889416) (lf 14698586323) (lf 8523833435) (lf 139653278580836)))) (node (node (node (lf 10000375941) (lf 12685025453) (lf 990910679573217428) (lf 141304224768189)) (node (lf 7674638247921714299016) (lf 12013854871) (lf 139103322218715) (lf 3211559)) (node (lf 10671546503) (lf 11953940561512800755716) (lf 107598678058756990325784612) (lf 3490145)) (node (lf 53328528777241) (lf 14832738445) (lf 132507192107185) (lf 139648446742556))) (node (node (lf 13355835527) (lf 16040452263) (lf 122609976631495) (lf 141304358985967)) (node (lf 29138736029715) (lf 4228358203) (lf 1826911) (lf 3375413)) (node (lf 119307817394313) (lf 47834058006599) (lf 57731139051561) (lf 3457393)) (node (lf 55528894308389) (lf 16040845519) (lf 974899) (lf 1474612))) (node (node (lf 84122371432583) (lf 1080961229026328744) (lf 14564368537) (lf 17249067233)) (node (lf 117108525670547) (lf 11658617006051033448476) (lf 140202833862815) (lf 3375433)) (node (lf 981886983952621714) (lf 12101532526851584983048) (lf 139104396091565) (lf 3383707)) (node (lf 161631296610310) (lf 114912724066449) (lf 7852564533) (lf 138551887888456))) (node (node (lf 7379382255801213173892) (lf 93091568025196665124454420) (lf 14698569883) (lf 3514795)) (node (lf 47830433718291) (lf 69823216607263) (lf 123710025179345) (lf 3490133)) (node (lf 122608365609119) (lf 1695949) (lf 132507191861423) (lf 1245208)) (node (lf 101716705222821) (lf 14698569875) (lf 16980598971) (lf 101716705222821)))) (node (node (node (lf 13221666949) (lf 11611185293) (lf 1761367) (lf 141304224653533)) (node (lf 1543675923) (lf 101167016493206) (lf 139103053766813) (lf 3375401)) (node (lf 1253401) (lf 112713432342661) (lf 15839568036) (lf 3424613)) (node (lf 88521357631641) (lf 7449747535) (lf 1153054011731837136) (lf 116558836432926))) (node (node (lf 7305658333200028598407) (lf 1450033) (lf 972895731106496662) (lf 140204578824415)) (node (lf 29139004497941) (lf 16845873339) (lf 69825498701911) (lf 3506485)) (node (lf 7969822186296669536392) (lf 14430052551) (lf 62129722662989) (lf 3252619)) (node (lf 125905692598437) (lf 62127843434569) (lf 811091) (lf 1638472))) (node (node (lf 110511187370119) (lf 1482931) (lf 8265118743802991411352) (lf 1157564759124345056)) (node (lf 117108525703317) (lf 139100906021021) (lf 140202699514015) (lf 3490121)) (node (lf 121506840682651) (lf 119310502125765) (lf 130307497500845) (lf 3506559)) (node (lf 11342766215) (lf 8855446076609906966728) (lf 2097368) (lf 131955623329876))) (node (node (lf 95118293082253) (lf 846777897163571364) (lf 53332555817045) (lf 3522835)) (node (lf 47830836371463) (lf 12819226783) (lf 123709890961569) (lf 3424599)) (node (lf 8191075032088930599054) (lf 1679437) (lf 1144046262788145326) (lf 125354526933016)) (node (lf 828759099802173576) (lf 12544200348022960848916) (lf 1144052860663316666) (lf 828759099802173576))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a1e34387410e25 0x97c14e47f789de 0x38c0e082868ff3 0x1ff62f486308ff7) (w 0x5923ffc3e3084d 0xff2400c21d043e 0x1d3437a86070b76 0x1c7c39086730cea)) (q (w 0x14f418685330a32 0x16d42dd86309007 0x17c0358008900b 0x1ae3a5871c80bf) (w 0x109621585b50849 0x4bc341867b0df6 0x1092403c4c10857 0x1d5c37d48098982))) (q (q (w 0x1d22406c6d71017 0x2046388880f8e96 0x1234409c4ef0c0e 0x12400045478a8e) (w 0xaf40ab48158086 0x1a0a40bc16702de 0x170c21348199016 0x35c004481b8b6e)) (q (w 0x207620a8417003e 0x207e31185c7082d 0x22410c3e30801 0x1d52411c0d101c2) (w 0x2fc13948258eae 0x99c1328154904f 0x202607c880882ab 0x1f12414c2b30f51)))) (q (q (q (w 0x20b63e5882b8cb6 0x20be3df84550f81 0x1bec418c7570ddd 0x20d632787ca9067) (w 0x1d1437148378f9a 0x20ee3ab870e9073 0x1cf42e2483d8eaa 0x193c2ef45c58cf6)) (q (w 0x20fe3a086ba8e7b 0xa72420c3030541 0x1d2c37848438606 0x1bea423c711108b) (w 0x784296483b9076 0x212e19f852c9093 0x1f3238bc7190e2d 0xcfc21f48439086))) (q (q (w 0x20a64148776909b 0x18ba427c7410de5 0x214e21188518b76 0x1052361c7430d85) (w 0x17cc31248558636 0x406340810090af 0x1e2a340c1bd0415 0xc6c20e485988ba)) (q (w 0x21760cf817e90b7 0x9be13c85af04dd 0x18aa13cc7570e65 0x1c3437445af8a9e) (w 0x217e10183750d62 0x22430c2630501 0xe9c429486381b2 0x16b420343a5874a))))) (q (q (q (q (w 0x19bc35943a787fe 0x170428b43ff8406 0x214e17286268d67 0xdf2432c4ad082d) (w 0x82a433c49d0956 0x1d2c35c4869842a 0x12bc2aa862a90d7 0x21be38c86be90db)) (q (w 0x100c13a88718dee 0x1c8439c86f490e7 0x21de28b840310eb 0x2243cc84709e5) (w 0xb94140487b84ce 0x21fe17e820a90fb 0x9de13b85c30809 0x1bda202c879080d))) (q (q (w 0x176443948798e32 0x220e15785e09103 0x18aa442c1ab0f89 0x17bc31848878a76) (w 0x222e2e5829e9113 0x100a24fc49f06f9 0x1ac4101488d8b86 0x9e613c87548d63)) (q (w 0xa7a447c1e303fd 0x22460f0834310f6 0x2243ec25f10f9 0x1d32449c10d020a) (w 0xb4c3058273107e 0x20fe2e980bf091e 0x1d3244ac8671039 0x3a443148978e82)))) (q (q (q (w 0x226623785cc90c7 0x12ac18d80e50839 0xfbc1f8837d0012 0xcfc3e1489b912a) (w 0x216e255885a913b 0xdca069c0d30011 0x2244fc3bb0082 0x1a82450c0db019e)) (q (w 0x36c0a148a38e96 0x2296082889300be 0x50409e80cf00bd 0xe442b2405f914a) (w 0xec423a84e0914b 0x105a23ac18502fa 0x1482453c5cd0c2a 0xfbc1be48a98642))) (q (q (w 0x22b62fe85cc9157 0xfc420e80e50011 0x1792457c8950956 0x1ae413748b1854e) (w 0xdd441c872a9167 0xfb444a48b58ada 0x1bfa45bc03d0692 0x1d0436d48b98e82)) (q (w 0xd6445ec7131177 0x1912460c4f1117f 0x14c3b146458be6 0x230e39f86668ec7) (w 0x1592462c0010d5e 0x231e28e85210442 0x159410d82210401 0x232e171820a9193)))))) (q (q (q (q (q (w 0x233639a87410d45 0xa04465c2dd1195 0x446186e4919f 0x6840aa48c386ea) (w 0x55614e8185030e 0x17fa468c53b0c11 0x99c2e6829d0586 0x173431c829c91a7)) (q (w 0x1d2430548d584ce 0x204430548d78ce2 0x236e19588c691b3 0xa0a46ec73f0dc9) (w 0x12fc21148df84be 0x1b62471c5db11c3 0xd4c472c6f10e96 0x23a62ad851e91cf))) (q (q (w 0x9a4475c5f70b99 0xb7c173820a84d3 0x127e257849e85bf 0x19b2257c83d0c61) (w 0x98c058466d8cde 0x86c2ce88a48cdf 0x70c28f82010a42 0x16fc2894201855e)) (q (w 0x1bc438e83fd0b3b 0x87410548a58ce2 0x1fe4141828105f6 0x35400448ed84be) (w 0x23c613285cc91df 0x1c0a479c3070a39 0x35443047038e32 0x23d606a887c90c3)))) (q (q (q (w 0x21f247bc2650415 0x17d42e648f981c6 0x122c065840091f7 0x158410548fd8bb2) (w 0x189c2fa85f706fa 0x23fe24f82df0c56 0x145a408c81109e5 0x1efa480c1b70a6e)) (q (w 0x13ba481c7c7061a 0x10cc2ef4905908e 0x19cc3a68606920f 0x1da2484c4010de6) (w 0x15641be490b8136 0x24362d285a10756 0x14ec29e851d0f8d 0x31c410490f8c0e))) (q (q (w 0x19cc37987b70f86 0x12242e8890f0e9a 0x15662ac859e9223 0x1f2246cc8d909dd) (w 0xd7c1b189110ab2 0x177c105843308be 0x179c2fc85fb06fa 0xa9c32586470762)) (q (w 0xd8e1fd84e5051e 0x15662d2821b0b3d 0x2024488c83b09dd 0xd8c2f049138322) (w 0xd8e3bb852703ca 0x177a483c9070c95 0x245e3e08915888e 0xa3c32549198f86))))) (q (q (q (q (w 0x107c01e83490762 0x177a48cc5e11232 0x149c48c834b105e 0xb0616085cc9233) (w 0x246248dc28f0bc1 0x17ec105436386c6 0x1e6c0c484749233 0x1bec389880909e2)) (q (w 0x1b5c36d867b0ce6 0x14e41a48359076a 0x1ea422a83c900aa 0x139419a87c1105e) (w 0x11d43cd4809897e 0x247627281890322 0x1a42403c0f9100d 0xb4c0ad84231016))) (q (q (w 0x1e241f080bf091e 0x514163814f0b9a 0x2474403879b030e 0xeac1d885590416) (w 0x115402a8349076a 0x20bc3d487b70f92 0x20242ef83350f82 0xa3c148828b054e)) (q (w 0xf42ed84bf03ca 0x51629385df0f86 0x1f320adc7190dbd 0x1a320a2c1e1028a) (w 0x245c0a2468d8cf2 0x13c20a2c3630eee 0x5142f04691879e 0x202618683fc828b)))) (q (q (q (w 0x1d323c3c0c10f0d 0x181c1d38917909e 0x147c290853b060e 0xcfc3df491f8ba2) (w 0x182c2dd84009243 0x19cc33b874d0dee 0x2491c6bb0d7e 0x248a492c6690cce)) (q (w 0x1bcc20049238ba2 0x9cc3a685c30ce6 0x249e2e889230c16 0x24a61d388e506a9) (w 0x23821b1c3630f99 0xf8c2ed84011066 0xcd42e8889d1257 0x117c2ef489d8912))) (q (q (w 0xd8c44e83fb09ca 0x24b60a28777018e 0xe9c0f788a30de1 0x82a451c30d0a6e) (w 0xe342a9837d0bfa 0x1472497c5a50b42 0x5b41be8931872a 0x17f4010801d0032)) (q (w 0x85410581cd058e 0xa2c3c485cd125e 0x247c21781e50bc2 0x24be1a285270bbe) (w 0x1efa499c0550f7d 0x24cc49ac7c71146 0xb2c13581d5125e 0x12242f4892705a6))))))) (q (q (q (q (q (q (w 0x7840638363113a 0x24b649681450eee 0x1bc413a85c30801 0x14e43df492f8d72) (w 0x1a8449981d503de 0x24b43e4892f0ce2 0xd8c44e84890ba2 0x22760a28777018e)) (q (w 0x1f1a3fbc7f70261 0x22740d881b7123e 0x5143bb80c70912 0x167a0a2c3630bd2) (w 0x66c27943638776 0x7840a287a8913b 0x24b615387b6828b 0x60249bc53706ad))) (q (q (w 0x5144964939829e 0x13c09741458bc2 0x24b649685e09277 0x8449ec389065d) (w 0x22b249fc51f0b46 0x25061be88ad87e6 0x250e2a985510416 0x73249fc93f0a39)) (q (w 0x15449b49458042 0xffe1ff8730926f 0xa724a3c3870c0d 0x250a4a4c1e511ee) (w 0x154c0f289490526 0xcbc1bc88d29297 0x147428f80210012 0x253612f827e91a7)))) (q (q (q (w 0x252413282c30b99 0x1aa24a7c1e50416 0x22f41aa46a98cf2 0x98c004495189e6) (w 0x25560ee820a92a7 0x1f1c3df89010f51 0x101c37a86750e42 0x24062e887b7018e)) (q (w 0x1ef402a853906ad 0x31c36c87b90f4e 0x8843a4891f0ce2 0x14ec4a5894f0c0e) (w 0x24042f2843511a6 0xf419a83e10b7e 0xcfc2f4862d0c02 0x7842e883fb068a))) (q (q (w 0x10d421788d29297 0x143c3e348d38bca 0x1edc2e080c704ea 0x181c29d88d31202) (w 0x19cc33b874d0d7e 0x252c1fe86f30dee 0x17a43168601007a 0x7842e883fb067e)) (q (w 0xf2429c83588a1f 0x253a4a5c0551203 0x17941108435085e 0xc1c481851d0a42) (w 0x143e244833f0a1e 0x80a33cc6790d81 0x6dc45148c5918a 0x7843d487bf00aa))))) (q (q (q (q (w 0x1ddc0ea87b7018e 0x255e19f87c70912 0x250c0f6823f127d 0x1ea40f2828b00aa) (w 0x19c4350865f0f7e 0x247c0d881f5125e 0x18b430081d5018e 0x1edc2e883fb0bd2)) (q (w 0x149c272850f12ae 0xd1419f81450eee 0xe4419741ed8912 0x147c29080150a1f) (w 0x234a100c1c30402 0x237a469c03d054e 0xe9c05988df854e 0x19cc37983070a36))) (q (q (w 0x122429d86070e9a 0x253a49fc5e90ba2 0x241fa82a7022a 0x24fc29081c70396) (w 0x7b446981ed007a 0x180419f83fb0c5a 0x250e45e84f2927f 0x1541e4819b12a1)) (q (w 0x1efc3d487c90ed2 0x82c11a822d012e 0x173446985fb0caa 0xfd413183890726) (w 0x71c004832f00f2 0x147c18380210386 0x70e01e83350a3a 0x1f243b483c91139)))) (q (q (q (w 0x8d411680970f7e 0x15941058399071a 0x1c443e686550bf6 0x179c30387490ce2) (w 0x1e41fa82630b9a 0xf40e381cb0012 0x1f3211ac53b0c02 0x7c46f489d8caa)) (q (w 0x8d42908391065e 0x70e30081c30402 0x1482100c0c7125d 0xe9c0d88235860e) (w 0x80606386f10402 0x19c436c89010f91 0x174402a87b70402 0x248c13942018912))) (q (q (w 0x1ea410087be91a7 0x234a100c7cd0caa 0x78410049238ba2 0x1ddc19a893f0386) (w 0x12242e8833f07f6 0x239c20341c3828a 0x1fbc29983c9061a 0xd4a473c7d90fe6)) (q (w 0x1b743df85330792 0x1f2420386f50cea 0x7b444e87c71206 0x1ddc19a826b018e) (w 0x51424485d1067e 0x1abc10141ed8386 0x16c42da89088ceb 0x170c48446af8ba2)))))) (q (q (q (q (q (w 0x1eaa44ec5d10b7a 0x24dc3d4492f83c2 0x1bc433886d903c2 0x1f1c48187bf080e) (w 0x12242e8833f066a 0x1fae29b87ea880f 0x24de02a890106ae 0x1dda49fc6e506e9)) (q (w 0x237a203c1c3080e 0x16fc28b89518362 0x19c4378871d07fa 0x14dc02a83570db2) (w 0x12242e883350f52 0x1efc48187c70166 0xb8416d820a8e3b 0xa040e0895285b7))) (q (q (w 0xb6c3c44953850e 0x774157895312af 0x1ce439b4959807a 0x16444adc7150e6f) (w 0x22f41a9495d89e6 0xc3429984f312bf 0x256438e49618792 0x1edc06080b3067e)) (q (w 0x1ddc0e181ed080e 0xc3429983528387 0x1fb432787ee83db 0x193c32a87f0880f) (w 0x1fd432c87f28e3b 0x17dc478471d8e3a 0x16942ac822d0416 0x136c0a8847a8fdb)))) (q (q (q (w 0xfd4134447b8bf2 0x7140df80090416 0x1ae43a5868484d3 0x1fce010832e8fdf) (w 0x9ec4acc21d0399 0x84197838f0c56 0x1ac36c49638a3a 0x8740e749658a32)) (q (w 0x15449a41cf84f6 0x127c3c487a90182 0x258c0e7862b08fa 0x7d40d883fb03aa) (w 0x14dc4b28356839f 0x240c3d485d500aa 0x24d60fa81b10f8e 0xdf42fa828b0b99))) (q (q (w 0x73c29d89350ab6 0x10bc3df85e1066a 0x1ddc1a2833f0bbe 0x1b8435481ee839f) (w 0x258e49b8537126b 0x15429c89351201 0x24d63df87a90f92 0x1ae4378888d04e9)) (q (w 0x7d449a46b98bb2 0x1ddc19f81d5066a 0x7d60e786590362 0xa020d7c14d035d) (w 0x1d2c35c488d803a 0x1ae60f680c70db2 0x6c40ea83351269 0x1ddc19f81cf0cb2))))) (q (q (q (q (w 0x259e10e828092cb 0x1543e3830d12c5 0x98c475820a92c7 0x1ae43e341bd837a) (w 0x1efc1e487b71206 0x1f2413481bd0d73 0xcfc01e83350012 0x1f220dec1dd0362)) (q (w 0x6f40e081c50d72 0x7d42f2842f12ca 0xcd40d881cf0cb2 0x9d20dec777067e) (w 0x17320e7c5d9018e 0x1f1a0fac27f0c2e 0xf240f68355046a 0x1ce436e41ed8f7e))) (q (q (w 0x7b4134c689046b 0x31c3c341ed8262 0x1e1e13481308d73 0x13c2475c8e50805) (w 0xa9c4a64965917a 0x6c1ef809c92d3 0x1484474832f002a 0x6dc11f87690f8e)) (q (w 0x24d40f881890336 0xfec27280c703da 0x19dc35385390b02 0x1ea402a89010dbe) (w 0x10bc0fa41ed866a 0xa9c12f85e10bca 0xcfc0ea81ed0f6e 0x7840de8777068a)))) (q (q (q (w 0x154028876683db 0x1b7e15387f880a3 0x1efa4b5c55d0a3d 0x18aa0f6c33f03da) (w 0x1fb41c5890d042e 0x6dc4b145618ac2 0x1ecc3de890d8f8e 0xdf410588e90ac2)) (q (w 0xa2c2e685f50bee 0x75419a85dd054e 0x1ef412f81f48ac3 0x25ac3e38963036e) (w 0x178432c87b3129e 0x75419a843d0ac2 0x7d60f283450a4e 0x1ef41be88e91219))) (q (q (w 0x179432c82a70f66 0xcd41f9842f0bbe 0x184c28f890c885f 0xa2c3d987bd0b9a) (w 0x177c2f28659054e 0x10d40fa456183aa 0xcd421785610866 0x1e220fac34503aa)) (q (w 0x7d4490442f832e 0x1ddc0de81e103da 0x7b62de8630837b 0x20fac8450d09) (w 0x1f2a219c6630cc2 0x23ba0dec1c3037a 0xb6c4b48281003a 0x1a920e1c25f054e)))))))) (q (q (q (q (q (q (q (w 0x198634485618e72 0x2272331c19709dd 0x19540e787c90a7a 0x31c3e387cd036e) (w 0x19e40e746a58f52 0x29c05188d491df 0x25a4140801d0012 0x1b7a486c25f054e)) (q (w 0x244a490c0f505e6 0xc1c48749138982 0x108c1fe85b1121f 0x19c437d86f10e92) (w 0x13bc38787110cf6 0x258e1f184890ba2 0x1bc43a4890f07f9 0x7d409547498ba2))) (q (q (w 0x30407a890f8802 0x97c4218789032e 0x1edc3cd81c3054e 0xf424485d103ca) (w 0xcd4244891307c6 0xb5c36187289087 0x8ac1cf85830ada 0x1ff43178213056e)) (q (w 0x1d6c275860b0c0e 0x19ec339870f0e8e 0x238c06086fb0dfe 0x17a42ed84bf1256) (w 0x12242e883351086 0x136c32642d787c6 0xdf43cd87cd0bf2 0xc7419e85e5051e)))) (q (q (q (w 0x1a9428e820106be 0x9ac29383350a76 0x1732361c1e10912 0xdf4133872987ee) (w 0xc9419e831d0012 0xf419a82010a42 0x179c0d886a503c2 0x1b0c44e8607039e)) (q (w 0x19cc33b874d0d7e 0x10040f086f30dee 0xb5c13580c71256 0x174419a83e31226) (w 0x1f2c0a287c30912 0x70a100c777037a 0x14843e341c383ca 0x201a16bc1b1036e))) (q (q (w 0xbe440a86778322 0x1d1433486c70cce 0x15ac1ba86e30dca 0x96c31786310ad2) (w 0xb5c0e785bd04ba 0x17640638403060e 0x11fc3c481c30f6e 0x176c01e848b090e)) (q (w 0x19ec37786b7097e 0x1bfc339875b0df6 0x1ea419a83e311c6 0x31c49542f983c2) (w 0x1e240e187b70bb2 0x1c3c17c84ef032e 0x12fc47186fb0cf6 0x1f0c41b87c907c6))))) (q (q (q (q (w 0x6f4300803d066a 0xbe610086590eee 0x199e25f891111c5 0x238a334c5f30c8d) (w 0x16f431746a587c6 0x1f3414786688d87 0x23f43c446c78bc2 0x79415388ff0f6e)) (q (w 0x1a9437d867b0dde 0x1b1c2f087c307c6 0x117c19e83350a4e 0x6f410082f90bbe) (w 0xba20dec4e507f6 0x188c16f82bd0446 0x8062e684090c4e 0xba61e489651201))) (q (q (w 0xeac48e85a50f92 0x15425f8349076a 0x20bc3d487cd08aa 0x6f43bb83350f82) (w 0x19a4148841f0bbe 0x149c2f0803d051e 0x10260db893485f3 0x1ea43db87c708aa)) (q (w 0x8544b586c78f82 0x75419a858104ae 0xa9c2ef81bd0eee 0xbe617c85e103ca) (w 0x171c3cd8201030d 0xec448e87ed100e 0x1541a483b50756 0x20bc3d487c908aa)))) (q (q (q (w 0xa2c33482f90f82 0xcd41538291051e 0x6f43bb8527007a 0x107c0f285e10bbe) (w 0x6f43e0420183c2 0xbe422387c285f3 0x1472100c5df0402 0x248440246e5863a)) (q (w 0x1bec3aa88e3084a 0x12fc3e146f3897e 0x205624d837c8fdb 0x210e20c8417071e) (w 0x7c20a84a91029 0x10f442180a30012 0xf41a2844707da 0x10f23f6c4b70fda))) (q (q (w 0xa443e1881587da 0x184c47848438bca 0x147c205889d8416 0x24d40d882d712d6) (w 0x19643d487b70d8e 0x6f40ea833508aa 0x7843bb820105f2 0x15417448ff83ca)) (q (w 0x1f243d487bf123a 0xcd420f8349076a 0x1ea420487b685d3 0x1543c389368813) (w 0x14cc4af84f08f0f 0x10bc3c387b30792 0x105418383270f8e 0x185405988b706fa)))))) (q (q (q (q (q (w 0x1efc2e688a70bea 0x210c3e183b1086e 0x193c01e833505d2 0x80417c87ed0cb2) (w 0xa3c14881e10eee 0xba647f85e50516 0x17d430a885506f9 0x227c27844378b9a)) (q (w 0x107421780b30262 0x1c3c34184a9115e 0x1ece45584368f0f 0xc6c3d947878f0e) (w 0xf8421b47878f0e 0x1e1c33d86fb11c6 0xba419f833d0f86 0xcd447f85e50516))) (q (q (w 0x80417c87ed007a 0x80430088370eee 0xabc465895285d3 0x97c467443783ba) (w 0x22c42ee81e50f0f 0xbe4174803d10c6 0x11542f242018402 0x1ece1f8800885d3)) (q (w 0x14823f6c1e10f51 0x15409748438656 0x19ec341882f10ab 0x3d43e187cd0de6) (w 0xaec217864d0dbe 0xec40e1820b057e 0x87422384550692 0x97c46f85e50502)))) (q (q (q (w 0x218c3f681e5054e 0x1ddc293803d066a 0x1bce0de87c1037a 0x7ba1afc35f08bd) (w 0x1e22431c1b70a6e 0x115444d4895912a 0x182a44dc03d0692 0x1a3a44fc2730b7a)) (q (w 0x111c45b468f8e86 0x9ca44dc89b067e 0x16a62d4868b10de 0x4ba437c83b09e1) (w 0x1544a5826984d2 0x20fc2e18666914f 0x147241fc5e9091e 0x1f1c183894f0aa6))) (q (q (w 0x108c431835507c2 0x19cc37d86a30db6 0x13c438787130cf6 0xd560f087a903aa) (w 0x20c33dc2530131 0xbec0a6820b0012 0x6840aa817f82fe 0x3d41aa83cb0ed2)) (q (w 0xec4403842b0f36 0x1541bd83b50756 0x11542ee882f0692 0x6f43bb803d066a) (w 0x7843d481e505f2 0x176c27282010cbe 0x5563e187cd097e 0xf84278883b11c1))))) (q (q (q (q (w 0x57c3b4881d0796 0x1e6c23a81870342 0xa3c3df8055100e 0xed419e83b10522) (w 0x1e240aa889b0bca 0xf42728335107e 0x7843d482f90eee 0x1f0c3e684bf0bb6)) (q (w 0xf40bf891c82ab 0x6443cd842f0312 0x82a0afc19b0ed2 0x240a7807d0cf6) (w 0x57c14c81110306 0x226c1da83ab0762 0x66c217879b0ed2 0x197c0aa81890322))) (q (q (w 0x8043bb803d09ca 0x220aac1e505f2 0x2a43e382d70656 0x60c0c28409126a) (w 0xc0c1da833d0762 0x644217879b1136 0xf40ea83350312 0x1ea417c86f30eee)) (q (w 0x20bc2f240a983c2 0x57e07a8291114e 0x236c20588d50011 0xd2449a837705ae) (w 0xcd422a85dd0d8e 0x6ba0bfc6550f52 0x8940c38185012e 0x86c3cd800900f2)))) (q (q (q (w 0x246440388db0a3e 0x193402a87c70362 0xec43df8409126a 0xddc1da83ab067a) (w 0x6be3d484e5066a 0x19cc16b86bb04dd 0x182c1be874d0636 0xd562e985e70bf2)) (q (w 0xc6c33882d71165 0x136c277837d0e22 0x1e6c1aa864d096e 0x2fc24782d31226) (w 0x6bc44d83490f12 0x57c0bf85e5051e 0x55432a87c90152 0xf40ea83350f86))) (q (q (w 0x8040de87770a4e 0x1ea40f282f90de6 0x179c46b40a983c2 0xb4c09885cd0d0a) (w 0x10bc14580bf091e 0x226c2f2889500aa 0xd1422383ed0f7e 0x174c3d480a9067e)) (q (w 0x78417c8777007a 0x17fa054c2010f96 0x253c14e82070c72 0x17320aac5c90b8e) (w 0x2c20afc3f104ce 0x1eda0bfc0d7029a 0x1f2a054c6f30152 0x2a610080a9028a))))))) (q (q (q (q (q (q (w 0x174c3a886bf113d 0x6be15887b6828b 0x2a422b81bd8bca 0xbe60d780a88403) (w 0x10402981891215 0x1b5c387890109e2 0x12fc1e486fb0eae 0x1f0c3df87c90d4a)) (q (w 0x8b43e088370f52 0xcd432c84370f0e 0x113c1a483b50756 0xf441185e508ba) (w 0xbe43db87cb0152 0x6bc2f042018402 0x24020d7c0a90402 0x24aa100c6a5101a))) (q (q (w 0x1e5406583558916 0x12c43fa81690bb2 0x17ec16387e10fd2 0x102627285f7057e) (w 0x1f0c3df82010f91 0x19643e088370f52 0xd562ec83548403 0x10de156844f0bc9)) (q (w 0x1a9441b46398152 0xd4c36e87390e02 0x252338c30d0a6e 0xfe444e467380c6) (w 0x84002851f12d6 0x1732196c32d065e 0x994002867b87f2 0x184c2ae820b039a)))) (q (q (q (w 0xd52351c51d0a42 0x1f943c886bb8196 0xf2433846c7880e 0x19c63c288590f26) (w 0x32c245835511cd 0x1f621aac5d90ce2 0x11f4333871d12c2 0xd540cf815702da)) (q (w 0x1f1c1f181350312 0x14011821d0f86 0x8e1038135026e 0x20c36383550f85) (w 0x4cc4a780230107 0x1a8c32786590bca 0xab43e58377065a 0xfe413581e5066a))) (q (q (w 0x18e41a4837b000a 0xf405481af03c2 0x1024041820a8047 0x5c09c82970b9a) (w 0x55a041c2ad001e 0x994149829708ea 0x5940b786150b9a 0x4ce01e82df1142)) (q (w 0x4cc09ac3550d8d 0xfe401180830f86 0x17941da84e5000a 0xcb4351864f0cb2) (w 0xcd415687cb06ee 0x18e401e834906f6 0x9ac0f081e50152 0x54c1824023835e))))) (q (q (q (q (w 0x25842034083829a 0x624333871d0fb2 0x20c0b6816508fa 0xf8c09a82df1142) (w 0x193c32c803d066a 0x4e402082008267 0xc1410380870352 0x4cc450808310ba)) (q (w 0x99c14e87c3026a 0x1a8c01188930012 0x1f2c32c864f065a 0xdec1bb81e504d6) (w 0xd242f283b50762 0x6bc0f08639007a 0x1f0405482ad066a 0x8e05482ad0bc2))) (q (q (w 0x1792041c4570bc9 0x4ce156808788ba 0xab404180230152 0x251428e40238152) (w 0x4de32c85a4826b 0x234a0a9c3f110c9 0x55e2e982d30196 0x6be3a286ad0405)) (q (w 0x181a100c3ff0ad9 0xa4c33d432d8a7a 0x67c42e8475029a 0xb4c065892686ab) (w 0xed40aa83550f1e 0x11743d0834906f6 0xf415685e5089e 0xfec30080a909ca)))) (q (q (q (w 0x12fc0aac0230912 0xd5601185e9096e 0xb341cf822b0401 0x18bc3fe82130b06) (w 0x1d6c303860b09d6 0x1d5c3a087470e1e 0x176c35286fb0dfe 0xffe24485e90ba6)) (q (w 0xec4227845d0691 0xffc15681550bca 0x2a401e833506aa 0x1f020aac0230bd2) (w 0xd5605482ad0106 0x4243cf415582aa 0x10261568082880f 0xb142e645838152))) (q (q (w 0x12fc1ff42c5858e 0xb1c08487a0858f 0x101c15685e5089e 0x8c05483350b06) (w 0xacc043415582aa 0x150c1688608880f 0xcd41ff87c08a87 0x20c0aa84c50046)) (q (w 0x5563e180a9055a 0x5521ffc2ad0bc9 0x5563e680a9086e 0x51637b87190289) (w 0x4e22c1c8fd0196 0x240405980f50082 0x1bec36d8821084a 0x1d2c3ab87410de2)))))) (q (q (q (q (q (w 0x13ac388870f0e26 0x13043f682ad0792 0x18e609987be8c2b 0x1f244b181890c2a) (w 0x174c05483350982 0x8c24481550caa 0x17e156805e8c2b 0x1c2a30ac6150f85)) (q (w 0x133626683751072 0xbaa338c07d0ce5 0xbf432642bd857a 0x1a400442eb8bf6) (w 0xacc039814285fb 0x117402f467388ba 0x1174156814280bf 0x2cc0a284008cf7))) (q (q (w 0x174c054806f0cf6 0x1be1f180230912 0x6940d485830f05 0x8c24480a900de) (w 0xc0c3cd406f87c6 0x13cc1e48638828b 0x179c3a4874b0e22 0x2a429381450c9a)) (q (w 0x1f241f180230912 0x17e02f8788828b 0x8c054806f05a6 0x1da40cc805e80df) (w 0x624054805f80de 0x4240c2406f828a 0x1bc1a483b50606 0x1f0c01e81450312)))) (q (q (q (w 0x195430a879b0152 0x62402f406f82aa 0x12dc1d889630692 0x18543e187c900de) (w 0x8c054803d066a 0x10dc1aa81550caa 0xac42f2405f8152 0x2a422781bc80df)) (q (w 0x17c17c414580be 0x6f63a8832c82ab 0x240a02fc05f0f6d 0xff429d83070a3a) (w 0x1d5c3a386ef0c0e 0x1f342f488e30df6 0x1bc22e833507c6 0x17c3e185d10912))) (q (q (w 0xbe601181450152 0xbac1aac21d05dd 0xf40e188df121a 0x8c30082f90a4e) (w 0x11741a483b11046 0x514054805f00de 0x55404187c1007a 0x81c17840238152)) (q (w 0x9e42c5405f85da 0x5162b582410c5e 0x2a40aac2ad0bc1 0x115c2ef40238046) (w 0xd2422c87c48153 0x241c32583b10bbe 0x9e622c85de8387 0x177a175c4490f89))))) (q (q (q (q (w 0xa3c0e142ed8892 0x17840118527007a 0xa9c2f041c38f9a 0x1be22d806e85e3) (w 0x1f1217cc3070839 0x70c3e686570046 0x55e24981568387 0x19ca227c45f0bc9)) (q (w 0x42414e419f833e 0x170428a4583855a 0x1c7c325c2750c2b 0x1d3436587410d82) (w 0x245c305467b8ea6 0xb4c06584931042 0x111c2f246a38ba6 0xd1419e845e8d4b))) (q (q (w 0x1b06046809a8d5b 0x1782363c4930801 0x81c18246dd8cba 0xc08e46f1840a) (w 0x23941ad46f3800a 0x1bee44b871e8def 0xbba37fc5190c12 0x22344b4470b8576)) (q (w 0xfd421f471384be 0x20cc200471d822a 0x13c3b547498ffe 0x135c324474b80aa) (w 0x1e0e2ea84028ed7 0x17923c3c7c71206 0xf414f479588b2 0xecc2bf47a18076)))) (q (q (q (w 0x1f863a087348fb3 0x3840a180130505 0xb4c24982768feb 0x245c30742778196) (w 0x1c7e3a0871e900f 0x144a37dc6fb0a29 0x20c43aa474190ea 0xc3429e86fe8eab)) (q (w 0x1bd435e82768dff 0x1c8639c872084ef 0x1ce60a080110279 0xa0c14082bb06a9) (w 0x1b6e3f086da86ab 0x14c1e6835b0b22 0x8f6046823c8fc3 0x75440ec3350a59))) (q (q (w 0x20c60f2829a9047 0xdc2419c14f0591 0x153c312407580ea 0x8be11788689073) (w 0xd6a41fc0350a59 0x19b40004859879a 0x21a60f3829e8cdb 0xc123cbc4930f2d)) (q (w 0xc0443f48758576 0x22360e5828290ff 0x191c44ac2370535 0xa7a323c5f30602) (w 0x8ce12f87f90466 0xa0a43ac7f910ea 0x23ac1ab489792ce 0x227612287689137))))))))) (q (q (q (q (q (q (q (q (w 0x21d244fc21504ad 0x97c140823311da 0x97c32388ca9143 0x229e18088308c8f) (w 0x20c201cc0390535 0x174437f48ab85fe 0x1b962a886e48dff 0x22be2ec80cb0d8d)) (q (w 0x1f223a4c3e30e91 0x22de3b488b3848a 0x1b3a37fc5e90dfd 0x1b3e18b837511ba) (w 0x742467c4cb0ff9 0x223a469c019043e 0xa9c389488f80c2 0x19c60d486708e27))) (q (q (w 0x179246ac2ab0bc9 0x174436348d7889a 0x9de2e882768d8f 0x19ea467c5db119d) (w 0x14cc37f467b8bae 0x151e2e785468dff 0xe92401c5cf1005 0x174448443a58992)) (q (w 0x1f8612287e091bb 0x2470c23311d9 0x1994000466b8cd6 0x28633f80a08003) (w 0xdd2101c6ab0405 0x1b9c1ba46658dc6 0x1aae37483748cff 0xea21bac6eb06e9)))) (q (q (q (w 0x1c1c23443a98dda 0xea63ab83a888d3 0x1a2a234c75708d1 0x1b2c349468b8e32) (w 0x28636580a08d27 0x2101c7430405 0x1d1433240018e8a 0x1a6639f86988ccb)) (q (w 0x19fa365c73f0da1 0x1c34369467f8e5e 0x19ae386866a8da3 0x1a72355c70d0d55) (w 0x1b2434a469d8d92 0x1b264a482a08d2b 0x1f821d2c5db0749 0x6dc32546d38a72))) (q (q (w 0x1b8e0db85188c97 0x2312373c3230011 0x9cc0da825d04b6 0x185413846e984de) (w 0x1d4c3a686790e3e 0x6dc29a853d0c12 0xd5414d46eb8ba6 0x158c11186268ddb)) (q (w 0xa02383c3910b8e 0x17242fd889705de 0x17ee43f829c85df 0x10941f583391249) (w 0x78429543eb884e 0x1c6646685908e1b 0x91402783cf03e6 0x1cfe39085148e5f))))) (q (q (q (q (w 0x1bac13885b90d7a 0x14f40db85d70a6a 0x5ba375c6eb0b7a 0x181a3a1c28711a6) (w 0x1ac40785150b72 0x3041d347458b9e 0x1d5e1e4835a8ea7 0x7d609881f5074d)) (q (w 0xd6a3f0c48b0182 0x6c428b48c59286 0xff405985bf050e 0x158a472c5d5074e) (w 0x1ac47248e78442 0x16f449148e5908a 0x17cc32448ed924e 0x7411081d091ff))) (q (q (w 0x189c2e4827f0502 0x12ec444427f8c56 0xf041e283748977 0x158c2e48628878b) (w 0x234c03f8081050a 0x171c21f490782de 0xfd408980b09213 0x44e06a814d04c6)) (q (w 0x15a40dc853f1185 0x209440284009217 0x13bc388870f108a 0x244e2b3858e921b) (w 0x1e2248ec08f0131 0x105a491c7690342 0x189a493c4ad01ce 0x2d43354935872a)))) (q (q (q (w 0x154186835a926f 0x1f4033809c9287 0xdf41e9809c9293 0x18c24a7c07d00ce) (w 0x4643cd42f585ea 0x111419f843a92a7 0x17b4305495f87da 0x6c40f745ed859e)) (q (w 0x258e2b6862e92c3 0x91e12382030d69 0x23fa11ec2ff0479 0x31409846b58606) (w 0xe0c03d49658092 0x2d424a407b82ba 0x19fc49287090172 0x172431340b5927e))) (q (q (w 0xcfc29440b9850a 0xe0e02a835882bb 0x130c278839f0c5d 0x15241078608873f) (w 0x12561de8358841f 0xa8a261c0210011 0x1114426460983ca 0x19840f9444587da)) (q (w 0x1cb42b6467f8262 0xb8c2ab88568e13 0x1cb60f2852a85c7 0x22f41ad484d8aea) (w 0xd8a4b3c4f1117b 0x10fa1b1c5670a76 0x19221a0c3410236 0x17cc32882e310fe)))))) (q (q (q (q (q (w 0x22fe45f84f285c7 0x18ca4b6c1d503dd 0xd6a319c6350b62 0xd5a31ac689046a) (w 0x8dc105496f8622 0x155c2fb852d0a52 0x2624b8c62b0c4e 0xe3c198497380fa)) (q (w 0x1a924bac4170832 0x19541784977854e 0xb940e8894c92f3 0x1c4c0e848f991f2) (w 0x14ba4bdc2a7129a 0xb2c4b4497d8aea 0x19840f7497f8362 0x260605981b10262))) (q (q (w 0x38c2b0896111bd 0x75409780090d12 0xa6c07a811b022a 0x2586153825f0ff2) (w 0x1f3426285e911b1 0xa0444b82cb10fe 0x97c24481f50166 0xb8c37888f89307)) (q (w 0x17543cd89830f96 0xb8e3f087890f8e 0x23844a681d51301 0xbfc08c8957053e) (w 0x1f843c4896105c6 0x97c15387c11206 0x7a43e3853712ee 0x25ea171c9330f7e)))) (q (q (q (w 0x21d636f88750de2 0x1f2a4c0c9770f81 0x1e6c378898311f2 0x1f843c487c70baa) (w 0x7d423e816a91f3 0x255c10580b3010a 0x5dc0bd88e106fa 0x136426e82ff05f6)) (q (w 0x1e244b088f90232 0x1f1c48185370fc2 0x7a4153898112f2 0x21649982e30f7e) (w 0x14a20bbc5710a55 0x5de0bb85710046 0x5ee24580c11219 0x7d62b983450a5d))) (q (q (w 0xb8e1f68447082d 0x136626c84dd06f9 0x1faa26ec64f10ad 0x198409747eb8a72) (w 0x8cc4ab82808cc3 0x4bc09880f50166 0x250c3f086e10d1a 0xa9c4bb87c11206)) (q (w 0x1efc29b83c904be 0x21449987c70f92 0x1f8632788fe810b 0x13ca47cc47d09dd) (w 0x1a1c27843c7878e 0xd1c21f490d8262 0x23c1d580949267 0xdf421d807d002a))))) (q (q (q (q (w 0xe3c24e84d90662 0x111c073841905c6 0x22f427544d987da 0x25340d888a2917b) (w 0x23844ab81d50166 0x97c08c8233053e 0x6443cd81971147 0x1f2c153848900aa)) (q (w 0x14f445248e18cb2 0x2392452c5d50912 0x22943e582e5054e 0x145a472c42f0f8e) (w 0x9431785131216 0x16d42dd85bf07ce 0x2cc07184030012 0x11f4273847f120e))) (q (q (w 0x1f2c41b82e511ca 0x21140358825114a 0xf241ad86d90dae 0x240c2ea88e10f92) (w 0x15408984d90f82 0x1efc3cd87690a6e 0x6240f4842f0f8e 0x44e042819b0322)) (q (w 0x10bc3cd84d90ed1 0xf9e0cd81910312 0x1f2a0bbc1770f99 0x255c23e848904fe) (w 0xa9c08c82331146 0x1f0402a87c703d2 0x6440cb87bf0f36 0x216042811307ce)))) (q (q (q (w 0xdc2089c5eb0c0d 0xf741b8411980b6 0x541b543e780b6 0xccc1b544d986e2) (w 0x13bc42384008b6b 0x21422688b09147 0x229649a84dc810b 0x18ba470c3f50011)) (q (w 0x18ba41ec4ef107a 0x191c4bd48e58bd2 0xb6c140490b854e 0x2143e1493581ce) (w 0x18941108968810b 0x193c2f986471216 0x11542ef4647854e 0x250e1d7857e9217))) (q (q (w 0x224a6c4891005 0x26c04e808b00fa 0x164032800892c3 0x1960b0809880b3) (w 0xe9a0b0c1d90535 0x14aa062c315018a 0x18b41d3c5290386 0x25e605683f892ef)) (q (w 0x13c24c0c32103a1 0x178a4c1c19b0796 0x58c04449858cb6 0x26c10c8017072e) (w 0xc1414e4017812a 0x26e22d89848113 0x17920b1c54f0c45 0xcc41f421988b6))))))) (q (q (q (q (q (q (w 0xa7c019813e860b 0x20fe41d8426872f 0x222c21f498589de 0x41c0a0488b821e) (w 0x50a02bc057034a 0x26024c3c13d0062 0x1b3418b49818646 0x204430849898866)) (q (w 0xa0c44b81d09023 0x154c0e3851e9317 0x263e43f8668931b 0x264629480230a55) (w 0x175440449938ace 0x265632c85e09013 0x1ff24cbc53b0a39 0x8e444a49998bb6))) (q (q (w 0x266e1f6843e912b 0x260622a89810839 0x1b7a4cec1e70a59 0x21a201cc25f0072) (w 0xc343a9499f822e 0x12be25784ee8ea7 0x268607b80fb0cd9 0x268e49f837507d6)) (q (w 0x15a419b83a50751 0x18ba1d2c8251016 0xcfc1b543a99326 0x176c3a449a5889a) (w 0x20562238814934f 0x266a4d4c6d706b1 0xfa44c2499b8236 0x10024d5c4810972)))) (q (q (q (w 0x105a231c46308ce 0x130a233c415003e 0x106c143828104c6 0x26b6438827284c7) (w 0x26be07283230839 0x7324d8c33d0a51 0x146c20d49b38442 0x26de1908418936b)) (q (w 0x18a24dcc33f06dd 0x13642da49bb895a 0x1c8e33c87228b6b 0x26f620b838f0831) (w 0x177a4dfc6570bbd 0x11342ef49c18cba 0x27162b3852e9387 0x21924e3c27b0a3d))) (q (q (w 0xfc420b49c981be 0x273611285649397 0x177a4e7c65b0bbd 0x130427749d18cb2) (w 0x27560f181fc93a7 0xa7a4ebc3f30879 0x276e13389d983c2 0x26ce29089b30a39)) (q (w 0xe5a4eec1e103f9 0x7142904397821a 0x5400f813e93bf 0xcc01a888a827f) (w 0x222e34c81d68067 0x23824f0c21f0399 0x2386220843d068e 0x177a4f1c2310afd))))) (q (q (q (q (w 0x17a440949e588a2 0x25124f3c5d10912 0x27a628f851d043a 0x27ae32c854f0b5e) (w 0xa0a4f6c2e50f11 0xa0e12f82a701ce 0x33605d80cd0cd9 0x188c11182bb0415)) (q (w 0x440fc49ef8c4e 0xb443054011803a 0xf2c0c984f083f3 0x27c61ce833a8327) (w 0x424f9c1e10535 0xf2445f4011842e 0x21464288426917f 0x9e24fac04f0261))) (q (q (w 0x15c433449f78cb6 0x27e632b85e08cd3 0x27ee2f484bf0c5d 0x25f24fec4891041) (w 0xe4446441dd83ba 0xd224bec51f0a42 0x274a4ffc52b0766 0xe3428e49d38322)) (q (w 0x280e2b889769403 0x158a443c2cb110d 0x6742784a05844a 0x281e15585e0833b) (w 0x279204dc2ad0135 0x103c28e4a098cb6 0xbe605982f89417 0x238a360c2490d81)))) (q (q (q (w 0xe7e1cf839d0b76 0x266a506c2651065 0x12244764a0f868e 0x27361cc89cc91db) (w 0x19a201cc2a70071 0xac404146698ca2 0x1b8e2eb86e29423 0x83a177c5f305dd)) (q (w 0x17cc452420f8b9e 0x192e2eb864a914b 0xe924b0c1a112c1 0x176c42843a58992) (w 0x5ee0cb817a90a3 0x3ca43ac2a710e9 0x2292077c0ef000a 0x176c4fd40f38c9e))) (q (q (w 0xe961df83a4914b 0x27ee23f848706e9 0x26d205ec0bd126d 0x189c31580b90b8e) (w 0x24de07382e5095a 0xd9c2d2857706f9 0x7442b1833103ee 0xa0410580210722)) (q (w 0x17d411084170836 0x18ac2e385c90bee 0x39c17288530172 0x1d8c3bc40b9895a) (w 0x6ec13a41f78e96 0x1bde37b83fc8aef 0x169a3b1c6530c89 0x9ba129c55704a6)))))) (q (q (q (q (q (w 0x11f4165840110e2 0x1e22429c6230c4a 0xa9c4ca44a7894e 0x178e15385e290e3) (w 0x26d613f84110501 0x284e28f838f0fe5 0x202420180cd13f5 0x1c8c28b4a158bb2)) (q (w 0x1ffa391c5d704ea 0x1ac240cc12b1032 0x96c317866b0ad6 0x144413a85bd04ba) (w 0x38444945118a82 0x182c48b86c6942f 0x1b1e2e885bd0b86 0x275250cc5f30b99))) (q (q (w 0x14fc289405d80ba 0x144e2df85ad0616 0x2114248894707f9 0x18dc2e64947901e) (w 0xf3c1e587d493ab 0x191632786449437 0x1224275883b0ffd 0x2876035864a9077)) (q (w 0x150442f4a1f8cf2 0xe1e28b8515070e 0x15062f784c70c5d 0x1ad2510c6d50675) (w 0xe0427746538ca6 0x284c28e438189e2 0x7b2511c9eb0a9e 0x1bc40e941ed8b6e)))) (q (q (q (w 0x289632c8a0683a7 0x111419f82910a5d 0xf242c74a2791ae 0xef419b83529453) (w 0x18ac2fa84b29457 0x6dc13a44b38c4a 0x7fc00981fa945b 0x1e3605f878c945f)) (q (w 0x1a8e35185bd02ad 0x402518c1c90a49 0x12e449f41018002 0x176c25d4a33897a) (w 0xa740ec88f68977 0x223247bc2ab0542 0x230a152c0e1054a 0x6dc4a64a358612))) (q (q (w 0x28de01a8348929b 0xcee49f86cb0675 0x4b251cc0c70259 0x21141fe4a3b8d1a) (w 0x28863368a20947b 0x147a51fc01f065d 0x11641a44135826a 0x84c28a4a418892)) (q (w 0x19b436a42118422 0x290e02a81f28dab 0x20f438d85bd11dd 0x19ac34d4a4589de) (w 0xf2425f84ea948f 0x181c48b88089493 0x42c39c88e09497 0x96c138410b834e))))) (q (q (q (q (w 0x80e1018724834f 0xfc4133811102fd 0x6e418a851682ff 0x9c602a835a8373) (w 0x13bc27884810789 0x1c962b586748a2f 0x1a5a331c48f0cc5 0xf8c4a341af835e)) (q (w 0x9bc0d986e8928f 0xd861b08524949b 0x4b21e3c48d078d 0x194a527c04301f6) (w 0x1b544f8465389ae 0x29464f884228dab 0x1f143cd86530f99 0x7cc11481d68ca7))) (q (q (w 0x12941be4a5383de 0x13c0f944998932 0x29564d089fa894b 0x258252bc02f03dd) (w 0x18ba4b0c00900b6 0x1ad43e64a598bce 0xd3c4c44a5b8f36 0xd3c3674a5d801a)) (q (w 0x10a409683a1001a 0x100c1c287ff08c6 0x221a7c3e30802 0xcdc461446383ce) (w 0x222c33a46cf861e 0x297e34b8a529117 0xe761ce83a30b11 0x153217ac5f105e9)))) (q (q (q (w 0x6dc325826f0426 0xfe045803e8a9b 0x19d612182410ce9 0x69a253c4a70f89) (w 0x1a740eb41a7859a 0x26220ebc33706ea 0x1a762008403070a 0x1b3a530c6210a45)) (q (w 0x332367c3090672 0x1b3c1ba842901fe 0xc2605d83e30612 0x7ba014c02914ad) (w 0xa4214802b004e 0x6600c89e0804f 0x1e6a014c26d0b89 0x15740e6402b8d6a))) (q (q (w 0x171604f810084db 0x16242b782410b21 0x1ad606880088adf 0x79412685750479) (w 0x6fc2a9851e847b 0x295e19c842893c3 0x1ae43b980cb0ee9 0xeec11f89128eeb)) (q (w 0x7841b68a2f0a5e 0x298e12a81fe9227 0x582532c53d0a31 0x97c170895710fe) (w 0xb7c124809285c3 0x1f40b3816f02f2 0x92c128820a82f3 0x1fc0a7820a8493)))))))) (q (q (q (q (q (q (q (w 0x255e16f816f02d2 0x1e22533c1a30f35 0x3fc52b4a698356 0xbfc17d820a94af) (w 0x13c41e7876885f7 0xdf2535c1890352 0x18aa26fc4db09be 0xe341b64a6d843a)) (q (w 0xb9c31448c99192 0x97c4ec4a6f8aba 0x1f2c43e878894e3 0x29d612481fe94e7) (w 0x58251ac30f1469 0x1c320b0c2db05f6 0x29d253bc8490fb2 0x21244ec836504ca))) (q (q (w 0x24e41054a7583c2 0x2244424493985f6 0x124c16988069123 0x116c09e4807915e) (w 0x1bb612f86ec94f3 0x97c140889702c1 0x27fe4ff852c82c3 0x163a53cc1ab14f1)) (q (w 0x196c178495b92b6 0x113e20f844e94f7 0x14ac15082390fb1 0x29fe0f0884914fb) (w 0x18c20b0c1610f35 0x1ffc17987030ebe 0x7642f480f50536 0x21f416d87cb1142)))) (q (q (q (w 0x97c14085db0c5a 0x56417087cc83b3 0xb8608b800882b3 0x4740ef87a10a59) (w 0x35412f841f05c2 0xd941a442e181c6 0x7fc297865b0d5a 0x4417d487d8bca)) (q (w 0x1c4c37989f30532 0x21f42f0401181da 0xaec465822f112a 0x107c1fd829b0dda) (w 0x704449825f0502 0x7fa076c1e111be 0x77c01882bb045e 0x237c14080ed0072))) (q (q (w 0x232c1aa403184be 0x132c0ec40ed8502 0x97c140816102b2 0x58606e82e082b3) (w 0x58414f81df0011 0x97c0ac80d501c6 0x285c051801082b3 0x97c20f83fb0062)) (q (w 0x7fa008c15914e2 0x94453a8031946e 0x8e43ec83b30416 0xa8429588490bca) (w 0x1eda0acc29f04ca 0x6fc4b540118022 0x46155801082c3 0x7fa0e0c5750a55))))) (q (q (q (q (w 0x26a20ecc24b03b6 0x82a0edc3a5066e 0x249451941df8aba 0xa6642388088497) (w 0x2024170c8471491 0x1bb651d870486ab 0x148428f801f0a1d 0xddc199836c8a1f)) (q (w 0x14bc11889e31286 0x1840f1888f0686 0x78e327888280c3 0xa0414382610d01) (w 0x6444c2433385b6 0x218403080088d03 0x27b443887890ff6 0x1860f183fb0916))) (q (q (w 0x6f20f1c74107f9 0xff40f188790b72 0x1a020dec53d0ba2 0x16e41c346818982) (w 0xe9436b8a2a870f 0x18d631a812e8e83 0x231a3fdc2790f71 0x8e44f7487d865e)) (q (w 0x17cc3f08645111f 0x78e18681e28c8b 0x14ac1d982490061 0x7844ec884904ca) (w 0x9260f081588063 0x100c43b80290ddd 0xc9429240298bb2 0xce44614525838a)))) (q (q (q (w 0x1a2c43c834e8fc3 0xd3e35b86bf1016 0xec461c1e113fd 0x86615982189353) (w 0x23da159c6850259 0xaac12449ef85f6 0x14aa50bc41f13e7 0x28ae0f082a10c7a)) (q (w 0x922519c7ef0255 0x28f43ac4a37883e 0x86610c87c49477 0x217a4bec1c512f9) (w 0x18bc17a82f70ad2 0x203c3af8543119e 0x1bf43818491090a 0x176426587ff0e92))) (q (q (w 0x27fa17bc5e9018e 0x7a420f81170fda 0x176c17b879b0696 0x19743e486570f9a) (w 0xbde00880f50eee 0x86417b87950f7d 0xbde01d852c8433 0x8663e282ab0431)) (q (w 0x8643e28657142d 0x80c2a54219905a 0x1efc18682cd0456 0x181c0fc88a50ffa) (w 0x1d7c33983fd0c16 0x624422880f128e 0x261405986fd0e06 0x17641f187490ffe)))))) (q (q (q (q (q (w 0x80e25f85e90912 0x3d40f48829146d 0x1f3400887770406 0xeec12885a28407) (w 0x229427589ef0ace 0x3e441287110f36 0x1bbc422853b01ea 0x31c20088dd0e92)) (q (w 0x16042f484bf0406 0x17641f1865f0f9a 0x1f2c24484e50022 0x19cc3df42038432) (w 0x20ec05981890792 0x12241f18749130a 0x1f1c48181bc84a3 0x1e240cf848592fa))) (q (q (w 0x1f243e580b30196 0x12120cfc0690f36 0x1f243e583e30696 0x1f1c18381bc890b) (w 0x1efc22e897d06de 0x202c2148335090a 0x1a40cf84010dde 0x1e6c08381030012)) (q (w 0xf8c07a82510982 0x1f243e584890bb2 0x28ac3bb81e91052 0x86400881e91052) (w 0x230a081c2030caa 0x244a083c41f0696 0x67e03681bd060e 0x1f1c29283251191)))) (q (q (q (w 0x41c3df806d033e 0x1f2408b81110012 0x100437a87370caa 0xf8c10c87cb0912) (w 0xcd415580110bb2 0x202c10180f50852 0x1c444e9879b0dde 0xf8c0638401108a)) (q (w 0x1f2c24480110bb2 0x28aa036c1030432 0x1b410181038556 0x1624183899680db) (w 0x66c1e784f2820f 0x122c0cb8904833f 0x1bec19641bd91fa 0x6c40e287c70a7a))) (q (q (w 0x1a6449806913ba 0x14b42f2835f0a39 0x1abc29d853d0f8e 0x28ac0348777018e) (w 0x1fb432a82ab0f92 0x17640f483fb0f9a 0x122441b85b30b62 0x139403685db106e)) (q (w 0x1a6008841f0432 0x13aa036c3d9065d 0x211c275420394a2 0x45c4ff42198802) (w 0x281a124c24903c2 0xaac124406980d2 0x21241b281fe8493 0xcd44e2425183c2))))) (q (q (q (q (w 0xd7e4758756865b 0x100c200831514a9 0xf1443743cf87c6 0x3452e89a10846) (w 0x612006c0fb01ee 0x70410543d98772 0x121617d82a304ca 0x12462458197121d)) (q (w 0x20da292c82b00d1 0x14940348601097e 0xd4e19c83528a87 0x101c42489a913e5) (w 0x193c20f8777080f 0x3d44f9454b80d2 0x16c622f88d48b47 0x47c20f83fb0696))) (q (q (w 0x202c2d187fe8ce7 0x5e2357c5db083e 0x4444ee8009003a 0x1e6c0388a7f022e) (w 0x6240cd81910ed2 0x1efc0de878909e2 0x1c3c155865b0ce6 0x1abc377840108fa)) (q (w 0x152c063864f0cb2 0x149400885d907c6 0x1a430088370a86 0x7fc4f1852a82f3) (w 0x1041b68023067a 0x5e41dd84e90252 0xaac32d86730f7e 0x100420183070d06)))) (q (q (q (w 0x20dc32c86af0dde 0x1a432785430c02 0x17641f1854b018e 0x107c2d185250022) (w 0x2852008c0690c9e 0x1c04422823506a6 0x1a618683e30dfa 0xea2094c2df0c4d)) (q (w 0x442f041798ebe 0xc3443940118556 0x141a1a9c5d9036e 0x14b21b6c3b10756) (w 0x13aa23ac23b08ea 0x1c4452442998532 0x2854066884513f6 0x1d0403488e30672))) (q (q (w 0x149618683e30792 0x10022a1c05310b1 0x1dda170c3e305c2 0x14ec325415582aa) (w 0x21dc2e083528a97 0xb7c2bd898e86a7 0xb0432445a385ce 0xdf4105846b08da)) (q (w 0x215c07986270aba 0xf8c1aa42c18be6 0x19ce1a1800886ab 0x1dda357c2ad0eed) (w 0x1ff635786fb810e 0x109c38880fd0339 0x1a442286950cda 0x14c023804d13f6))))))) (q (q (q (q (q (q (w 0xd7c3a087870916 0x1f1c481852506aa 0x17642ed84bf07c6 0x1472026c7bf0792) (w 0x5342ae896b0986 0xee41db885d1272 0x14b2034c1090afa 0x15fc1a4819d846e)) (q (w 0x32c24582e08a4b 0x1a429246958bb2 0xa8417f87d880d3 0x42403481e7133a) (w 0x17242fb808880d3 0x1d5c2a086ce8113 0x1c0c11a875f1202 0x1502380c5db0e02))) (q (q (w 0x1bdc3878309104a 0x295c06689fb1492 0x176c1f180bb0e02 0x2ee1e481db0bb2) (w 0x1484112800f0399 0x11f4183816f0c52 0x22405d82e106be 0xc14292857d05be)) (q (w 0x17641f181390082 0x107c4c880690ace 0x19c40c98768801f 0x202c1dc83af0e1e) (w 0x224c08687ff0a4a 0x26443df841f01ea 0x8143ec899c8113 0x36c06781cd0012)))) (q (q (q (w 0x22400740bb8a1e 0x176c20f80690f36 0x1a543c480bb0d5e 0x1efc3d4804d1322) (w 0x1f2441b882b097e 0x20d43bb87b70ffa 0x440aa86590c02 0x1cdc514400f87f6)) (q (w 0x29ac3b487151166 0x1a543c4800f0352 0x1ff43df89910ace 0x1ddc32c87c90f6e) (w 0x20ac25f80110f52 0x3e3008155106e 0x6a44b380530ed1 0x1e2406e87430312))) (q (q (w 0xd5423e848b13da 0x12fc3d487c71206 0x1ad2026c7bf0792 0x224c3ec88a1133a) (w 0xac412f82a5112a 0x20d4043804d1322 0x20dc41586590f92 0x1ddc00782b10c02)) (q (w 0x24ea007c1550022 0x64440c404d8336 0x2964313405381f2 0x269c381847d0ebe) (w 0x13aa034c5db0ffe 0x1c440f9864b0b0e 0x211435486790e42 0x100409286f90dea))))) (q (q (q (q (w 0x6dc06385d9148a 0x1d8450f87588113 0x18ac2f3853b0c5e 0x1a4044847d0c4e) (w 0x176425f85db07c6 0x66c4fa40bb818e 0x66c3488687019b 0x147c25187f281b7)) (q (w 0x3762a789eb0a3a 0x7ba086c6ed0ffd 0x202c2b084231046 0x19d209cc6b70d7a) (w 0x64e52981f30d32 0x14ec33a85670b19 0xd3431589250a52 0x108c23e830f066a))) (q (q (w 0x202c39d88210806 0x1a8434f86a9108a 0x9bc12d82cb0326 0x17641f18139039e) (w 0x15408680f701f6 0xc341a94139818e 0x19d20d4c5d9036e 0x19e40f981cf04b6)) (q (w 0x132c08642258d52 0x2062152c5db01f2 0x176c07c84cb0316 0x19e4390864a8317) (w 0x14a158c6f90dea 0x1ac2a540538982 0x1c1437e862b0cf2 0xf8c4d3842708fa)))) (q (q (q (w 0x2ea184c5db0bb2 0x1c9c358854d0ad6 0x6e418989a10cd6 0x170412d82110052) (w 0x19e439081cf04de 0x18041f186f90dea 0x3ec0db85db0bb2 0x31c25f830901ee)) (q (w 0x1f242b480ba8053 0x11f41be862b0aaa 0xa41e784010736 0x17641f185e70bea) (w 0xa606384bf0612 0x14ec23e82b10801 0xf8c01488530c4e 0xa60db80c70bb2))) (q (q (w 0x1e2416f81e50a59 0x21e447188fd066a 0x9bc35b86bf1016 0xf8c0db80290596) (w 0x3c06380110f52 0x17644c980688053 0x2002034c4bf018e 0x6840478017029a)) (q (w 0xd9c1b489450986 0x147c259837d08be 0x14744ce838f0bbe 0x3343b486190bea) (w 0x100419a86f90d1a 0x107c1fd847d1256 0x9ac3d4811f07c6 0x14c3cd84e50bb2)))))) (q (q (w 0x82a00bc0c70bb6 0x18ac2ae82fb0c12 0x1e6c2e485f7002e 0x3d406385db00a6) (w 0x6d4112401780d2 0x80c05dca210d96 0x1cdc3888125073a 0x1bd442288a31016)) (q (w 0x100417086f90dde 0x11f429d87c91256 0x5c31386251072 0xf8c03480fb01ee) (w 0x176c25f85d90f52 0x1f1c00780c70022 0x14d8052 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,216055242866692),(6,88308405891466785313204700341570492776481855348334601),(7,1139467886168547352),(8,92915712581717),(11,2854839792876417256908802960522431166985707545),(12,98967322140813),(17,13356032097),(19,6937316980619277223369842771656711),(20,5192923294581938181398297687269429),(21,1153061709319749662),(24,8892294523811773358230),(25,7969961814927749488775),(28,12752167047),(31,59847953106111429574983815),(38,10330613552982870114321),(40,756683907134595081),(41,35666890738841759212838932),(43,7969822189595405721735),(44,92918531629193),(46,828755251175825543),(47,138551150149788),(48,5132014191137098403362697516916821),(50,515040184581669561794747834510),(52,42540427780250873550675042621949419542),(53,3416421),(54,72846082621492610465308804),(55,15100977305),(58,4381515518200931632743579271610500),(61,386605299826227137133964494015745254096900),(65,14295695513),(66,8412530502476195242009),(67,13490389145),(68,778596043165874520086415637885196501484076316719560466455),(77,16980385945),(80,130869245464505973024653331),(84,17181614233),(90,2515249074903823188992562502352900),(92,9445872501803636400285),(93,324038937689558478988723879828848591429650177274740742),(94,1823973793681547270),(98,12544240884268098854917),(102,10330613552982870097937),(105,959350843269759108),(109,34155733495824480477544465),(110,626470506108656412743521697960),(118,57732997103667068974366868),(119,954862087519273109),(121,140204712763580),(128,1106912743459221716996),(129,141304358314134),(131,111229624522298881059979333),(133,68010268680587347479486617),(134,292182262238226977200959291400),(137,14020088509751603462235),(140,7969930299079226695815),(148,9445872513898734010525),(153,1646745),(154,1062975418221822120),(155,1139543212849496240),(156,23386847402194115456813136087671826799569433559065),(159,7969880750134456926341),(162,2576168112700828905866535981408297),(166,5192923313018905494259582123024437),(169,9335025395925070807187),(170,2097176),(171,562996686222671901),(172,9371909860931122020502),(173,3514697),(174,15973671113),(175,16778961043),(176,139103590260905),(177,9445872513900143747292),(187,16174268513),(188,15790984951326181171294),(189,314471832406347149468475039769),(191,117108659953811),(197,38386604889056314461986836),(201,732894659248533234666845569030),(206,16040640687),(207,12987016787981905371153),(211,11363757363134139375652),(212,257522056684620194401478844436),(215,162181857787948),(222,29319919496391666742566937),(224,16174669990),(225,13356032126),(231,11363577184513824161817),(233,76775202121113060097900676),(235,222855504012178968678792224774),(236,8892159402078049992839),(237,314470925970205327583498280968),(238,132504440135849),(239,1139541013222080686),(241,2353026940507877405003853953908809),(246,1720444882952634419),(250,132505581248678),(251,900803498021822473),(252,114852565098911131373051949),(256,4132570614954423861292),(257,479174403733858875669633520887051598757894),(263,14020088513049668231213),(268,287231409033736142291944996884),(274,71952497385867501768397568588206252040),(279,105015844151461),(281,101167217893526),(282,3481929),(286,132502896500881),(291,4132331908230449299472),(292,1144031966519435423),(293,29319956398883712532529156),(296,977391632407462057),(297,9445872508950126370961),(305,544758000333941088814342766726),(308,1481701871268839432),(310,76473302878739515617616004),(311,1387141674136010772),(312,99135754491495030840434713),(315,128150748948012475185659933),(316,17181712585),(319,633901773084911518939671339176),(321,117110136406173),(332,250093207855174734044971270217),(338,38386604889056314193510408),(344,103064911087296948547690516),(345,1873511190358032392),(350,1135011022027194523),(352,77380661434350472684601518),(354,14094393499),(355,38388006895679902000398389),(363,107755696627749),(365,103915996954781),(367,139100905914525),(368,2576153255908609838907651527352340),(369,120960709206164),(372,14295834808),(373,14564384864),(374,17181712599),(375,9408969982265559056532),(376,2097333),(378,14093884494344268242975),(379,11141308551),(380,990910679572062229),(381,12819202207),(382,761192459464155270),(386,1122439),(406,11140980807),(409,6789217066326523355284),(413,3320765255824928464902),(416,972895731106521223),(423,6267556756440176020243463320813588),(432,8707894637619850805385),(433,1153054003207970897),(438,9445746396615621009568),(442,224306412503116),(448,1585320401457225760),(449,99135754491495030974652441),(451,484582529728890884961661559786497275969572),(459,7969822200040766210183),(462,13577312604388730724423),(463,63477777053699592938987387461638414368),(466,15237582624165011775561),(467,1949822),(468,14093884496544902422622),(482,1837530776884428881),(483,12987070831176427241489),(487,56494542830466155789069765906593406996),(492,72241509008692407438663830),(499,8892303531561723240583),(501,983027758704023976658423955460),(511,1769625),(514,287231408959917638049996210196),(515,139652339409049),(516,1745049),(530,1540282755446259734),(533,28412966809682178847457288),(535,85768416796697),(537,213856219611140),(539,1761433),(546,118211795820694),(551,8265096218106393722967),(561,11208376452),(563,990910679573217413),(564,124826092304153396034289690),(570,42207836916728173855677912587236008086),(573,9408830389920510238877),(578,1085462079337652374),(584,287231408701649682178748104724),(586,99135754568059523376398344),(588,123709890871453),(591,139103053660317),(594,89464347790445215033270289),(595,139103052759068),(599,314473646569853338256736239648),(605,14093884482799195054142),(609,108312969494662),(614,38084668604606074516504606),(620,972891882211819653),(622,140204713017532),(623,140202699489439),(647,1031440876323504277),(648,285874471558503888895104288765234315012334135627792388),(649,107598567378292547061915721),(651,123323420671532149682978848),(658,76775645059162305690402950),(673,99136086640974748669255697),(675,37783433323428041827393568),(684,1153054011731607725),(688,3481897),(695,7464832944337904382841231724101673),(699,93091568209844249846513669),(705,104465551319193),(718,107598678076773038304157764),(721,1153061709319479453),(724,10367606130769331109908),(727,9445872508951536042172),(728,8265105231903792111768),(730,68916741666351189388239046),(738,1106912743459423043588),(753,17181638837),(758,14020088509750529450013),(765,1148519071996018838),(772,104465551450262),(778,107598678076773038303895588),(793,1720444884026638398),(794,257515709381282286892631638024),(796,1253448),(802,1153061709319749852),(803,1148557008502694056),(805,881506399244266231986032812052),(809,139096677416990),(816,1337586683192983560),(817,12987070831177568067609),(818,216060075294796),(819,38386973855493775927328800),(820,140204713058494),(821,222652312633348),(822,224851335888900),(823,7748447747163028619411),(825,110514274451588),(826,1783487578738401321),(827,3579060201952221798408),(828,3547445),(829,115154169283443240294711316),(831,257506036793989633953746812936),(832,292183169117068167445875990550),(835,2892057),(837,3514649),(838,3547417),(839,3186971),(841,3547421),(844,3252519),(846,56494542827986648748514142050712600580),(849,562997787881807901),(850,14430150840),(852,3547433),(853,222657145061452),(854,8265118742703144231064),(855,1515544),(856,222105241501740),(857,107598678058756988312379428),(860,810733700538114069),(861,38386973832974677473402909),(864,62870599741582824055120008),(865,14093884494345342271539),(867,37782326446705681365180436),(868,104465954078870),(871,27204041057644087159070738),(872,3318087),(873,4169450589554852831249),(874,2988696838147988832260),(877,3023177),(878,16175079608),(879,12752167062),(881,107598382910851808959569961),(882,132506520756425),(883,959377234770149510),(884,6247269378149671555080555692457990),(885,4612194980714644938793),(888,139650795937950),(889,963857191877664901),(891,2353017033360195295243216618029064),(893,13490389016),(895,314474553079768617940953825316),(897,3514711),(899,633901773527709959895014596805),(900,1783487032539594798),(901,1135012122142802076),(902,1949865),(905,12617949317),(907,3514721),(908,10957874945921974403120),(910,118761685827731),(911,3449189),(912,3481957),(913,257522057164172478927826354196),(914,14610393325660497461292),(916,137453651771539),(918,1949871),(919,279807093712985176152765308945),(923,3481969),(924,7969822190145161576581),(926,17114833112),(927,128452648465125391567962148),(930,126035128867289459990429732),(932,292188911588520833979833827348),(933,900799093062967305),(937,102762421323924269040902169),(938,3137877),(939,99136086640987943144554504),(945,1148557009174143198),(949,9445881521098324426911),(954,810733705034899477),(961,12544240880419607183380),(966,7822122094977765023765),(970,15101141176),(971,9371648620263943938133),(976,109413756452999),(985,117112149426308),(1004,1144046262788087982),(1008,222855504085979456873701720068),(1013,1080989261941514281),(1014,1368104),(1015,2531609),(1018,65288783476258500376731781),(1019,29319919527889374464344072),(1020,104465954152598),(1021,1153045211745157172),(1022,1646616),(1023,12618104422856248696854),(1025,37783101282031965672382500),(1026,1720444882952806462),(1027,309521886338974375509729124381),(1028,12544240884268099321929),(1029,3383639),(1030,2810185),(1031,3416445),(1032,309520072655047512638869700640),(1033,309521886338974382107604516896),(1034,122060220833942),(1035,544759509646406076895413289100),(1036,292182262238226981049451331604),(1037,1540282755446104086),(1038,1359943),(1039,77380587570808037050065044),(1042,3383679),(1043,93091568025196665124397081),(1044,12415467544),(1045,17249050720),(1046,17247993952),(1047,14563311688),(1048,104465954128047),(1049,75564874335441879278280861),(1050,17249067132),(1051,17248010364),(1054,314473646569911886701293961248),(1055,13023932792477858807830),(1056,1148519071190605974),(1057,125908376912005),(1058,3416405),(1060,1622185),(1061,14430052518),(1062,1974447),(1063,3449173),(1064,115465033918161135642271766),(1065,42540427933788382351613961306892435476),(1066,10330505466592283009046),(1069,7969952819276588228756),(1071,3320765255823988736044),(1072,846777897163399315),(1073,89464237222577360865640456),(1074,9335025395928627650708),(1075,121510330744989),(1076,101167016362119),(1077,3416373),(1078,9445872508949925167261),(1080,16980517045),(1082,9371972909676570591382),(1083,2353017036080758018233946767392788),(1084,3514709),(1085,12013584516),(1086,76171182104317895183499396),(1087,17114325164),(1088,25692699239112873404039188),(1089,17181352105),(1090,88521223381088),(1091,1153060607592603709),(1092,14093884494344268505150),(1093,261234070108037126),(1094,8449437547608159715461),(1095,9445872513900009455807),(1096,905324691513852036),(1097,10268893316),(1098,131403989008559),(1099,828761849185280148),(1100,121510733430962),(1101,2353017031244464389915278764572680),(1102,79172420902953),(1103,1080961229026295973),(1104,1144015472569794708),(1105,287231409033736142291944603668),(1106,14093884498193632993367),(1107,140200082030767),(1108,125908377215140),(1109,101167016566943),(1110,120410953179314),(1111,12544348966810663952413),(1112,1769653),(1114,4132570621552836050990),(1115,131951059410985),(1116,3449175),(1117,3449161),(1118,257520848090887012944982867976),(1119,279805884528888644087987830792),(1120,257520848090832965900962103304),(1121,117661167329414),(1122,257520848017045989605989679112),(1123,1135039062862299332),(1125,139100905971886),(1126,3023145),(1128,14020592917858611003452),(1129,125355601207437),(1130,1769641),(1131,14430052536),(1132,309521886338924840862301519904),(1133,9298240002968560173189),(1134,37783433354950489835978772),(1135,12148048020),(1136,999917878961684612),(1137,12618144956902162448454),(1138,14093884498194169970782),(1139,1080994217999302821),(1140,139103590523044),(1142,4612122914324513988628),(1143,15975263202941212065817),(1144,16778936507),(1145,15839567941),(1146,1139511872942481555),(1147,104465148747926),(1148,1585388571379613728),(1149,139102919475378),(1150,12544222866021097578525),(1151,1153061709319749822),(1153,125357748035653),(1155,344405636788797412577180640848649682845841),(1156,1130522268155822230),(1157,17181614281),(1158,29319919473846178935898120),(1159,287229897544375165541547163668),(1160,1544788004811014176),(1162,17181630677),(1163,3121493),(1164,140204578291884),(1165,17181434023),(1166,62871780364728738858016908),(1167,69217054268010726790176788),(1168,12147220503),(1169,88521356574736),(1170,218254266122244),(1171,9335025395928627847325),(1172,227806659853984634505198206984),(1173,314471832406338143370275766292),(1174,2097204),(1175,109962370547752),(1176,125908914118852),(1177,972895731106103431),(1178,7859141737249454276765),(1179,9445872502353392214173),(1180,67101803230256677629698198),(1182,954878033391034500),(1183,217709342736460),(1184,968387183274057906),(1185,1144046262788169902),(1186,887308094182588581),(1188,62871559003799854209179781),(1189,99136086609449551411879961),(1190,309519165702428380786294431785),(1191,539803519761609985081052635269),(1192,12147916837),(1193,14429642782),(1194,102266125492391),(1195,626464157218668824716580651153),(1196,851279296895164548),(1197,13023910283276955811888),(1198,279807093712985204193264795680),(1199,122060220833993),(1200,515043811359123902082040602756),(1201,7748786679091591310113872567451694),(1202,10330559509787811454981),(1203,257520848090832965900827885576),(1204,12617949348),(1205,139103590260900),(1206,10921224649951181832200),(1207,99135754586070623149162501),(1208,9445872508950931882172),(1209,62870636594536924620898437),(1210,68916741670855888258367620),(1211,2089198),(1212,981902380739747991),(1213,1026924081281597608),(1215,12147204133),(1216,66498779297098099254927508),(1217,12986944728737324933137),(1218,292183169190877664491052728342),(1219,7969822190145161560199),(1220,30225949719762040749342724),(1221,68915560935102388437680260),(1222,132506520559789),(1224,1949793),(1225,909409),(1226,16980517048),(1228,14093884498192559169598),(1229,972895731307823239),(1230,1622151),(1231,101167016435847),(1232,1842020078028251140),(1233,56826890376898315890425389822840610820),(1234,118211460276420),(1235,314471832295657678928018063380),(1237,37783285731457754636484630),(1238,12581201908815595192340),(1239,8117540287063193264261),(1240,15973605577),(1241,1031432078888337540),(1242,42540427879313281804546336867707404456),(1243,8449581680390569533588),(1244,972895730502500488),(1245,9335178530960543547549),(1246,972894631594926228),(1247,17114603736),(1248,16175079640),(1249,17181630665),(1251,1062975418825908405),(1252,9335025395928627650713),(1253,990910679572709523),(1254,138554573168781),(1255,16980386008),(1256,16980517080),(1257,12986944727638752878617),(1258,1157565308007497906),(1259,999919528296767638),(1260,101167016517782),(1261,101166412382355),(1262,101166412497032),(1263,125907236102277),(1264,132506520494249),(1265,1144046262788145329),(1266,17181712597),(1267,38388006945224996063715360),(1268,1062975418825867432),(1269,9335137994716076212392),(1270,139100905971740),(1272,1468218013576126470),(1273,139652339409046),(1275,16980385993),(1276,17114603704),(1277,1837521980522930254),(1278,102763306875732796166021140),(1280,125908108812484),(1281,2089201),(1282,1080994217999302797),(1283,2097321),(1284,16980386005),(1285,1062975420973654229),(1286,9224227824150619873437),(1287,118761685950599),(1288,14295670937),(1289,8707894648615839793349),(1292,140204712804530),(1293,1080973868241920017),(1294,1032535084037082625523725967380),(1296,2878016373705731522564),(1297,76473450452709699627679912),(1298,16980517033),(1299,130856313856201),(1301,1157565304316174486),(1302,93091568209844249846685716),(1303,828759099802173573),(1304,1062975419295572101),(1305,1391629878721429524),(1306,27203967239142594794635270),(1308,10330559516384411435016),(1309,14130728428601531318340),(1311,954875284611965077),(1312,1013429226996031622),(1313,89464347903039054343864345),(1315,162179173105668),(1316,106390158108042179981795401),(1317,2535603292888878156238794730913865),(1318,762606125262411078500842897414),(1319,10330568516986596392967),(1321,89471357805394803795492870),(1325,1153060607726960670),(1327,118485651263122198826647558),(1328,9335083947120890716324),(1329,8892159398779313856648),(1330,881451091183207301929778053156),(1331,123705863938078),(1332,123705863905308),(1333,106391412684828363570552926),(1334,9445872506202152607909),(1335,9335178527112722489501),(1336,101167217844374),(1337,828761847171612700),(1339,139654084280489),(1340,8301863581822666064020),(1341,16980385973),(1342,9372026962768777494678),(1343,1144046259096854678)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1465863,get4 s1465863 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1465863 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4341a780431499 0x1920dcc0c70bb2 0x5f411684e1075a 0x6e407a82a3030a) (w 0xb7c11382ff011a 0x6f43b487891246 0x18744f587c901b6 0xf8c20f85c90bea)) (q (w 0x18b4272826b0f52 0x176c029879b097e 0x19616587c7018e 0x10bc3c4807b09d9) (w 0x1ba433e822705be 0x1a4c3888925019a 0x6cc0da868d0cf2 0x1be442280fb01ee))) (q (q (w 0x1884200874910a6 0x31c2ec83e308fa 0x1ee16584bf0bb6 0xdf40d9c3b71321) (w 0x3d40c2817d02a2 0xb7c113808d0372 0x6f43b487891246 0x15742ad80db05f6)) (q (w 0x1ec4f586230f92 0x1f1c0a682cb00ca 0x9ac3d483e30052 0x176c029879b097e) (w 0xa600780c70022 0x1d7c20185110c95 0x10c33c884500d6 0x1c1437e87030092)))) (q (q (q (w 0x17641f18427021a 0x1b12032c5db018e 0x96c18a82d9124a 0x73c201864b0426) (w 0x19e4422806b04de 0x31c2ec87610eb2 0x179c1d4414d836e 0x1aa42c281f28373)) (q (w 0x22437c82b1024a 0x31c2ec84011146 0x23bc39d4089836e 0xf0431785890b7a) (w 0x176415883cf0ad2 0x1940db85db018e 0xe6c2704211897e 0x5f443c8151079e))) (q (q (w 0xbfc04686bf030a 0x18a416582df04de 0x22423e82110a76 0x3ec07b814d0372) (w 0x107c0db806501ea 0x18b427285d90c02 0x36c49187690f12 0x6f43d486590f92)) (q (w 0x14c3cd83e3097e 0x3c06380110bb6 0x226347814a80cb 0x28436682730572) (w 0x100c34e831704ba 0x1540248043108a 0x121c23f87050dfa 0x269c213810d069e))))) (q (q (q (q (w 0x14c25f85d907c6 0x100a0a5c0c70bb6 0x6e43ac884511e6 0x12fc2ed83e30c26) (w 0x14b40da896c829b 0x1be40928a210d52 0xb84451839b066a 0x11f424f892b0802)) (q (w 0x31c00885d90f52 0xf8c25f81bd0f12 0x84600780f701f6 0x294a006c1250019) (w 0x84e35482250d32 0x238c1ce86cf0675 0x121c1f187050e76 0x76c4fd422588fe))) (q (q (w 0x6d427489a11312 0x89434682130262 0x100c243847f001a 0x31c2ed85d90802) (w 0x6f40a580f701f6 0x2ea006c3e3097e 0xb844518203024a 0x31c2ed84bf0bb2)) (q (w 0xf8c47180f701f6 0x1240da82128177 0xe7405d89fb1342 0x202c39b871111c6) (w 0x1be437786f5108a 0x6f40a580fb001a 0x1382006c3e3097e 0x6140be81510366)))) (q (q (q (w 0x18a416f82ff011a 0x534108800d0a76 0x1943e3814b01ea 0x1e2406d87691246) (w 0xa432c81bd0f92 0x176c25f80530f36 0x1ea41f1841f0c5a 0x4400780c70bb2)) (q (w 0x168c313400d89ca 0x23f4200878908fa 0x6dc429853b0562 0xb02014c5f30bb2) (w 0x26442bc857b05be 0xf8c248878900cb 0x188c1c7851c811b 0x1e6c01584df0ab6))) (q (q (w 0xa43e3808d01f2 0x3441b87cd0be6 0x17643d4860107c6 0x36008800f018e) (w 0xa613788870c95 0xf8c0d482790f7d 0x4400780c70f52 0xae00687c51056)) (q (w 0x1efc1ed84590a15 0x13c02a81890ed2 0x269c086881908fa 0x11643df404f8bb6) (w 0x4b41ea80550a12 0x6240ca868d0ed2 0x1004487837d0df2 0x11f425184a7092e)))))) (q (q (q (q (q (w 0x73a046c7c51056 0xc1c36782d704ba 0x211440584030852 0x131c09686850d06) (w 0x17641f1834f009e 0x13e02a85db018e 0x23c296891b0309 0x6240ca83350ed2)) (q (w 0x1a3440581310846 0xdf437c86ef09aa 0x128c25384970802 0x20ac3e283e308fa) (w 0xa3c26a83d8811f 0x267429685e10a4a 0x108c0c483350a52 0x1bbc346880b0262))) (q (q (w 0x2ee13c841f0df2 0xc1c3e482d70271 0x23c4f580bb0806 0x3d4152879b04d6) (w 0x9e43df8055009e 0x176c01587c70f52 0x3441587c50c5a 0x176400780c70022)) (q (w 0x28d444d408f87c6 0x23c26484c70842 0x15402780fb01ee 0xf8c01582790f7e) (w 0x3c06385d90f52 0x343e2882b0022 0x100c18382d68057 0x1a144358845039e)))) (q (q (q (w 0x154086812d0b6e 0x1ea41f182790f7e 0x4400780c70bb2 0x13e00687c51056) (w 0x23fc3b1808d111d 0x1ea41f1804f096e 0x4400780c70bb2 0x17cc00687c51056)) (q (w 0x194a027c02b0f9a 0x34015804f01f2 0xae496800d801e 0x12fc3ff870302f1) (w 0xa9c539404f8bb6 0x23e2d5804e811b 0x23605980c10119 0x28140b540bb8c02))) (q (q (w 0xdf42fa81510c52 0x25a209cc3d307ae 0x22c09c809511a6 0x241c07180d50012) (w 0x224366408b90e2 0xc5c2de85f10142 0x22c286804f0d3a 0x100c23e848708fe)) (q (w 0x14c3cd83e30e92 0x21c43e480db0ed2 0x10c02480410e0a 0x1bf4422842f0312) (w 0x43402a87bf0ffe 0x20640cb89ed0f52 0x12fc2ed80110176 0x20ac0078601106e))))) (q (q (q (q (w 0x23c00687b70056 0x180401588371056 0x79c47a80088023 0x1f1c2ea817b0f12) (w 0x232c4b48713038e 0x8cc14f82f305f6 0x3d4153825f0dbe 0x2ec029879b0022)) (q (w 0x176c00687b7001e 0x20ac3008837097e 0x14e431c400d8056 0x19643e4800d0f52) (w 0x554316841f080e 0x280c3e4400f8eee 0x20a422e87bf0a72 0x20dc3e685e10bbe))) (q (q (w 0x343008777001e 0xdf42fa8626801f 0x20cc1054011893e 0xa2c147822d0c32) (w 0x14bc2cf81370ab2 0x1ab41e8857312e2 0x177c2f0886d0022 0x259436a84ec8023)) (q (w 0x1be4422868d0e22 0x1e2424588fd0d76 0x3ec07b8011085e 0xd2c25f83e300d2) (w 0x107c1fd85df08be 0x31c029879b09ca 0x4608f87a90bb6 0x94c16f81e50909)))) (q (q (q (w 0x3d43b4878907ba 0x21e421380cd11fa 0x1adc35f880b0d16 0x1f2400882cb04de) (w 0x12fc1f181b70a6a 0x107c1fd85df08be 0x31c029879b09ca 0x47c00687a90bb6)) (q (w 0x4430e807a8057 0x1f1c3d4826b13d6 0x24e2008c00f0056 0x15742be804f876e) (w 0x5c3138625093e 0x176c06380530f36 0x79423a40179322 0x5c16f82ff00d3))) (q (q (w 0x248c3c4814b01ea 0x443e480db037a 0x1ea401587c71322 0x18b427283e3083e) (w 0x31c029879b097e 0x4650385db001e 0x251444f821f0131 0x147c2be83b907a6)) (q (w 0x196430f849f0a3a 0x1a4027857e802f 0x5c537802b85f6 0x248c4c880f5029a) (w 0x1f1c0a5879b0ed2 0x14d402980db0f7e 0x3420f87a90a72 0x9ac2ed862d09ca))))))) (q (q (q (q (q (q (w 0x19643e480c70bb2 0xf8c25f81bd0f12 0x29dc1188250802f 0x2644155824911aa) (w 0x18b420f80530f36 0x5c32c80c70bb6 0x1b02008c00f0022 0xeec3b4833300e2)) (q (w 0x67c0598189085e 0x1844d3898509d6 0x1f241f1850d0baa 0x1ffc405870f10e2) (w 0x5e15784bf0bb6 0x1fe42fb897911e1 0x15fc17d820b06f6 0x232c4b48991038e))) (q (q (w 0x13e153825f1156 0x1ea453880f5002d 0x117c02787c70a6a 0xa9c02985e50f36) (w 0x180420f83fb011a 0x3c08f84e5001a 0x21c43e485db0c5a 0x21fa008c0110f6e)) (q (w 0x1f2442986690aae 0x281c3d48535036e 0x17cc00683e3018e 0x14d43d440178baa) (w 0x1edc43888830f92 0x9ba00bc00d002e 0x19e43d4813103d6 0x23f437c8a070d1a)))) (q (q (q (w 0xb0416588cb0f6e 0x1e242bc857b0182 0x1f1c0328991085e 0x1f3400683e3002e) (w 0x18040078011106e 0x4650387a8801f 0x37200bc7bf0a6e 0x7a429c87c910e2)) (q (w 0x1f1c1fd80110f7e 0x177c3e28459002e 0x36006800f1056 0x18c42b58569070d) (w 0x1482007c2f50c66 0x148200bc51d04da 0x14aa027c3250396 0xc944ef40538af6))) (q (q (w 0x14ac23a820a80c3 0x9ba034c2650516 0x255402940718fde 0x155c10540538416) (w 0x17dc426862b00f7 0x85c2d040898c4e 0x15cc4d8408b8aae 0x23e506820a811b)) (q (w 0xd9c050c2150b4d 0x2ee28e81350a3e 0x37628e85df1426 0x28609a80a10a3d) (w 0x4de09a82150a3d 0x4ea09cc1d510c5 0xbec304413b8212 0x53617d86c88297))))) (q (q (q (q (w 0x1a60a682fb00d1 0x5ae15681090281 0x1d6c35488b9004d 0x17dc0ef41798ec2) (w 0x157417d808e82f7 0x10c097408f8c52 0x189c0bd862a82fb 0x45c292417b85be)) (q (w 0xbfc39682a30afa 0xcbc00b419583ca 0x14a40f383488353 0x25aa0d9c57f0a56) (w 0x25aa0dac55d14da 0x15ec39641bd8392 0x1a6034814a839f 0xfe20a5c1b502f6))) (q (q (w 0xb24057c0af08ee 0x1720dac26511e2 0x14cc289405d8552 0x7ae2e981f883bf) (w 0x29920fcc5d70aed 0x14e42a142038b9e 0x84e24986c68423 0x201a085c4d30215)) (q (w 0x175443b42178ba6 0x76e1df81da844b 0x22120ebc33903ad 0x7642b1422d94d6) (w 0x105c1c8833106d2 0x8840e882610416 0x106c28d82630006 0xa042e486290b96)))) (q (q (q (w 0xb940738287095a 0x2e649b80b883a3 0x62a085c44b0215 0x3e434040c18182) (w 0x23e16f808e8317 0x1ea0ecc30d0f05 0xb7c313862b0bee 0x5460a8818080f7)) (q (w 0x25da0c0c0611121 0x22ac37942318af2 0x155c04586248493 0x1944334857110fe) (w 0x2074471408b8be6 0x99402942619016 0x98e0f0887f0536 0x1ea136c23914ed))) (q (q (w 0xa211ec4ad047a 0xa60db886b00d6 0x97407b8a3304e9 0x27c4232842284bb) (w 0x109a152c6d10d56 0x1aac152846501f6 0xabe4358a1c854b 0x18a215cc64f1215)) (q (w 0xabc412853b0372 0x2ea160c6a10d3e 0x2ee4e886590a9e 0x88430f801d1301) (w 0x22a4485851d002e 0x282c22f40178642 0xb664e8854f13d6 0x27ac16c89e501b9)))))) (q (q (q (q (q (w 0x65206ec6590a9e 0x17840bd814b051a 0x5ee4ad84f08297 0x118419e831b06f9) (w 0xeec1e2837106e6 0x10c024866d02f6 0x9d2021c67f0082 0x1c3c33c88250d86)) (q (w 0x17c4358417b8e36 0x1bf43ac82a50c5e 0xe041e08587055e 0x90c0bd84f109de) (w 0x176c1a580430482 0x175c12e8535097e 0x10e22a8993036e 0x20940f9812510a1))) (q (q (w 0x1cec39986a91016 0xdf42fa815e824b 0xcf4191831b0012 0x5ee1b883730686) (w 0x24160861702bd 0x104182806703e6 0x4942c783bb02f6 0x1da429a85db08aa)) (q (w 0x180441b84bf01b6 0x12b40db86590f92 0x26442b3890b085e 0x57c233867280cf) (w 0x7942fa83ef0a5a 0xebc1eb894306fa 0x242c32c84550572 0x54e06b8152824b)))) (q (q (q (w 0x49411f894912c1 0x36c3b4899100ce 0x1f243008837097e 0x1e6c25681890cb2) (w 0x242c21781530322 0x16c01f406788aa 0xfe0f38343022e 0x180441b80670085)) (q (w 0x1f0448586590f92 0x10e3e387b7001a 0x12fc014871b11f1 0x4c43e686850d1a) (w 0x15429b86590116 0x16e3df87c90f8e 0x1e6c3b486590479 0x66c0c887c9085e))) (q (q (w 0x343e0805b00cf 0x13c425c81d680b7 0x1c6c29f88631296 0x9041578561046a) (w 0x19fc34286890d1a 0x1541e481b70262 0x16043df87c70fd6 0x3dc1888a468117)) (q (w 0x293c096875714a6 0x15434286a10db2 0x64c0bc81b882f7 0x96c4dd84bf0582) (w 0x20dc16585b70b86 0xa413782750a76 0x12b40bd886b055e 0x1fac02a85d7036e))))) (q (q (q (q (w 0x18043df87c7085e 0x22c2c0800d0f82 0xa602187b700b6 0x20b43e089e50f89) (w 0x3401480438c02 0x13c4343812a8053 0x296a02dc4c101f2 0x16c48684b7097e)) (q (w 0x12b4032814a80b7 0x6240c8842f0f36 0x1f04504841f00b6 0x10c3e487bf0792) (w 0x4dc48e405b801a 0x157403f81b31286 0x15f42924065840a 0xac3098117011e))) (q (q (w 0x1e6c2568065026a 0x1da40c48191085e 0x20dc25f80db121a 0x1541e4805b106a) (w 0x180420f87bf0f92 0x1f0400b8a090f52 0x37400680431322 0x1ea401487c1002e)) (q (w 0x5e3bb800d083e 0xa602a83c91219 0x210c015c01d0839 0x3940b740438656) (w 0xc9c291405b80fa 0x343e040658ab6 0xaac08181588117 0x36e503808f83c2)))) (q (q (q (w 0x396461803b1091 0x107c155808f05d2 0x5c047c08b140e 0x18bc2b3852a802f) (w 0x209425f82610b76 0x566136870c8297 0x6ec0fc83110d65 0xfa40ef893e82f3)) (q (w 0xe940bdc42707d6 0x21420cac80b097e 0x202c4128425065a 0x77e2eb8a2c8367) (w 0x1e22094c4ad0251 0x1c1c40f423d94ce 0x96e2568865083a 0x1ea12ec32706f9))) (q (q (w 0x7840a5426183ca 0xc2c3f042758bb6 0x1c22152c35b06b2 0x109442883eb0746) (w 0xec15042b98bb6 0x11419c842a8583 0xb661738484808b 0x297a16fc1b714a5)) (q (w 0x3ec0be42e18002 0xb9e07d804482fb 0x2144213822b1009 0x107215cc5db0572) (w 0x1f1217fc1530dce 0x14d43e943099412 0x2142187c7eb0faa 0x209440584bf1326)))))))) (q (q (q (q (q (q (q (w 0x1aa416b8a52862b 0x13c44b3871b060e 0x41e485390d2e 0x30c3d487c90f7e) (w 0x48c07d84bf016e 0xbfa18ac3150242 0x52c0f38789095a 0x176c059831508aa)) (q (w 0xc8c3d942ff817e 0xdc41b984170686 0xb7c18c431588aa 0x10cc00086cd0d2e) (w 0x1d5c5248339070a 0x1a7c02a85391296 0xc5216fc70f0dae 0x26440048125060a))) (q (q (w 0x20bc20e81530646 0x1343b482df0f7e 0x1e243e487a9095a 0x30c05f80b3001a) (w 0x49617f8683016e 0x541f883050011 0x115418a8417083a 0x255c102806885bf)) (q (w 0x1e4c3d287710342 0x1a41e487be80d3 0x11f41dd82df1436 0x3e409084ef09e2) (w 0xbfc387812501ea 0x2fc31680b3083e 0x23c00b84bf09ca 0x4a43c440698612)))) (q (q (q (w 0x20940a581b903ca 0x49625f80bf0bb6 0x17bc113875f12c5 0x2d403d87030e56) (w 0xef43c284250002 0x180402a8351008a 0x2dc06180bf0bb6 0x623e8581097e)) (q (w 0x1ec2ba824d0b49 0x43d5878b0e96 0xe04097847d0776 0x12fc05f84ef09e2) (w 0x98412984848003 0x1e143b38799008b 0x6dc29b8a5280f7 0x1e8c022876e816b))) (q (q (w 0x291c05a40458f22 0x1164c1807b008a 0x1e74044826105b1 0x3ec09180450f16) (w 0x11f41dd80f501f2 0x19c27784f10002 0x494341869f0e1e 0x274432c845501ba)) (q (w 0xc2425f80690b02 0x2dc06180bf083e 0x343e0808f002e 0x116231852c8003) (w 0x19e40588250571 0x1eda034c53904e1 0x4a2000c7cd0002 0x17cc32789910af6))))) (q (q (q (q (w 0x282400087890f8a 0x60458017017e 0x151439240178f6e 0x19d41e185910b1e) (w 0x3fc1f5407b927e 0x5c3bb4089924a 0x5409d8816802f 0x4144ed408f8036)) (q (w 0x16b413940b58552 0x21ac40584271036 0x37609586850d06 0x37409585b70b51) (w 0x2fc038813081bb 0x3fe134835880e3 0x103c12e85f502c5 0x153c4c8851d0ae6))) (q (q (w 0x239c312412393a2 0x1b8a092c2870b92 0x3e406e4129860e 0x16bc4e389ea81bb) (w 0x222097c54f132a 0x272044c3eb01fa 0x1244d040fd860a 0x904121885e8093)) (q (w 0x18bc115856c8277 0xbd4044807a82c7 0x226064817880f7 0x1472064c33702f5) (w 0x5e61ef838d0712 0x25ba0d0c3ef08f5 0xed40c141b98096 0x89e12284a48307)))) (q (q (q (w 0xa12064c0c90849 0x402121c62911ce 0x199c0a381490672 0xfa42f7848308d2) (w 0x37c12d4101897e 0x2e605c801708ae 0x4920a3c0a9002d 0x9fc4da84a90822)) (q (w 0x3e444800e824b 0x172c4dd83910485 0x1774493841d0b8e 0x12b407381d105ca) (w 0x218c02385c48293 0x1ec12c81d503be 0x3d4080829d0542 0xe9439b808902f6))) (q (q (w 0x19e4035880b104a 0x1c4438787150d52 0x12fc2ed84f10e36 0x21ea023c5d70792) (w 0x160c0b5805700c6 0x6340cc879b0ed2 0xab408f80470312 0x18c069813c808f)) (q (w 0x1da4084816b00ae 0x6240c681990f36 0x171202bc2ad08ae 0x3c40281df004e) (w 0xe94044817b03da 0x19e4035880b104a 0x1c6c388870f0d52 0x11c179805709e2)))))) (q (q (q (q (q (w 0x47c1e484bf0bb6 0x3e2eb81b708ae 0x23c07a883f0459 0xab41cb8009027e) (w 0x10742e583e107de 0x12b406f89c902a6 0x1f243e3800f0f12 0x1edc22b84bf0bb6)) (q (w 0xc3c30088371422 0x12ea007c7bf0f52 0x20944d181951242 0xc2c188806b1016) (w 0x76c4b387110e1e 0x524217805509e2 0xf2400780170eee 0x1f242ed84bf061e))) (q (q (w 0x20dc3d487bf0f8e 0x6cc387400f8c02 0x8cc0f284f101ea 0x4943e688cb097e) (w 0x65c15385e30c8e 0x1f243c487770792 0x3c05c80170f7e 0x51a007c00f0152)) (q (w 0x1f12023c65910e2 0x3e5048047001e 0xe2c27d84710961 0x11e04e816f02ca) (w 0x15e15581030bc1 0x14ac150863d0bc1 0x1c8c2e1822480f7 0x2260db8537061a)))) (q (q (q (w 0x257c513863b1215 0x2a622489ce811f 0x48a05cc5730a51 0xb4c46c40d38cb2) (w 0x162a080c197091e 0xd22081c53d0a6a 0xa7c2b984350f42 0x22ba084c52b0a5a)) (q (w 0x48e2e880cb135a 0x1da2092c2910a55 0x7ca09fc79b031e 0x6dc02a88630452) (w 0x147c10f8134828f 0x18342d586108293 0x5ee24e81a082d7 0x46e08d81150011))) (q (q (w 0x27720c6c5cb1379 0x17417e41958556 0x2d415481e103fa 0x2242df81d880bb) (w 0x120408940b5818e 0x6662dc873e8227 0x21ac035861503f1 0x10720d0c1bb0bae)) (q (w 0x26fc3ec41b38942 0xd220ddc52d0a56 0x193c48a41d186da 0x14a411b857e83bf) (w 0x111c20c41ed8a5a 0x7f602a8a3883f3 0x100446e81990de9 0x87e2e88a4a8333))))) (q (q (q (q (w 0x231a0d9c4530365 0x78a112c36b1402 0x78e2dd85b90b56 0x31c06e422d8c0e) (w 0x8ce19e85b481bb 0x1792091c2d30245 0x19840f9423788a2 0x93624684f28487)) (q (w 0x1472015c0210055 0x740fc42538aa2 0x15fa0fcc3ed0042 0xec412e425b840a) (w 0xfb4470843f08d6 0x14a41db843a84c3 0xecc1db844084d3 0x154330886284e3))) (q (q (w 0x25c0ba809c84e7 0x2fc169826e82eb 0x59c15e816e84df 0xa1e26789d684ff) (w 0x85a0d9c0df0365 0x1eca10bc5bd0b86 0x261c0a18417002a 0x6ce0d584a10366)) (q (w 0x7b41bb83af0465 0x8ec04842338a52 0x33e0678a788477 0x29f215cc46d0b99) (w 0xc07542bd886a 0xf340c7863481d7 0x12fc2e889a6831f 0xb9629c87fa85b3)))) (q (q (q (w 0x8ca17ac0af0589 0xf40e84233867e 0xf613c85290a56 0x29421e84730b99) (w 0x2ac2e640a58146 0x105c20c846f04c2 0x8ea052c3ed014a 0xfb421d40ab8772)) (q (w 0x854131423b888e 0x15fc19f819c842b 0x58e0b18630833b 0x9861338115053d) (w 0x62e24483e30315 0x15fa075c00701d5 0x46c22242fd8472 0xe4c19742ff8646))) (q (q (w 0x16740ec43058036 0x1ac422830d0a7a 0x202c2ed839e8613 0xc5625f84f1104a) (w 0x1c8a089c5cf0225 0xc5e20185c30b7e 0x226218cc3431339 0x88c4b4431b87ee)) (q (w 0x14aa196c1c70a3e 0xa04147887f05fa 0x19ba198c25f036a 0xcce12f82810522) (w 0x79439682390545 0xd2437283308473 0xa8c1d982bb06fa 0x81c003825f0a5a))))))) (q (q (q (q (q (q (w 0x29c1fa83f10b8e 0xa02198c3f7015a 0xaee12f82bb051e 0xcee2b2808d06f9) (w 0x148428f8391065e 0x6d43fc82dd04f6 0xfc42e38207000a 0x9ee1fb80ad07ea)) (q (w 0x9ec15d83310a55 0x1b941a4427b814e 0xecc3ec811506fa 0x1c296852b0546) (w 0x173448c82c30bfa 0x81c104825f04f6 0x147c1c8833a822b 0x1fe413e850f0a42))) (q (q (w 0x45419980d90146 0x17dc15f85fd0586 0x81c13d85cd058a 0xcb4105411584be) (w 0xbf2104c11503ca 0x9f4320851f0aa6 0xa8c14f85cd0416 0x97c05180a70472)) (q (w 0x14ac29683b3022a 0x88c14240a38412 0x2252111c1c70a3e 0x28c111820b054e) (w 0x97c08a82090a56 0x13c287888c8147 0xc64004404f8396 0x88c290801f0a1e)))) (q (q (q (w 0x456051825f038e 0x79c29682a70f41 0x164c178420984be 0x824004427b8a3a) (w 0xa9c02742098146 0xdf2027c25f0412 0xfbc104c25d04a6 0xec15182c30b9a)) (q (w 0x82c12f85270692 0x15cc027884d131a 0x9f6421800884a7 0x79c13e84c304f5) (w 0x13c05182530a5a 0x240e5827c84a7 0x28c29581e704fb 0x72c004429f809e))) (q (q (w 0x88c20685208577 0x190443f85cd038e 0xec11c82a30fb2 0x97c13e81e70a5a) (w 0x71e14f804f0146 0x71c129832104f5 0x9f2027c04f053e 0xd1c4ce41c78146)) (q (w 0xb742b985648447 0xca4142851f06fa 0x7e004801f0986 0x22b400f82bb0a41) (w 0x14a40f281150416 0x71c051825f0a5a 0x159200fc04f0446 0x17340f281c10c36))))) (q (q (q (q (w 0xdf445683f30416 0x147c2878329050a 0x45400481cb0a42 0x88c0e380a304be) (w 0x13c00f8345067e 0x13e1f988fa803f 0x28e2ff837b0afd 0x228208ac4a90c51)) (q (w 0x70612f88970bf6 0x35606a80e30011 0x38e3bd800d0ef9 0x71e3d6800d0f5d) (w 0x72e0fb88b703e1 0x18941c7895914c1 0x17cc321863d0c8a 0x256408a41f18ab6))) (q (q (w 0x14c41a383f900ca 0xa8c43f816103e2 0x17cc0f3801f1432 0x87402940658ab6) (w 0x7c47480f312b2 0xbdc1be806504ca 0x1904151405383ce 0x32c10940658b9a)) (q (w 0x97428e40f382ae 0x1fa40ab878e822b 0x63a0b0c7db0f76 0x1e7c3b681f701f2) (w 0x1eb43e787df0ef6 0xf8c44087b6831f 0x1e9a0c7c18f0eea 0x1e2a0f8c7bd05ca)))) (q (q (q (w 0x84e3e787d702ae 0x1eb43da81570f09 0x1fc40ab87928473 0x84c11c85390fbe) (w 0x55e0b0818f03e2 0x1e4c3f383e30245 0x55a0b0c7df0fe2 0x24c40b83070362)) (q (w 0x147428f8149026e 0x19242af84f909ea 0x994144876b0416 0x73c03282590b92) (w 0x25dc1fc80f10bc2 0x7c2288657140e 0xd1c029837d03ce 0xdc01d80350686))) (q (q (w 0x26ca01ac009008a 0x117c06d803784ba 0xd0c1a3801f006a 0xd600480450076) (w 0xec0f382ad00f5 0x24022803500a7 0x14e0298008808b 0x1dda032c01f1365)) (q (w 0xf8c3db8881018e 0x9640d887c30f82 0x177c4bb89d50a3e 0xe44183801f07f2) (w 0xd1c022837d00ca 0x3aa032c0530012 0x172c0c684150956 0x21fc2af851c80f7)))))) (q (q (q (q (q (w 0x19412e807b0546 0x1141be81e7003e 0x36c02980090076 0x11600483470076) (w 0x14e1cc83930a39 0x8ba032c6570bc5 0x276415081ff04ca 0x1ce02e82a900e6)) (q (w 0x1ca03dc33d06dd 0x8ac472407383c2 0xd1413440939332 0x3c616980f281d7) (w 0x52a079c5d30201 0x175411641018bb6 0x55e2e881988297 0x29fa030c0610011))) (q (q (w 0x98c44980730062 0xc602e81bf038a 0x48a030c26700c1 0x250c1b54073842e) (w 0x48e4c8833d0afa 0x1e6002800700f1 0x6362e982d3104d 0x1ee20c7c3250a41)) (q (w 0x35c4e5406f80de 0x9944f0820a8333 0x7c615b8200838b 0x23ba0ecc3e303b1) (w 0x2d404486f90b82 0x7b2044c0c7036e 0xde41fc40b58692 0x26cc463800503ff)))) (q (q (q (w 0x85e11586b08427 0x4260f082510211 0x2062116c8ab05b5 0x1fda117c0c701f2) (w 0x124098425380aa 0xf1412640498256 0x145c25e84b906ea 0x93625f80928257)) (q (w 0x125208cc3430231 0xe8c1004269866e 0x15c21a884884f7 0x1760df805c80af) (w 0xd8403b80151461 0x7ec4ee824f0436 0xec13181bf00ba 0x23c202ec1e11092))) (q (q (w 0x45203bc20b1232 0x149c32641bf8abe 0x120445a424f8886 0x9f62fc864884c7) (w 0xa6c4ec805d02b1 0x24cc004415983c2 0xa2606388ec850b 0x26dc454801d1365)) (q (w 0x181a14dc4550642 0x165c09b429f8cf6 0x26142dd84ae8553 0x4a420e42b7897e) (w 0x92a094c47d0c0a 0x3340be84ef013e 0x27e0cd804d078e 0x92e3db86b90f19))))) (q (q (q (q (w 0x1d60f3852700e9 0x148428f83270ac9 0x8403642bb839a 0x14e4083875680db) (w 0x41e4c885670792 0x281c2cd81c50211 0x2672084c84d0556 0x24c20e2c1e70582)) (q (w 0x10e02188db0656 0x892160c15f0012 0x1da112c33f064a 0x63c11282130392) (w 0x73c46a801f064a 0xa7431e865e844b 0x139415681050bc2 0x36a16ec2671322))) (q (q (w 0x8c401b40db81ca 0x8140af80a30bf2 0xde00f82bb040e 0x210426d85dd04f9) (w 0x17e439440e58606 0x73405688f68577 0x14842af887f00ee 0xaec1be831d0a3a)) (q (w 0x99c00f8231039e 0xaee2b28134815b 0x10b414e85dd0c91 0x246443f85cb0862) (w 0x93a14ec1cf00ee 0x5cc22f80e507e6 0x136c04e85f9034a 0x5e41be857f0606)))) (q (q (q (w 0x264427283b90156 0xebc1ef409d8006 0x2ac04e80968157 0x1da04ec4e51322) (w 0x11344dc4173839e 0x36c02b82bc834b 0xaac0f088d51092 0x157410e84dc80af)) (q (w 0x87639e829d12d6 0x288a127c29104e1 0x250215ec01f144a 0x4d4105855104ca) (w 0x147449e80a085cb 0x247c17285530392 0xab43bb845f018e 0x7c3db85e10bbe))) (q (q (w 0x1f2c2f487c1109a 0xb9650187cd057a 0x130c13383f50b99 0x28ec45242678446) (w 0x17fc13387c307c6 0x84197820706f2 0x147428f8135060e 0x159c27282e50b26)) (q (w 0x280c3e689910ae6 0x122400f87b70bb2 0xb963e082bd0f96 0x1e6a084c10911a9) (w 0x624491885501f2 0x1fc162820a85ef 0x26cc209816f02d2 0x23444f4407f80b6))))))))) (q (q (q (q (q (q (q (q (w 0x1da417b807f0596 0x1c5c3c48983093a 0x1d7c079868d101e 0x229425f87610eb2) (w 0x1ea42b384470f86 0x26442b9820907de 0x1f2c2f487b70ba6 0x1fe50187cd01a6)) (q (w 0x1da417b80fd0011 0x1e244c1849d0332 0x1d7c079868d0e2e 0x17a445284bf0ec2) (w 0x88c05284c281fb 0x52419580fd0f86 0x164c2cc851d0a3e 0x1ddc3e5807f0bbe))) (q (q (w 0xb9420480d30412 0x21342b387b70f7e 0xaa450187cd0ae6 0x264408487a9003e) (w 0x296148843e80ff 0x235c425833f07e6 0x31c4fe40d3889a 0xfbc14d40fd8ba6)) (q (w 0x1d6442280fd0f82 0xdf406987c3114a 0x2ec37287770f96 0x1f34084807f0266) (w 0x7c3db8a030ae6 0x197a03fc9910ace 0x115448582c10c6e 0x6343c440d38632)))) (q (q (q (w 0xa8c3cd825902f6 0xcd401d80450cee 0xdc16081e7133a 0x177c021863d0c6e) (w 0x1ea402a87b70f96 0x5c06987bf00ae 0x13944c8801f023e 0x23342c440378462)) (q (w 0x147416b853b03de 0x24296832b03aa 0x17740af81c50692 0x7c3db863d0c6e) (w 0x8c43df85390ace 0x5d4397876882d3 0xb5c029889f0a76 0x236c4218013022a))) (q (q (w 0x241f7840b09c6 0x14e40af85cd0c92 0xa3c1458179039e 0x178411883490a5a) (w 0x7c3db805502d2 0x1efc1e480570f52 0x26443e484e501a6 0x17e40df837c822b)) (q (w 0x3943cd41699232 0xd419a803b0cee 0x45400181e7133a 0x73c01b816902be) (w 0x1ea402a841f0462 0x5c06987bf00ae 0x13944c8801f023e 0xde39b8106806b))))) (q (q (q (q (w 0xee3ad875d1176 0xd435e8235006d 0x15401d88a50f9a 0x34c3df80570f52) (w 0x1f244c8856709ca 0x7c08f80170f96 0xde26d8150806b 0x1474109855f00ed)) (q (w 0x3d401b837d063a 0x4b43df87891246 0x1f243d4810701e2 0x1edc3e080c70f96) (w 0xc0c0e78231003e 0x36c02e8180806f 0x227c023403b8556 0x63c00e822500fa))) (q (q (w 0x2b40044047839e 0xb2c3df8319008e 0x10402a87891246 0x1ea401b80f10512) (w 0x1f343cd87690076 0x1c4445289d3033e 0x1a3441282350e6e 0x1be437786f5108a)) (q (w 0xd43e0848901fa 0x1edc08f80170f96 0x1f244c88567003e 0x2743b44035883e) (w 0xca429d821b0da6 0x147c18380150036 0xffc3e481c90a42 0xc43d481330f7e)))) (q (q (q (w 0xb7400481cf083e 0x178432f863d038a 0x139420487c1001a 0xd43bb82ad1322) (w 0xaec0ff80768037 0x197c16e81cf0036 0x1f042f08031001a 0xd43bb82ad0812)) (q (w 0x6e272801f083e 0x6441f283a10999 0x101437b88bd1252 0x1f2c28e8489060e) (w 0x18b414e821d0abe 0x26441bb837f0afe 0x7c3db80c70bb2 0x1543e485390792))) (q (q (w 0x11343df80570f52 0x6c3e184370eee 0x1bdc2dd891e8063 0x21f424483070392) (w 0xf243e087cb118e 0x6a201ac7c90f7e 0x1f042ec8035037a 0x1efc3d485390f6e)) (q (w 0x25cc21740358f92 0x1aa409881cb0312 0xee439d81d50d1a 0x1f642bf85890a5a) (w 0x95c14e853b0352 0x2ac01a81350576 0x26442b384e50062 0x1edc1e487c1018e)))))) (q (q (q (q (q (w 0x1543e48539003e 0x11343df80570f52 0x6c3e184370eee 0x162436d894a8063) (w 0x7b429d8335006f 0x8142bd857d026a 0xf243d485390062 0x7c22687bf00ae)) (q (w 0x1ddc3e489910ace 0xc600d87c3086e 0xcd41e48539006d 0x6740f6853b0f7e) (w 0x8142bd857d026a 0xde3d487c90ace 0xb418382d70325 0x22ec0fe894b00d2))) (q (q (w 0x1cec39a868d0d52 0xb61e480550b12 0x1104138863b0afd 0xee425833f0522) (w 0x82c29d82b50059 0x1ea429c87b7026a 0x147c31b8266805b 0xddc2af857f0a3a)) (q (w 0x1efc02a802d006a 0x17943d480370076 0x31c01888d50bbe 0x159c00f87b70f82) (w 0x10dc3bb87c91322 0xb603f801b0f86 0x15fc0b4873d0581 0xfb446a80eb006e)))) (q (q (q (w 0x10dc3bb802d088e 0x7c00d87c30446 0x1f3a00dc07f1322 0x1eb43ef876d0da6) (w 0x1440fb892e805b 0xddc00180b48063 0x14844638221039a 0x227433f40358a3a)) (q (w 0x1e2413f8189035a 0x1edc3e080c701e2 0x1f2c3df80550a72 0xe5400e80190eee) (w 0x4c0d287c9118e 0x6c411081cd03f2 0x7c21b851d0a42 0xbac2ef865f0f52))) (q (q (w 0xee05487c4806f 0x70c2e584390545 0x18b40e7807710fe 0x1484110803b006e) (w 0xa4422040378a3a 0xa742ef85e50c76 0x179201dc5290a5a 0xec0f682eb049e)) (q (w 0x88401b852d0a52 0xaea01bc51d0a42 0x275402787d9040a 0x14b41a2843906fa) (w 0x177c2f2828d0522 0xbac2f28125003e 0xee01b811b0652 0x11e02782870cbd))))) (q (q (q (q (w 0x17fa027c32906f9 0x173409a82071056 0x2419783f50722 0xa2c023825d009e) (w 0x7c11185df0bca 0x14ac0ae803b006e 0xbac294834512ee 0x242431b87d8808f)) (q (w 0x147c09a8267040a 0xaea028c5df003e 0x1f1432d89bf04b6 0x177c13880510722) (w 0xdc01d804705d6 0x1e2201bc01b003e 0x6b43db87c100e6 0x1443e80750132))) (q (q (w 0xb042e683e107f2 0x2674145837b0772 0x6ec2bf89430146 0x814103821b0fb2) (w 0x196c3e589cd0576 0x177c00f83ff0bca 0x5c32f403b8a76 0xe4401d40478fc6)) (q (w 0x21ac13787888077 0x1edc12581310d0a 0x6240d6877700a3 0xdc403a80410132) (w 0xddc1dc82c110fa 0x15fc4a180a3133a 0x81410387d90376 0x4d40a481b10042)))) (q (q (q (w 0x1f2c01d81370a3e 0xffc2ef80470cb6 0x195c3e2403b803e 0xd201dc5df0076) (w 0xe341fc837302e6 0x14463804306f2 0x147411081cd0026 0x1f8a009c521003e)) (q (w 0x8ba021c0170cb6 0x1ddc3e0879b0996 0x141407781890346 0x173423c84730162) (w 0x241be831b07ee 0xc74192833d06ba 0x1762ed87b70642 0xb041fc800510f9))) (q (q (w 0xaec10385ff0b9a 0x1741a4837706f6 0xa4414580470f86 0x14a44bb83a703ce) (w 0x10c009803b0a56 0x7c1ff85df0bca 0x205c07887888027 0x140c27e802d030a)) (q (w 0xa2c14b82930bc2 0x14ec10d85cd012e 0x81c1fc851f0bfe 0xaec0028021002a) (w 0xc1c1978a3f060a 0xdec1d583b50762 0x1164520803506ee 0x14a400f87b708a2))))))) (q (q (q (q (q (q (w 0x4c3e2852b03ce 0x10e1d98a408077 0x1d9411c86d302c1 0x61440b80f10f7e) (w 0x178428184fd005a 0xa2c14b8293012e 0x173429d821b04b2 0x5405183f90a3e)) (q (w 0x28fc10380050042 0xebc1dc82bb10fa 0x7941bb837b076e 0xc1c3db852d03da) (w 0x114400f8035060a 0xe4415d401588b2 0x543ec8205026a 0x1f1400f8459006a))) (q (q (w 0x563e580130076 0xc43e83790089 0x25dc1188043000e 0x9f2003c45908a2) (w 0x6b43b6402189a2 0x4c410880c70496 0x7bc353868b02b6 0x6243db80550a72)) (q (w 0x1f243bb87a90f7e 0xe3c1c481b10a0e 0x157c28e851f060e 0x116422886491232) (w 0x1a8c3b9402d8cae 0xc402840358f82 0x147c0d88035027e 0x26cc04a81670722)))) (q (q (q (w 0xfe40028079014e 0x135c2e68091015e 0x13dc27a863f09f2 0x841be8053005a) (w 0x26740ea828b051e 0x27e432b80070a5a 0x73c3e2845108b2 0x4c00a823112ee)) (q (w 0x1edc00d87cb006e 0x1e01b87c3003e 0x4c003845b0f89 0x1f8a003c01b006e) (w 0x116c20487c1001a 0x8600b87c2802b 0xdc0098007002a 0xaf2003c01b003e))) (q (q (w 0x274409780bb1416 0x4e00f86590a9e 0x43200ac4510f89 0x15406384cb0bb6) (w 0x1f343cd87c301f2 0x1ea43bb87c10f7e 0x60c05c402d8f6e 0x53c13f849909ea)) (q (w 0xf8c0398789047a 0x5c43db87c10f86 0xd62fe81b48063 0x112401682fb0061) (w 0x82c3e2845908b6 0x14ec2a98019003a 0x7c28e85211366 0x4c3e5884d1406))))) (q (q (q (q (w 0x1b40504019802a 0x165401e401d8a3e 0x197422484fb0a02 0xdf41478034805b) (w 0x74402f83b70a5a 0x7c13f8507007a 0x132c06e40318006 0x1f043e6879b0f86)) (q (w 0xb2c02f81a30eee 0x1e2201ac1890f6e 0x1f043cd87c30182 0xe9c14881870eee) (w 0x2e42b983b50a56 0xbd42fe82c3009e 0xdec520852c806f 0x173416483f9051e))) (q (q (w 0x13e401a816d006e 0x116c0098a030062 0x99451f83050dba 0x15441978003000a) (w 0x154c10582f5005a 0x213400f865d003a 0xae2016c44908b2 0xafc0b240318bfa)) (q (w 0xc41fc84b511e2 0x1417a802d09fe 0x82c51f832f04ca 0xc1400e85530aa2) (w 0x7c22c84490cba 0x643e28013109a 0x27043e24013802a 0x1e00d80070026)))) (q (q (q (w 0x15c0ac831900c1 0x1c155870d0212 0x278c10a8194800f 0x14ac12883b306ca) (w 0x23540f082ab1092 0x212421a80da8027 0x23541558a2b002b 0x541504019940e)) (q (w 0x5646a81e10556 0x4c00a801904d9 0x1092009c1e10a56 0x245c0a540199222) (w 0x68436c87568037 0x14cc02583110186 0x279c09088dc803b 0x89a00fc4890bd2))) (q (q (w 0x4a2016c2450e32 0x1ac3a282af0166 0xbc4a54031836e 0x1a8436c88630326) (w 0xd60db80550a6a 0x76c25f814510bd 0x26bc0cc8008806f 0x17ac25c88128077)) (q (w 0xb3c120885e807b 0x2574185833705aa 0x231445f8811007a 0xf2429a848f032e) (w 0xf62e7853d00aa 0x1cac4d185db0add 0x1c54332880b0e6e 0x230427883370e1e)))))) (q (q (q (q (q (w 0x6ca021c0550792 0x1bac169878901be 0x1edc35787a90eee 0x1e5a022c0131162) (w 0x1fd440186ff0356 0x1e02023c7b700de 0xb2c02387790dfe 0x237c140898b0362)) (q (w 0x1edc032825f0f82 0x224c4348008808f 0x97c02380e101a2 0xac40ec404784d6) (w 0x14f43d487bf0a6a 0x240c36987688097 0x2403187a90f7e 0x50c4c3813d020a))) (q (q (w 0x12c05980cb14d2 0x1f0429e80470f6e 0x21c0228013000e 0xcc00440478eee) (w 0x1e2439c8141019e 0x9da019c10f14d2 0x12e0db86e30e42 0x12c3db806510e9)) (q (w 0x43c46b89030066 0x1ddc3e185350216 0x14f400980070f52 0x1abc02380450f82) (w 0x2542019c0070f8e 0x1ac18482030166 0x1dda022c30d0baa 0x462019c03308b6)))) (q (q (q (w 0x1c74004404787b6 0xf6c19f811909b2 0x10452781928097 0x31c18b830706e6) (w 0x12c3e181b70a6a 0x1efc22c876907b6 0xabc34286a1044e 0x14d40db80890562)) (q (w 0x174c16687a9018e 0x1c00987c70a7a 0x1bac3d4404b8066 0x1c00987c70096) (w 0x15402387be8097 0x16c00480250326 0xc435082270ed2 0x14f437582cb059a))) (q (q (w 0x6643e381b70a6a 0x12c3e084a108a2 0x1b8a012c0070066 0x1a8403582af05f2) (w 0x940d68769044e 0x14f43e084510942 0x1f1c0db85350096 0x4c3d480070066)) (q (w 0x39c015898a804b 0xa9c22882830942 0x1bfc3e6402b84be 0xc043e387bf0f82) (w 0x6c416582db1062 0xac12f88df0502 0xaca023c2a70f2a 0x1efc3e08055008a))))) (q (q (q (q (w 0x35443480f50f8e 0x1ea418780470166 0xa9c12f87950056 0x4c00380250f6e) (w 0x6c3a940258066 0x1e243e0853d0926 0x9401987c70f7e 0xa9c3ca8007061e)) (q (w 0x6c22888b08037 0x1bc4385897a8037 0xa9c01c8869022e 0x25fc307402b84be) (w 0x21e439087510a32 0x124c0f187530dea 0x173c3d587ad061a 0x1eac29e8533046e))) (q (q (w 0x1e5400d87b10f0a 0xcc0098007054e 0x1bac3e3401b804a 0x1c3d4878905a6) (w 0x6c3db80250026 0x1f6c04487d08037 0x960e387e501c6 0x1f1c3e080890f7d)) (q (w 0x5c17680248067 0x4c0038a7b0f6e 0x1f2c32d89f70136 0x6c3e58a090036) (w 0x21844cf80088037 0xa9c45582db0e26 0x6c3e4402584be 0xe611481d68037)))) (q (q (q (w 0x46c14240458a8e 0x12b40a98467008f 0x1a3417b816e8097 0x8c41be873b0102) (w 0x159c3e683ef0b12 0x16cc4c880370836 0x11f42468603060e 0x80c28a81130166)) (q (w 0x1ac40782af0e8a 0xb43c480350ed2 0xf416582cd05a2 0x1f043e586eb0a7a) (w 0xf2402a80890002 0x1efc3e185d7036e 0x1edc15687c90f8e 0x1abc003830f054e))) (q (q (w 0xde13482a4805b 0xb6009802d0f51 0xb7a027c0130f51 0x13bc278847d0776) (w 0x5f4336812a80a3 0x126024812a80a7 0xec191807b10cd 0x1e6c01f817f0012)) (q (w 0x20bc02080490322 0x27f452781930f82 0xac434286a10e22 0x175c016834b055e) (w 0x1bac1698789059a 0x1f2c29e872f0ed2 0x1f0c00087c90a6a 0x1c3e381b7055a)))))))) (q (q (q (q (q (w 0xee02782a70f6e 0x5ec11f894f0011 0x1e6c0f9803f02fe 0x14c0c48191024e) (w 0x197c34286a10e22 0x20bc485803110b6 0x31c06180b70f82 0x1e243b4803b0166)) (q (w 0x1bac29e82d30e5e 0x6dc29a80010f96 0x6c00387c70f86 0xa9c3db82ad0f92) (w 0x1abc027802d0696 0x1cf42268232805b 0x1f0404487bf089a 0x4c00387a90f8e))) (q (q (w 0x1abc01682a70f6e 0xfb4223804a8063 0x12dc01487be8077 0x48a020c815088a) (w 0xa41be87bf05fe 0x119c262849b0952 0x2fc020811b12a6 0x4c3d487cd0f12)) (q (w 0x111c15387b70f92 0xc401d842f07da 0xc40ef86af005a 0xb3401a4029805a) (w 0x6dc375853d0e8a 0xc63e387bf0f96 0x11c06b842f0081 0xb8c23380b30236)))) (q (q (q (w 0x23c187803108fa 0xa43d4844707da 0xa9c3db802d0d5e 0xc600380130f92) (w 0x122414f85bb02ad 0x6dc29a80c70a7a 0x1f1c3e087cb0bae 0x1c3d480310077)) (q (w 0xa9c3db87c90026 0xca018c0290d5e 0x1edc00389151386 0x197c357802d054e) (w 0x1ea4014801b0062 0x10dc3bb40298026 0xc601485e4805b 0x1efc04480850f6d))) (q (q (w 0xa446b802d083e 0x1c3e3804f000e 0xb601884470f82 0x90c114802f1115) (w 0xf2402a80ff04e6 0x1c3e3402f836e 0x56c08980368063 0x294c35086a7101e)) (q (w 0x3dc07d866b0d36 0xf2401687c300aa 0x1f240db853d003a 0x11e01687c28083) (w 0x16cc01b880d0191 0x139c28a8113016e 0x1ac4078745055e 0x175c0db8035005e))))) (q (q (q (w 0x14f400e80550792 0x11c37582cd05a2 0x1f2a00ec7c90082 0x1f0c08f826b0002) (w 0xc3c0168031003a 0x1dda000c7bf000e 0x43e080290106 0x1f2c00687c28003)) (q (w 0x1efc00087c7129a 0x600387c9005a 0x34043803b0efd 0x363f282e90fba) (w 0x5e3e58087002d 0x12240ab80c70df5 0x11c0db853507c6 0xb4000800d0a7a))) (w 0x1f0400387c90052 0x5c014800105d2 0x9ac0148001008e 0xc0130f52)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16106922037),(3,229),(7,9335079439123485098071),(8,2097192),(9,1966249),(10,13423329449),(12,29319919527919614054105110),(13,1966305),(15,2576175537318159710240412784599063),(16,139102583685272),(17,13356032097),(18,12148007069),(19,6937316980619277223369842771656711),(20,16107642977),(21,76776087731462334326210695),(22,16107888737),(25,8412670170687277965337),(28,27204041017111690512572455),(30,2535581005434293304408522434519065),(31,110511590088839),(33,10323059695463805948791818212837465993289620725764),(34,1393962649486692437592201052945727788102770720),(38,10330613552982870114321),(40,106393331344367663115386912),(44,92918531629193),(51,1022576859976990930252540854276),(56,18135842811238431550808072),(65,14295695513),(66,8412530502476195242009),(69,16980279383),(70,16174932169),(73,115457101809206639326847023),(79,58491711198739650542549684636767887364),(82,7969961829224420941991),(94,1823973793681547270),(98,12544240884268098854917),(102,10330613552982870097937),(118,57732997103667068974366868),(121,37783433305411991298613273),(126,102763306790158905553362969),(128,1860077914092740695),(129,111225787599531549271654441),(156,89466672318906876014436360),(157,34155475169369098174210089),(163,732891939054826197901163962393),(166,101166613782678),(170,2097176),(171,2535568626940742411793932958859284),(177,945896811412547767347884834894),(181,1711436585126035516),(187,16174268513),(191,117108659953811),(197,37783285731455555479003161),(204,990910679572783251),(211,11363757363134139375652),(215,162181857787948),(220,99135754586070623149301765),(224,101167217688724),(233,76775202121113060097900676),(238,132504440135849),(245,14020088513049064284205),(248,33854018477709390057422892),(250,132505581248678),(256,4132570614954423861292),(263,14020088513049668231213),(267,1819515276581355564),(268,287231409033736142291944996884),(271,309521886043794948981476966473),(273,1761415),(278,6973698021711395676317),(285,122060220833990),(289,257506036793989633953746829320),(291,4132331908230449299472),(292,64684320552938737102938245),(294,115457101809206639528173615),(297,240188780772654411993527296020),(304,118209849376915),(305,309518863839908363001574031406),(308,99135754568063921825587208),(313,250085952787394322802864758806),(314,1860079563360182359),(316,17181712585),(317,4132570611106133164076),(324,4612122914324513988633),(332,250093207855174734044971270217),(347,314472436869247950683319304214),(355,38388006895679902000398389),(364,314474552489432276285918461972),(365,103915996954781),(368,732891936841050256625734041604),(371,3468379739159299039239),(372,14295834808),(375,9408969982265559056532),(376,2097333),(391,1080989268317118505),(394,124834577955048838641868832),(416,972895731106521223),(433,1153054003207970897),(449,99135754491495030974652441),(462,13577312604388730724423),(499,8892303531561723240583),(516,1745049),(530,1540282755446259734),(535,85768416796697),(539,1761433),(551,8265096218106393722967),(563,990910679573217413),(599,314473646569853338256736239648),(620,972891882211819653),(675,37783433323428041827393568),(728,8265105231903792111768),(758,14020088509750529450013),(803,1148557008502694056),(817,12987070831177568067609),(827,3579060201952221798408),(828,3547445),(850,14430150840),(852,3547433),(855,1515544),(878,16175079608),(905,12617949317),(907,3514721),(910,118761685827731),(911,3449189),(923,3481969),(938,3137877),(1014,1368104),(1020,104465954152598),(1022,1646616),(1023,12618104422856248696854),(1028,12544240884268099321929),(1029,3383639),(1031,3416445),(1033,309521886338974382107604516896),(1042,3383679),(1047,14563311688),(1054,314473646569911886701293961248),(1063,3449173),(1073,89464237222577360865640456),(1075,121510330744989),(1084,3514709),(1093,261234070108037126),(1099,828761849185280148),(1106,14093884498193632993367),(1107,140200082030767),(1116,3449175),(1130,1769641),(1132,309521886338924840862301519904),(1135,12148048020),(1178,7859141737249454276765),(1203,257520848090832965900827885576),(1204,12617949348),(1210,68916741670855888258367620),(1217,12986944728737324933137),(1218,292183169190877664491052728342),(1221,68915560935102388437680260),(1224,1949793),(1228,14093884498192559169598),(1229,972895731307823239),(1232,1842020078028251140),(1234,118211460276420),(1237,37783285731457754636484630),(1239,8117540287063193264261),(1266,17181712597),(1273,139652339409046),(1278,102763306875732796166021140),(1283,2097321),(1287,118761685950599),(1303,828759099802173573),(1313,89464347903039054343864345),(1319,10330568516986596392967),(1321,89471357805394803795492870),(1329,8892159398779313856648)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1465863 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x151c18884810085 0x12fc2f489671026 0xf2402a853d0b9e 0x1efc3e387cd0f96) (w 0x1ddc174800f061e 0x3640158008801b 0x5e12f898b01ce 0x474012842f0eed)) (q (w 0x1400180e90382 0x3c041800d002e 0x1df2001c2e90f52 0x1ea400180850106) (w 0xbc4045865e8007 0xe3db80030f86 0xa040d880b302ad 0x40a002c25f12d2))) (q (q (w 0x12e432685670276 0x10a43ff839d096e 0x3d428a82b50b66 0x3b417781b10416) (w 0xc4c46f88970382 0x1cdc4fe83fd0166 0x1d3c405884f0e3e 0xb6c0b587470e9a)) (q (w 0x14d429e80050596 0x12242e883e304be 0x1f2c12f88a70f8e 0x1efc01e8788800b) (w 0x24d420487c70eee 0x97c45387c105d2 0x1f2c3d48647000a 0x1edc00187c30c8e)))) (q (q (q (w 0x1c014802d0002 0x63e4801b0026 0x6000801b0f89 0x4b452780f705c1) (w 0x1601987768007 0xbc43db800d8f52 0x279413c82ab055a 0x1b7400380010cba)) (q (w 0xa62007c7c50002 0x222a009c3e3097e 0x218c0d38027041e 0x203c45c81471486) (w 0x1d643ad86a90cf2 0x6dc29b85cf0ec2 0x151c131401780aa 0x2294126831509de))) (q (q (w 0x20942f484bf0bb6 0x6e3a887170e8e 0x31c3e682d90f85 0x1d54452401d8912) (w 0x31c3e687c313fa 0x9e3e086af004b 0x8e00780230149 0x1edc00384470019)) (q (w 0xab42ef8a0705e2 0xbc401040298bc2 0xa43e585e1055a 0x113401087ca8053) (w 0xab42ef82f10052 0x113400640218bc2 0x281c00387c3088e 0x1edc2f082ad0bbe))))) (q (q (q (q (w 0xd8c00f402985e2 0xf8c00e80250432 0x107c2e98489018e 0x20bc00fc4bf0c5a) (w 0x177c010802902aa 0x400782f10f6e 0x1aa409c81008057 0x19a016c6e10dae)) (q (w 0x1cc4004800b1342 0x2094080816303ce 0x91a005c5db097e 0x69c4c1802f841e) (w 0x1adc38781471486 0x9a400587470d3e 0x6dc29b817f005a 0x1f0402a87c70f12))) (q (q (w 0x174c2c080070056 0x7c2f484bf01e6 0x1edc010802902aa 0x1e6c000800f05e2) (w 0x5dc000402b8022 0xae0158031801e 0x9cc33b80390485 0x6dc2a380550a6e)) (q (w 0x444d587c7105e 0xc42f485db003e 0xac26080f90322 0x177c010802902aa) (w 0x400382f10f6e 0x1141394011801e 0x3e40c882431356 0x7e0db853700aa)))) (q (q (q (w 0x294c0d3820f035d 0x1a7c35b81471486 0x1e6c0bf800b0e8e 0xce40798789003e) (w 0x173c25f85db066e 0x6dc29b80550bd2 0x15cc4338788803f 0x2429780f308ce)) (q (w 0x1c744cd8023096e 0x7c3e183ed0476 0x17a43e38581066a 0x177400786590f96) (w 0x4415387b7000a 0x1c08f834b0002 0xa643384668043 0xa400480d712e9))) (q (q (w 0x10bc16980708057 0x1a7c00140318f12 0x4040dc80038d06 0x283c05987c3005a) (w 0xa4015897503ce 0xd2c00285dd0a6e 0x6dc0188021023e 0xa9c3db80070f8e)) (q (w 0x4432c87cb00aa 0x2292014c00f0002 0x1f0c2b385db002e 0x1f1c1f083ed1322) (w 0x3c32c87cb0bd2 0x4415387b7000a 0x1c08f834b0002 0x2c0598002802f)))))) (q (q (q (q (q (w 0x1e6c183817f0832 0xb433b83570372 0xe0db853700aa 0xc3e1802303e9) (w 0xc400b80290736 0x1edc00281b70042 0x1f1c2c082a70bba 0x19643e585e9000e)) (q (w 0xd2c08f80010022 0x262a001c055001e 0x39c49a81c10492 0xb5405e8216800b) (w 0xb9c12984af0bda 0x123c00d88d9107a 0x17a42e78789085e 0x1200bc5db097e))) (q (q (w 0x69c017400584be 0x1a7c35b81471486 0x1e6c0bf800b0e8e 0x9a41c186770796) (w 0x1edc0db802d003e 0x1a943e18017000a 0x1f2c2f485cf0b02 0x7a4007811f0cb2)) (q (w 0x443e3853700aa 0x1600180070002 0x343db844f0109 0x13940038003000a) (w 0x7a41a5811f001e 0x44449a81d28007 0x7ec517805903ba 0x109412a8a63066a)))) (q (q (q (w 0x198c45c87690f12 0x2664387875b1306 0xa5407a8275097e 0x544f987c305e6) (w 0x1f2c32a80070d4a 0x1fb4007834b0cb2 0x4400187a90556 0x13942d840058002)) (q (w 0x28bc004400b801e 0x44c882230b36 0xaac1308011001e 0x1ea43f680050016) (w 0xe08f834b0006 0x1664004831f1349 0x2644111808d06fa 0x4008800f07e6))) (q (q (w 0x16226833f0e3a 0x16642f280230a5d 0x141a0800909b2 0x44226833f0e3a) (w 0x31404f40058002 0x1a0c377870f0f52 0x45c080876913e6 0x1f1c32a81e7007e)) (q (w 0x62c3cd8489000e 0x19643e5800f0bb6 0xc3df80050f86 0x932005c0010022) (w 0xe8c10086ef104a 0xa24168800d859a 0x1edc163802701fa 0x16042f285db054e))))) (q (q (q (q (w 0x1c3e385cf0caa 0x1f0c32c87cb001e 0x1f0400187bf000a 0xa2200ac0010022) (w 0xb1c07e8025001a 0x1d544fe400d8bb6 0x70417980b31332 0x83400687b70ff2)) (q (w 0x8b2006c4bf029a 0x1edc217871304be 0x44400e89850012 0xf8c244865501ea) (w 0x1f2c007818b0f36 0x400887c30cb2 0x2c00a85dd001a 0x16043e0818b0f36))) (q (q (w 0x1c3e385cf0caa 0x3c25f86590f96 0x1efc00287c30bb6 0x2e00080110006) (w 0x364d7808d10cd 0x66c06680b300a1 0x4043b486830e1e 0x5fc00481e7007e)) (q (w 0x1e2400688d50f52 0xba415387b701e6 0x3c00287c3097e 0x115432c87cb0bd2) (w 0x4400187bf0016 0x1a0c02640158002 0xd0c1f381010ed2 0x8ac13d401783ce)))) (q (q (q (w 0xadc00c81eb059a 0x66423e860b107a 0x64400d80170012 0x3400a879b01f2) (w 0x1ea43db80f30f12 0xba422a88d5054e 0x1f0c25f85db0016 0x160400187bf000a)) (q (w 0x1c3e385cf001e 0x4432c87cb0bd2 0x163fe80038002 0x229404981f10c15) (w 0x21e441287511332 0x87c40485490dde 0x176c00983e3077a 0x12242f485cf097e))) (q (w 0x2421b87c28013 0x20c3e080050f7e 0x1f2c00186af0eee 0x3c2c080070f8e) (w 0x1f3400080110cb2 0x80110caa 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h32 h44 h64 h96 h113 h115 h116 h122 h124
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u115 Z3027 115) 121) 124)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u91 := (R (R (R Z4050 u27 27) u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u53 := (R (R Z4073 u32 32) u96 96)
  have u117 := (R (R Z4074 u32 32) u96 96)
  have good : Claims4 f s1465863 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R Z1041 u116 116),(R Z2140 u44 44),Z3158⟩,⟨Z288,(R Z1337 u122 122),Z2332,Z3424⟩,⟨(R Z533 u27 27),(R u91 Z1597 91),Z2479,Z3721⟩,⟨Z773,(R u37 Z1907 37),Z2859,Z3939⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1109 85),Z2188,Z3204⟩,⟨Z429,(R (R u91 Z1392 91) u123 123),Z2368,Z3509⟩,⟨Z566,Z1752,(R (R (R Z2591 u113 113) u116 116) u122 122),Z3780⟩,⟨Z805,(R u37 Z1969 37),(R Z2907 u116 116),Z3971⟩⟩,⟨⟨Z141,Z1189,(R Z2221 u123 123),Z3252⟩,⟨Z472,(R u85 Z1484 85),Z2389,Z3570⟩,⟨Z616,Z1800,Z2766,Z3861⟩,⟨Z923,Z2019,(R u57 Z2927 57),(R (R Z4068 u32 32) u96 96)⟩⟩,⟨⟨Z177,(R u121 Z1268 121),Z2276,Z3317⟩,⟨Z499,Z1543,Z2429,Z3660⟩,⟨Z705,Z1848,Z2799,Z3886⟩,⟨(R u115 (R u91 Z971 91) 115),Z2064,(R u124 (R (R (R Z3100 u116 116) u122 122) u123 123) 124),Z4122⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1066 85),Z2144,(R Z3180 u64 64)⟩,⟨(R Z298 u69 69),(R u91 Z1368 91),Z2341,Z3436⟩,⟨(R u91 Z544 91),Z1723,Z2486,Z3746⟩,⟨Z777,(R u101 Z1932 101),(R Z2880 u64 64),(R (R Z3946 u32 32) u96 96)⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1130 21),(R Z2194 u44 44),(R Z3209 u122 122)⟩,⟨(R u65 Z443 65),(R u91 Z1428 91),Z2372,Z3515⟩,⟨(R Z587 u44 44),Z1757,(R (R (R u115 (R Z2641 u113 113) 115) u116 116) u123 123),Z3818⟩,⟨Z814,Z1983,(R u57 Z2914 57),(R (R Z4019 u32 32) u96 96)⟩⟩,⟨⟨Z155,Z1214,(R u124 Z2255 124),(R Z3260 u123 123)⟩,⟨Z476,Z1496,Z2399,Z3613⟩,⟨Z625,(R Z1813 u97 97),Z2771,Z3874⟩,⟨Z928,Z2028,(R u121 Z2941 121),(R (R Z4075 u32 32) u96 96)⟩⟩,⟨⟨Z181,(R u121 Z1280 121),Z2299,Z3322⟩,⟨Z505,(R Z1547 u96 96),Z2450,Z3668⟩,⟨Z720,Z1859,Z2814,(R (R Z3903 u32 32) u96 96)⟩,⟨Z989,(R u57 Z2076 57),(R u57 Z3106 57),Z4131⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u21 Z1081 21),Z2156,(R Z3184 u64 64)⟩,⟨(R Z352 u69 69),(R u91 Z1375 91),Z2346,Z3451⟩,⟨(R u91 Z550 91),Z1728,Z2560,Z3759⟩,⟨Z784,(R u101 Z1937 101),(R Z2885 u64 64),Z3953⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1159 85),Z2200,(R Z3234 u64 64)⟩,⟨Z455,(R u124 Z1436 124),Z2376,Z3524⟩,⟨(R (R Z591 u28 28) u44 44),(R Z1761 u97 97),(R (R u115 (R Z2646 u113 113) 115) u123 123),Z3825⟩,⟨Z883,(R u101 Z1995 101),(R u57 Z2919 57),Z4026⟩⟩,⟨⟨Z159,Z1221,(R u124 Z2261 124),Z3292⟩,⟨Z488,Z1518,Z2411,Z3645⟩,⟨Z648,Z1825,Z2791,Z3878⟩,⟨(R Z932 u81 81),Z2043,(R u57 Z2952 57),Z4104⟩⟩,⟨⟨Z186,(R Z1310 u28 28),(R u101 Z2311 101),Z3331⟩,⟨Z509,(R Z1552 u96 96),(R (R Z2460 u44 44) u64 64),Z3708⟩,⟨Z724,(R Z1869 u116 116),(R u115 Z2837 115),Z3914⟩,⟨(R Z1014 u28 28),(R u121 Z2100 121),(R u57 Z3118 57),Z4163⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u85 Z1105 85),(R Z2167 u122 122),Z3192⟩,⟨Z403,(R u91 Z1384 91),Z2359,Z3501⟩,⟨(R u91 Z557 91),(R Z1737 u33 33),Z2567,Z3763⟩,⟨Z792,(R u101 Z1941 101),Z2893,Z3963⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1170 85),Z2211,Z3241⟩,⟨Z463,(R u21 Z1455 21),Z2383,Z3564⟩,⟨Z612,Z1774,Z2666,Z3830⟩,⟨Z899,(R u101 Z2000 101),(R u57 Z2923 57),Z4038⟩⟩,⟨⟨Z173,Z1235,(R u124 Z2266 124),(R u124 Z3301 124)⟩,⟨Z495,(R Z1524 u32 32),Z2421,Z3653⟩,⟨Z671,(R Z1843 u44 44),Z2795,Z3882⟩,⟨(R u91 Z967 91),Z2051,(R u57 Z2956 57),Z4113⟩⟩,⟨⟨Z191,(R Z1314 u28 28),(R u101 Z2322 101),Z3339⟩,⟨Z519,(R (R Z1574 u27 27) u32 32),Z2468,Z3715⟩,⟨Z761,(R u101 Z1891 101),(R u115 Z2849 115),Z3928⟩,⟨Z1036,(R Z2112 u97 97),(R u121 Z3143 121),Z1036⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z2141 u44 44),Z3168⟩,⟨Z290,(R Z1338 u122 122),Z2333,Z3432⟩,⟨Z539,(R u91 Z1598 91),Z2480,Z3722⟩,⟨Z774,(R u37 Z1909 37),Z2862,Z3940⟩⟩,⟨⟨Z87,(R u85 Z1111 85),(R Z2191 u44 44),(R Z3205 u122 122)⟩,⟨(R u65 Z434 65),(R (R u91 Z1393 91) u123 123),Z2369,Z3510⟩,⟨Z567,Z1753,(R (R Z2592 u113 113) u122 122),Z3783⟩,⟨Z807,(R u37 Z1970 37),(R Z2908 u116 116),Z3973⟩⟩,⟨⟨Z149,Z1195,(R Z2222 u123 123),Z3257⟩,⟨Z473,(R u85 Z1488 85),Z2390,Z3598⟩,⟨Z617,(R u115 Z1801 115),Z2768,Z3866⟩,⟨Z924,Z2023,(R u57 Z2928 57),(R (R Z4069 u32 32) u96 96)⟩⟩,⟨⟨Z178,(R u121 Z1271 121),(R u37 Z2278 37),Z3318⟩,⟨Z502,Z1544,Z2430,Z3663⟩,⟨Z715,Z1849,(R Z2802 u117 117),Z3895⟩,⟨(R u115 Z972 115),(R u57 Z2067 57),(R u124 (R (R Z3101 u122 122) u123 123) 124),Z4124⟩⟩⟩,⟨⟨⟨Z35,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2145,(R Z3181 u64 64)⟩,⟨Z331,(R u91 Z1369 91),Z2342,Z3437⟩,⟨Z545,Z1724,Z2487,Z3752⟩,⟨Z778,(R u101 Z1933 101),(R Z2881 u64 64),Z3949⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1144 21),(R Z2195 u44 44),(R Z3210 u122 122)⟩,⟨(R u65 Z446 65),(R u124 (R u91 Z1429 91) 124),Z2373,Z3517⟩,⟨(R (R Z588 u28 28) u44 44),Z1758,(R (R (R u115 (R Z2642 u113 113) 115) u116 116) u123 123),Z3820⟩,⟨Z816,(R u101 Z1985 101),(R u57 Z2915 57),Z4022⟩⟩,⟨⟨Z156,Z1215,Z2256,(R Z3262 u123 123)⟩,⟨Z478,Z1500,Z2401,Z3620⟩,⟨(R Z642 u5 5),Z1818,(R Z2776 u53 53),Z3875⟩,⟨Z929,Z2029,(R u121 Z2944 121),(R (R Z4077 u32 32) u96 96)⟩⟩,⟨⟨Z182,Z1288,(R u101 Z2304 101),Z3325⟩,⟨Z506,(R Z1548 u96 96),(R (R Z2456 u44 44) u64 64),Z3670⟩,⟨Z721,(R Z1865 u116 116),Z2815,Z3906⟩,⟨Z1005,(R u57 Z2080 57),(R u57 Z3111 57),Z4144⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u21 Z1085 21),Z2158,Z3186⟩,⟨Z400,(R u91 Z1378 91),Z2348,Z3458⟩,⟨Z551,Z1729,Z2562,Z3760⟩,⟨Z786,(R u101 Z1938 101),Z2887,Z3957⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1166 85),Z2201,(R Z3235 u64 64)⟩,⟨Z459,(R u124 Z1440 124),Z2377,Z3525⟩,⟨Z598,(R Z1763 u97 97),Z2659,Z3826⟩,⟨Z894,(R u101 Z1996 101),(R u57 Z2920 57),Z4030⟩⟩,⟨⟨Z160,Z1224,Z2262,Z3293⟩,⟨Z489,Z1519,Z2415,Z3649⟩,⟨Z650,(R Z1839 u44 44),Z2792,Z3879⟩,⟨(R Z934 u81 81),Z2044,(R u57 Z2953 57),Z4106⟩⟩,⟨⟨Z187,(R Z1311 u28 28),(R u101 Z2316 101),Z3333⟩,⟨Z511,Z1553,(R (R Z2461 u44 44) u64 64),Z3710⟩,⟨Z755,(R Z1870 u116 116),(R u115 Z2838 115),Z3918⟩,⟨(R Z1015 u28 28),(R u121 Z2102 121),(R u121 Z3132 121),Z4164⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u85 Z1106 85),(R Z2168 u122 122),Z3193⟩,⟨Z404,(R (R u91 Z1389 91) u123 123),Z2361,Z3505⟩,⟨(R u91 Z558 91),Z1749,Z2586,Z3764⟩,⟨Z795,Z1958,Z2894,(R (R Z3966 u32 32) u96 96)⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1171 85),(R Z2217 u123 123),Z3245⟩,⟨Z469,(R u85 Z1475 85),Z2385,Z3566⟩,⟨Z613,(R (R Z1788 u33 33) u51 51),Z2753,Z3832⟩,⟨Z903,Z2011,(R u57 Z2924 57),Z4040⟩⟩,⟨⟨Z174,(R u57 Z1242 57),(R u124 Z2268 124),(R u124 Z3302 124)⟩,⟨Z496,Z1532,Z2424,Z3654⟩,⟨Z694,(R Z1844 u44 44),Z2796,Z3883⟩,⟨Z968,Z2055,(R u57 Z3011 57),Z4114⟩⟩,⟨⟨(R Z270 u5 5),Z1325,Z2325,Z3341⟩,⟨Z521,(R u91 Z1591 91),Z2472,Z3716⟩,⟨Z766,(R u101 Z1895 101),(R u115 Z2850 115),Z3929⟩,⟨(R Z1037 u116 116),Z2117,(R u121 Z3144 121),(R Z1037 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1060 85),Z2142,Z3178⟩,⟨Z293,(R Z1339 u122 122),Z2335,Z3433⟩,⟨(R u91 Z541 91),(R Z1603 u96 96),Z2483,Z3724⟩,⟨Z775,(R u37 Z1910 37),Z2863,Z3943⟩⟩,⟨⟨Z88,(R u85 Z1112 85),(R Z2192 u44 44),(R Z3206 u122 122)⟩,⟨(R u65 Z440 65),(R u91 Z1423 91),Z2370,Z3512⟩,⟨Z570,Z1754,(R (R Z2593 u116 116) u122 122),Z3810⟩,⟨Z808,(R u37 Z1971 37),(R Z2910 u116 116),Z3977⟩⟩,⟨⟨Z150,Z1201,Z2251,(R Z3258 u123 123)⟩,⟨Z474,(R u85 Z1490 85),Z2392,Z3601⟩,⟨Z618,(R u115 Z1808 115),Z2769,Z3868⟩,⟨Z925,Z2025,(R u57 Z2929 57),(R (R Z4070 u32 32) u96 96)⟩⟩,⟨⟨Z179,(R u121 (R u91 Z1274 91) 121),(R u37 Z2281 37),Z3319⟩,⟨Z503,Z1545,Z2435,Z3665⟩,⟨Z718,Z1853,(R Z2803 u117 117),Z3896⟩,⟨(R u115 (R u91 Z980 91) 115),(R u57 Z2070 57),(R u124 (R (R (R Z3102 u116 116) u122 122) u123 123) 124),Z4125⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1076,Z2152,(R Z3182 u64 64)⟩,⟨Z334,(R u91 Z1370 91),Z2343,Z3439⟩,⟨(R u91 Z546 91),Z1726,Z2541,Z3756⟩,⟨Z781,(R u101 Z1934 101),Z2882,Z3950⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1156 85),Z2197,Z3211⟩,⟨(R u65 Z447 65),(R u124 (R u91 Z1430 91) 124),Z2374,Z3519⟩,⟨(R (R Z589 u28 28) u44 44),(R Z1759 u97 97),(R (R (R u115 (R Z2644 u113 113) 115) u116 116) u123 123),Z3821⟩,⟨Z818,(R u101 Z1986 101),(R u57 Z2917 57),Z4023⟩⟩,⟨⟨Z157,Z1218,(R u124 Z2257 124),(R Z3263 u123 123)⟩,⟨Z479,Z1507,Z2408,Z3632⟩,⟨Z645,Z1819,(R Z2777 u53 53),Z3876⟩,⟨(R Z930 u81 81),Z2030,(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123),(R (R Z4078 u32 32) u96 96)⟩⟩,⟨⟨Z183,Z1293,(R u101 Z2307 101),Z3327⟩,⟨Z507,(R Z1549 u96 96),(R Z2457 u44 44),Z3680⟩,⟨Z722,(R Z1867 u116 116),(R (R Z2829 u51 51) u53 53),Z3907⟩,⟨(R Z1010 u28 28),(R u121 Z2093 121),(R u57 Z3112 57),Z4146⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u85 Z1103 85),(R Z2164 u122 122),Z3187⟩,⟨Z401,(R u91 Z1379 91),Z2354,Z3475⟩,⟨(R u91 Z554 91),Z1732,Z2563,Z3761⟩,⟨Z788,(R u101 Z1939 101),Z2888,Z3959⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1167 85),Z2205,(R Z3236 u64 64)⟩,⟨Z460,Z1447,Z2380,Z3545⟩,⟨Z604,Z1765,Z2660,Z3828⟩,⟨Z897,(R u101 Z1997 101),(R u57 Z2921 57),Z4032⟩⟩,⟨⟨Z161,Z1227,(R u124 Z2263 124),(R u124 Z3295 124)⟩,⟨Z491,Z1520,Z2417,Z3651⟩,⟨(R Z669 u69 69),(R Z1840 u44 44),Z2793,Z3880⟩,⟨Z936,Z2046,(R u57 Z2954 57),Z4110⟩⟩,⟨⟨Z188,(R Z1312 u28 28),(R u101 Z2317 101),Z3335⟩,⟨Z512,Z1569,Z2462,Z3712⟩,⟨Z759,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u115 Z2839 115),Z3923⟩,⟨Z1017,(R u121 Z2106 121),(R u121 Z3137 121),Z4167⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u85 Z1107 85),(R Z2169 u122 122),Z3194⟩,⟨Z405,(R (R u91 Z1390 91) u123 123),Z2362,Z3506⟩,⟨Z560,Z1750,(R (R (R Z2588 u113 113) u116 116) u122 122),Z3776⟩,⟨(R Z798 u32 32),(R u37 Z1959 37),Z2900,Z3969⟩⟩,⟨⟨(R u65 Z130 65),Z1180,(R Z2219 u123 123),Z3246⟩,⟨Z470,(R u85 Z1481 85),Z2387,Z3568⟩,⟨Z614,(R u115 Z1797 115),Z2764,Z3833⟩,⟨Z920,Z2016,(R u57 Z2925 57),Z4046⟩⟩,⟨⟨Z175,(R u57 Z1245 57),(R u124 Z2269 124),(R u124 Z3307 124)⟩,⟨Z497,Z1533,Z2426,Z3656⟩,⟨Z697,Z1845,Z2797,Z3884⟩,⟨(R u115 Z969 115),Z2056,(R u124 Z3097 124),Z4116⟩⟩,⟨⟨Z284,Z1328,Z2329,Z3375⟩,⟨Z525,(R u91 Z1592 91),Z2473,Z3718⟩,⟨Z771,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u115 Z2851 115),Z3930⟩,⟨(R Z1039 u116 116),(R Z2138 u44 44),(R u121 Z3150 121),(R Z1039 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u85 Z1062 85),(R Z2143 u44 44),(R Z3179 u64 64)⟩,⟨(R Z296 u69 69),(R Z1340 u122 122),Z2340,Z3434⟩,⟨Z543,Z1712,Z2485,Z3733⟩,⟨Z776,(R u37 Z1911 37),Z2875,Z3944⟩⟩,⟨⟨(R u1 Z90 1),Z1129,(R Z2193 u44 44),(R Z3207 u122 122)⟩,⟨(R u65 Z441 65),(R u124 (R u91 Z1424 91) 124),Z2371,Z3514⟩,⟨Z576,Z1755,(R u115 Z2639 115),Z3817⟩,⟨Z810,(R u37 Z1974 37),(R Z2911 u116 116),Z4017⟩⟩,⟨⟨Z151,(R Z1206 u32 32),(R u124 Z2252 124),(R Z3259 u123 123)⟩,⟨Z475,(R u85 Z1493 85),Z2394,Z3608⟩,⟨Z622,(R u115 Z1811 115),Z2770,Z3873⟩,⟨Z927,Z2026,(R u121 Z2940 121),(R (R Z4071 u32 32) u96 96)⟩⟩,⟨⟨Z180,(R u121 (R u91 Z1277 91) 121),(R u37 Z2287 37),Z3321⟩,⟨Z504,Z1546,Z2439,Z3666⟩,⟨Z719,Z1855,Z2806,Z3900⟩,⟨(R u115 (R u91 Z982 91) 115),(R u57 Z2074 57),Z3105,Z4129⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u21 Z1078 21),Z2154,Z3183⟩,⟨Z335,(R u91 Z1372 91),Z2345,Z3441⟩,⟨(R u91 Z548 91),Z1727,Z2548,Z3758⟩,⟨Z782,(R u101 Z1936 101),(R Z2884 u64 64),Z3951⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1157 85),Z2198,(R Z3232 u64 64)⟩,⟨(R u65 Z450 65),(R u124 Z1435 124),Z2375,Z3521⟩,⟨(R (R Z590 u28 28) u44 44),(R Z1760 u97 97),(R (R (R u115 Z2645 115) u116 116) u123 123),Z3823⟩,⟨(R Z829 u96 96),(R u101 Z1987 101),(R u57 Z2918 57),Z4024⟩⟩,⟨⟨Z158,Z1220,(R u124 Z2259 124),(R u124 Z3291 124)⟩,⟨Z486,Z1510,Z2409,Z3635⟩,⟨Z647,Z1822,Z2790,Z3877⟩,⟨(R Z931 u81 81),Z2031,(R u57 Z2951 57),Z4103⟩⟩,⟨⟨Z185,(R Z1309 u28 28),(R u101 Z2310 101),Z3328⟩,⟨Z508,(R Z1550 u96 96),(R (R Z2458 u44 44) u64 64),Z3707⟩,⟨Z723,(R Z1868 u116 116),(R (R Z2832 u51 51) u53 53),Z3910⟩,⟨(R Z1013 u28 28),(R u121 Z2096 121),(R u57 Z3117 57),Z4147⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u85 Z1104 85),(R Z2166 u122 122),Z3188⟩,⟨Z402,(R u91 Z1381 91),Z2358,Z3500⟩,⟨(R u91 Z555 91),(R Z1735 u33 33),Z2565,Z3762⟩,⟨Z790,(R u101 Z1940 101),Z2889,Z3960⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1168 85),Z2207,Z3239⟩,⟨Z462,(R u21 Z1449 21),Z2382,Z3563⟩,⟨Z609,Z1770,Z2663,Z3829⟩,⟨Z898,(R u101 Z1998 101),(R u57 Z2922 57),(R (R Z4035 u32 32) u96 96)⟩⟩,⟨⟨Z172,(R Z1230 u96 96),(R u124 Z2265 124),(R u124 Z3296 124)⟩,⟨Z492,(R Z1521 u32 32),Z2418,Z3652⟩,⟨(R Z670 u69 69),(R Z1842 u44 44),Z2794,Z3881⟩,⟨(R (R (R Z962 u17 17) u27 27) u51 51),Z2050,(R u57 Z2955 57),Z4112⟩⟩,⟨⟨Z189,Z1313,(R u101 Z2320 101),Z3337⟩,⟨Z516,Z1573,Z2466,Z3713⟩,⟨Z760,(R u101 Z1889 101),Z2842,(R (R Z3925 u32 32) u96 96)⟩,⟨Z1026,(R u121 Z2109 121),(R u121 Z3138 121),Z1026⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u85 Z1108 85),Z2170,Z3198⟩,⟨(R u1 Z408 1),(R (R u91 Z1391 91) u123 123),Z2365,Z3508⟩,⟨Z565,Z1751,(R (R (R Z2589 u113 113) u116 116) u122 122),Z3778⟩,⟨Z804,(R u37 Z1961 37),(R Z2906 u116 116),Z3970⟩⟩,⟨⟨Z139,Z1182,(R Z2220 u123 123),Z3251⟩,⟨Z471,(R u85 Z1482 85),Z2388,Z3569⟩,⟨Z615,(R u115 Z1799 115),Z2765,Z3854⟩,⟨Z922,Z2017,(R u57 Z2926 57),(R (R Z4067 u32 32) u96 96)⟩⟩,⟨⟨Z176,(R u121 (R u91 Z1265 91) 121),Z2271,(R Z3314 u96 96)⟩,⟨Z498,Z1536,Z2428,Z3658⟩,⟨Z701,Z1846,Z2798,Z3885⟩,⟨(R u91 Z970 91),Z2058,(R u124 (R (R (R Z3099 u116 116) u122 122) u123 123) 124),Z4120⟩⟩,⟨⟨Z287,(R Z1336 u122 122),Z2330,Z3410⟩,⟨Z530,(R u91 Z1596 91),Z2474,Z3719⟩,⟨Z772,Z1905,(R Z2856 u117 117),Z3932⟩,⟨(R Z1040 u116 116),(R Z2139 u44 44),(R Z3155 u117 117),(R Z1040 u116 116)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
