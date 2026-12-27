import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s1877090 : Store4 := (node (node (node (node (node (lf 155653) (lf 1810525) (lf 3359079) (lf 155653)) (node (lf 29139809902597) (lf 57731139051561) (lf 2064508) (lf 29139809902597)) (node (lf 66524279136309) (lf 2039929) (lf 66524279136309) (lf 66524279136309)) (node (lf 14631420108) (lf 3375401) (lf 14631420108) (lf 14631420108))) (node (node (lf 13490266249) (lf 139103053717661) (lf 3375485) (lf 13490266249)) (node (lf 89464347826477860678565896) (lf 9150634525732254580904) (lf 126455917625396) (lf 89464347826477860678565896)) (node (lf 1564735) (lf 8523833403) (lf 1564735) (lf 1564735)) (node (lf 53331750363153) (lf 3522869) (lf 53331750363153) (lf 53331750363153))) (node (node (lf 12147990677) (lf 1585320401457348688) (lf 98965710602256) (lf 12147990677)) (node (lf 7449600047) (lf 15906709681) (lf 138552693194836) (lf 7449600047)) (node (lf 46734412161093) (lf 9445881521099734106334) (lf 46734412161093) (lf 46734412161093)) (node (lf 1531270608053633044) (lf 3375433) (lf 1531270608053633044) (lf 1531270608053633044))) (node (node (lf 118757323341960) (lf 61029808365607) (lf 139648446742556) (lf 118757323341960)) (node (lf 11363464596172608667668) (lf 16712114389) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 56630687883271) (lf 3252619) (lf 56630687883271) (lf 56630687883271)) (node (lf 136904298930391) (lf 3473751) (lf 136904298930391) (lf 136904298930391)))) (node (node (node (lf 4630585349) (lf 53332555767885) (lf 3178861) (lf 4630585349)) (node (lf 10773348923201055662084) (lf 16712016103) (lf 109962437656616) (lf 10773348923201055662084)) (node (lf 4228358203) (lf 8121024568) (lf 4228358203) (lf 4228358203)) (node (lf 15906611405) (lf 3522857) (lf 15906611405) (lf 15906611405))) (node (node (lf 13825720463) (lf 69825498701911) (lf 3506557) (lf 13825720463)) (node (lf 127555161366664) (lf 1639370194458083372) (lf 109963377180726) (lf 127555161366664)) (node (lf 69823216672799) (lf 2072701) (lf 69823216672799) (lf 69823216672799)) (node (lf 14027399313) (lf 3473719) (lf 14027399313) (lf 14027399313))) (node (node (lf 116560313417877) (lf 1153045214564909264) (lf 86871887822876) (lf 116560313417877)) (node (lf 11879653521) (lf 1007667) (lf 139652339056726) (lf 11879653521)) (node (lf 55531042021381) (lf 141304358969569) (lf 55531042021381) (lf 55531042021381)) (node (lf 9003002018649834406036) (lf 3162443) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 33537051025429) (lf 13208364209916567142438) (lf 125354929586206) (lf 33537051025429)) (node (lf 16376045716) (lf 16980549813) (lf 16376045716) (lf 16376045716)) (node (lf 126457663258823) (lf 3350935) (lf 126457663258823) (lf 126457663258823)) (node (lf 136904298930389) (lf 3490139) (lf 136904298930389) (lf 136904298930389)))) (node (node (node (lf 4764803079) (lf 68725718556749) (lf 3359091) (lf 4764803079)) (node (lf 56628540203047) (lf 16712016101) (lf 126455112319016) (lf 56628540203047)) (node (lf 68723570810925) (lf 1121531563521933528) (lf 68723570810925) (lf 68723570810925)) (node (lf 6375989319) (lf 3260715) (lf 6375989319) (lf 6375989319))) (node (node (lf 1543675923) (lf 69825364451415) (lf 3441023) (lf 1543675923)) (node (lf 3288703013) (lf 1957999) (lf 138550679928886) (lf 3288703013)) (node (lf 17114325151) (lf 9445872513900345131196) (lf 17114325151) (lf 17114325151)) (node (lf 5839151123) (lf 3178813) (lf 5839151123) (lf 5839151123))) (node (node (lf 47832446984199) (lf 1876069) (lf 100066027552796) (lf 47832446984199)) (node (lf 3691405331) (lf 1666398938913718322) (lf 139653010145376) (lf 3691405331)) (node (lf 116561924391109) (lf 17249050873) (lf 116561924391109) (lf 116561924391109)) (node (lf 1540278906820018198) (lf 3375445) (lf 1540278906820018198) (lf 1540278906820018198))) (node (node (lf 122608365592731) (lf 66527500755045) (lf 1490998) (lf 122608365592731)) (node (lf 11437260579666835947558) (lf 17114800375) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 12101532530700077023300) (lf 3547567) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 136904298930377) (lf 3514795) (lf 136904298930377) (lf 136904298930377)))) (node (node (node (lf 40134925950983) (lf 139103053766813) (lf 3252619) (lf 40134925950983)) (node (lf 31338833174537) (lf 136904835899561) (lf 116560312827956) (lf 31338833174537)) (node (lf 12685058205) (lf 8523849851) (lf 12685058205) (lf 12685058205)) (node (lf 13893165199) (lf 3391797) (lf 13893165199) (lf 13893165199))) (node (node (lf 29139004465157) (lf 123710025195735) (lf 85771570872336) (lf 29139004465157)) (node (lf 7315365933) (lf 17114718439) (lf 126457259802696) (lf 7315365933)) (node (lf 17181425852) (lf 1720444884832075870) (lf 17181425852) (lf 17181425852)) (node (lf 1744981) (lf 3178821) (lf 1744981) (lf 1744981))) (node (node (lf 14429905047) (lf 130307766132933) (lf 123155772080156) (lf 14429905047)) (node (lf 11363464596172608782372) (lf 2023635) (lf 139653412798566) (lf 11363464596172608782372)) (node (lf 56630151028807) (lf 17249018081) (lf 56630151028807) (lf 56630151028807)) (node (lf 9076770979996205891734) (lf 3490133) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 53328528793629) (lf 66527500754985) (lf 1835104) (lf 53328528793629)) (node (lf 16510337207) (lf 17114783975) (lf 16510337207) (lf 16510337207)) (node (lf 12101532530700077006856) (lf 3211543) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 9150593986187843240136) (lf 3391845) (lf 9150593986187843240136) (lf 9150593986187843240136))))) (node (node (node (node (lf 141838207991812) (lf 53332555817045) (lf 3408231) (lf 141838207991812)) (node (lf 55528894308389) (lf 66527500509225) (lf 2080894) (lf 55528894308389)) (node (lf 66524279136297) (lf 991336) (lf 66524279136297) (lf 66524279136297)) (node (lf 6241755205) (lf 3408169) (lf 6241755205) (lf 6241755205))) (node (node (lf 109962438246537) (lf 8265136760400524181660) (lf 3391869) (lf 109962438246537)) (node (lf 128104984289417) (lf 1941613) (lf 136351522422836) (lf 128104984289417)) (node (lf 34638576148511) (lf 8255135803) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101206735) (lf 3359031) (lf 15101206735) (lf 15101206735))) (node (node (lf 14295474325) (lf 1585320401457348640) (lf 125353990062096) (lf 14295474325)) (node (lf 1450033) (lf 1071986469257216176) (lf 125358687682646) (lf 1450033)) (node (lf 55530505183301) (lf 141304359002361) (lf 55530505183301) (lf 55530505183301)) (node (lf 12544200348022960848916) (lf 3408201) (lf 12544200348022960848916) (lf 12544200348022960848916))) (node (node (lf 14496743572) (lf 13208364209916567371846) (lf 1294366) (lf 14496743572)) (node (lf 12617949332) (lf 16712114357) (lf 12617949332) (lf 12617949332)) (node (lf 12027736546106405347334) (lf 3260675) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 15101272279) (lf 3490135) (lf 15101272279) (lf 15101272279)))) (node (node (node (lf 2483200005) (lf 68725987057749) (lf 3285391) (lf 2483200005)) (node (lf 30239724216359) (lf 15638257833) (lf 117659019165736) (lf 30239724216359)) (node (lf 8254890043) (lf 9445854497302812360920) (lf 8254890043) (lf 8254890043)) (node (lf 15906480269) (lf 3162411) (lf 15906480269) (lf 15906480269))) (node (node (lf 1187857) (lf 53332690001951) (lf 3359103) (lf 1187857)) (node (lf 15570641032) (lf 1639378441399271468) (lf 123157516910646) (lf 15570641032)) (node (lf 11732412989545260630046) (lf 1711436586065690716) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 5839167571) (lf 3506487) (lf 5839167571) (lf 5839167571))) (node (node (lf 1237015) (lf 1153045214430691536) (lf 1277980) (lf 1237015)) (node (lf 1450129) (lf 811091) (lf 125359358771296) (lf 1450129)) (node (lf 11953868503918762827780) (lf 17249067257) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 1761367) (lf 3244363) (lf 1761367) (lf 1761367))) (node (node (lf 33537319477269) (lf 135255904026855) (lf 139648580960286) (lf 33537319477269)) (node (lf 134153036538004) (lf 16443547861) (lf 134153036538004) (lf 134153036538004)) (node (lf 1646665) (lf 3416479) (lf 1646665) (lf 1646665)) (node (lf 136903762026697) (lf 3318163) (lf 136903762026697) (lf 136903762026697)))) (node (node (node (lf 2617434119) (lf 51132995575837) (lf 3391859) (lf 2617434119)) (node (lf 56628540137479) (lf 15638241481) (lf 139649252048936) (lf 56628540137479)) (node (lf 68723570810909) (lf 1153058410315186392) (lf 68723570810909) (lf 68723570810909)) (node (lf 7449731143) (lf 3309867) (lf 7449731143) (lf 7449731143))) (node (node (lf 1812111379) (lf 69825364418639) (lf 3473791) (lf 1812111379)) (node (lf 4094042157) (lf 69826438291535) (lf 139650191573046) (lf 4094042157)) (node (lf 17248542909) (lf 9445872513900345000124) (lf 17248542909) (lf 17248542909)) (node (lf 6107586579) (lf 3277117) (lf 6107586579) (lf 6107586579))) (node (node (lf 10256777031044682629126) (lf 13134568226422340206660) (lf 109961632350236) (lf 10256777031044682629126)) (node (lf 1482805) (lf 2023669) (lf 126459138850916) (lf 1482805)) (node (lf 125358017413317) (lf 2105597) (lf 125358017413317) (lf 125358017413317)) (node (lf 1540282755446259734) (lf 3391829) (lf 1540282755446259734) (lf 1540282755446259734))) (node (node (lf 855771350710796430) (lf 57731273498697) (lf 1638472) (lf 855771350710796430)) (node (lf 11437260579666835947542) (lf 16712130791) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 12101424440460528091144) (lf 3383707) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 15101272265) (lf 3228003) (lf 15101272265) (lf 15101272265)))) (node (node (node (lf 40134926016521) (lf 139103322218709) (lf 3449251) (lf 40134926016521)) (node (lf 89464347826477860678582308) (lf 16712016073) (lf 117659824472116) (lf 89464347826477860678582308)) (node (lf 16980091061) (lf 8389615707) (lf 16980091061) (lf 16980091061)) (node (lf 16040714383) (lf 3424565) (lf 16040714383) (lf 16040714383))) (node (node (lf 46732801187861) (lf 123710025162959) (lf 86871082516496) (lf 46732801187861)) (node (lf 3288719399) (lf 16040960233) (lf 136352864600136) (lf 3288719399)) (node (lf 17181425840) (lf 1720444884832075838) (lf 17181425840) (lf 17181425840)) (node (lf 51132995510293) (lf 3227973) (lf 51132995510293) (lf 51132995510293))) (node (node (lf 14563860629) (lf 134156258181349) (lf 125354795368476) (lf 14563860629)) (node (lf 11363464596172608782356) (lf 137455464251602) (lf 139654889193596) (lf 11363464596172608782356)) (node (lf 56630687899719) (lf 3162371) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076798002144061472918) (lf 3539285) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 53328528793617) (lf 57731273269289) (lf 1867876) (lf 53328528793617)) (node (lf 135252682399894) (lf 17114783927) (lf 135252682399894) (lf 135252682399894)) (node (lf 110514274869385) (lf 3277079) (lf 110514274869385) (lf 110514274869385)) (node (lf 104576584825608357357961242) (lf 3457381) (lf 104576584825608357357961242) (lf 104576584825608357357961242))))) (node (node (node (node (lf 1409359877) (lf 68725718605909) (lf 3457383) (lf 1409359877)) (node (lf 55528088969221) (lf 15638257893) (lf 98967321215016) (lf 55528088969221)) (node (lf 66524279119913) (lf 8121024568) (lf 66524279119913) (lf 66524279119913)) (node (lf 7315497029) (lf 3457321) (lf 7315497029) (lf 7315497029))) (node (node (lf 13691486349) (lf 1826911) (lf 3416479) (lf 13691486349)) (node (lf 11812544648) (lf 68726792429645) (lf 138550545711156) (lf 11812544648)) (node (lf 69823216705591) (lf 17114833147) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101206733) (lf 3408183) (lf 15101206733) (lf 15101206733))) (node (node (lf 14295670933) (lf 1013431976714764496) (lf 126453501706256) (lf 14295670933)) (node (lf 11879653521) (lf 1007715) (lf 126458199326806) (lf 11879653521)) (node (lf 55531042054213) (lf 17249067261) (lf 55531042054213) (lf 55531042054213)) (node (lf 1531274456545656852) (lf 3457353) (lf 1531274456545656852) (lf 1531274456545656852))) (node (node (lf 14496743560) (lf 13208364209916567371814) (lf 92369580261406) (lf 14496743560)) (node (lf 16376103093) (lf 16980549861) (lf 16376103093) (lf 16376103093)) (node (lf 127008023060679) (lf 3293443) (lf 127008023060679) (lf 127008023060679)) (node (lf 14564384969) (lf 3539287) (lf 14564384969) (lf 14564384969)))) (node (node (node (lf 4630683653) (lf 53332555767837) (lf 3342703) (lf 4630683653)) (node (lf 30239321546759) (lf 136904835915977) (lf 123156577386536) (lf 30239321546759)) (node (lf 1548349) (lf 1153058410315284712) (lf 1548349) (lf 1548349)) (node (lf 1695823) (lf 3195179) (lf 1695823) (lf 1695823))) (node (node (lf 936845489248256136) (lf 69825498701903) (lf 3383707) (lf 936845489248256136)) (node (lf 127555161366664) (lf 16980484325) (lf 125356540198966) (lf 127555161366664)) (node (lf 12819292319) (lf 1711436586065559612) (lf 12819292319) (lf 12819292319)) (node (lf 6107603027) (lf 3522871) (lf 6107603027) (lf 6107603027))) (node (node (lf 47832446984211) (lf 6913040483) (lf 92369446043676) (lf 47832446984211)) (node (lf 3691421747) (lf 811059) (lf 126458870415456) (lf 3691421747)) (node (lf 11953940561512800755716) (lf 17249050873) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1540282755446358086) (lf 3293515) (lf 1540282755446358086) (lf 1540282755446358086))) (node (node (lf 103914386186389) (lf 135255501365446) (lf 1376296) (lf 103914386186389)) (node (lf 1499191) (lf 16443547829) (lf 1499191) (lf 1499191)) (node (lf 40136939708425) (lf 3449251) (lf 40136939708425) (lf 40136939708425)) (node (lf 14564368585) (lf 3375457) (lf 14564368585) (lf 14564368585)))) (node (node (node (lf 4764917767) (lf 68725718556701) (lf 3506547) (lf 4764917767)) (node (lf 1384489) (lf 15638241449) (lf 100067638165556) (lf 1384489)) (node (lf 11658617006051033448476) (lf 1153058410180968664) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 14027448519) (lf 3326251) (lf 14027448519) (lf 14027448519))) (node (node (lf 1220629) (lf 69825364418591) (lf 3506559) (lf 1220629)) (node (lf 7315267629) (lf 69826438291503) (lf 123158724870216) (lf 7315267629)) (node (lf 12752224432) (lf 2089087) (lf 12752224432) (lf 12752224432)) (node (lf 14430150867) (lf 3211583) (lf 14430150867) (lf 14430150867))) (node (node (lf 12282224791) (lf 13134568226422340206628) (lf 116558702215196) (lf 12282224791)) (node (lf 33538661834773) (lf 2007251) (lf 139653278580836) (lf 33538661834773)) (node (lf 1630279) (lf 17249018081) (lf 1630279) (lf 1630279)) (node (lf 8191327264458147414166) (lf 3424597) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 999903581552459926) (lf 57731273498665) (lf 1736788) (lf 999903581552459926)) (node (lf 11437233557518980268054) (lf 16712130775) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 12101532526851584983048) (lf 3178773) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 16711950553) (lf 3342691) (lf 16711950553) (lf 16711950553)))) (node (node (node (lf 11342585993) (lf 123709890863261) (lf 3187075) (lf 11342585993)) (node (lf 89464347826474012186542088) (lf 16712016041) (lf 123157382692916) (lf 89464347826474012186542088)) (node (lf 16980091037) (lf 8389615675) (lf 16980091037) (lf 16980091037)) (node (lf 53331750412361) (lf 3473717) (lf 53331750412361) (lf 53331750412361))) (node (node (lf 46732801122309) (lf 123710025162911) (lf 1179664) (lf 46732801122309)) (node (lf 4228259887) (lf 17248936173) (lf 139651399532616) (lf 4228259887)) (node (lf 17181409456) (lf 1720444884831944766) (lf 17181409456) (lf 17181409456)) (node (lf 1531274456545771588) (lf 3293509) (lf 1531274456545771588) (lf 1531274456545771588))) (node (node (lf 14563844233) (lf 134155989721284) (lf 126454307012636) (lf 14563844233)) (node (lf 11363446580124630417428) (lf 16980582645) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 47833655336967) (lf 3187075) (lf 47833655336967) (lf 47833655336967)) (node (lf 136903762043093) (lf 3359063) (lf 136903762043093) (lf 136903762043093))) (node (node (lf 53328528777233) (lf 66527500738633) (lf 1884262) (lf 53328528777233)) (node (lf 16510279830) (lf 16577781943) (lf 16510279830) (lf 16510279830)) (node (lf 128106595147913) (lf 3178789) (lf 128106595147913) (lf 128106595147913)) (node (lf 14967087323) (lf 3506533) (lf 14967087323) (lf 14967087323))))) (node (node (node (node (lf 2483101701) (lf 51133398294557) (lf 3539303) (lf 2483101701)) (node (lf 10773132750418941878276) (lf 136904835916005) (lf 100066832859176) (lf 10773132750418941878276)) (node (lf 1405154423445291048) (lf 991288) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 15906480325) (lf 3506473) (lf 15906480325) (lf 15906480325))) (node (node (lf 13825605775) (lf 69825498701915) (lf 3441021) (lf 13825605775)) (node (lf 15570698409) (lf 68726792429613) (lf 139650057355316) (lf 15570698409)) (node (lf 69823216672815) (lf 139654890217690) (lf 69823216672815) (lf 69823216672815)) (node (lf 123709085524113) (lf 3424567) (lf 123709085524113) (lf 123709085524113))) (node (node (lf 117110136348821) (lf 1153045214564942040) (lf 139647641436176) (lf 117110136348821)) (node (lf 1450153) (lf 1007699) (lf 136353804124246) (lf 1450153)) (node (lf 46734143692805) (lf 17249067257) (lf 46734143692805) (lf 46734143692805)) (node (lf 9003002018649834406084) (lf 3490121) (lf 9003002018649834406084) (lf 9003002018649834406084))) (node (node (lf 14496727176) (lf 13208337187768711561254) (lf 117658348077086) (lf 14496727176)) (node (lf 134153036538004) (lf 16980549845) (lf 134153036538004) (lf 134153036538004)) (node (lf 117661570236615) (lf 3326211) (lf 117661570236615) (lf 117661570236615)) (node (lf 16711885015) (lf 3391835) (lf 16711885015) (lf 16711885015)))) (node (node (node (lf 4630814725) (lf 68725987057693) (lf 3482023) (lf 4630814725)) (node (lf 56628540153895) (lf 136904835915945) (lf 125355600674856) (lf 56628540153895)) (node (lf 68723570860085) (lf 1153058410315284696) (lf 68723570860085) (lf 68723570860085)) (node (lf 6376005711) (lf 3244331) (lf 6376005711) (lf 6376005711))) (node (node (lf 936845489248239752) (lf 69825498701855) (lf 3408255) (lf 936845489248239752)) (node (lf 163831125229612) (lf 15906676941) (lf 126456051843126) (lf 163831125229612)) (node (lf 17114325175) (lf 9445872513900345131228) (lf 17114325175) (lf 17114325175)) (node (lf 5704933395) (lf 3227961) (lf 5704933395) (lf 5704933395))) (node (node (lf 47832447049751) (lf 194620404039779) (lf 98966515908636) (lf 47832447049751)) (node (lf 3959873587) (lf 679987) (lf 136354475212896) (lf 3959873587)) (node (lf 125908377215173) (lf 141304224751841) (lf 125908377215173) (lf 125908377215173)) (node (lf 1540282755446358038) (lf 3342667) (lf 1540282755446358038) (lf 1540282755446358038))) (node (node (lf 121506572230805) (lf 1908841) (lf 1474612) (lf 121506572230805)) (node (lf 34638307680279) (lf 16443416757) (lf 34638307680279) (lf 34638307680279)) (node (lf 44535120437257) (lf 3514795) (lf 44535120437257) (lf 44535120437257)) (node (lf 16711885013) (lf 3408225) (lf 16711885013) (lf 16711885013)))) (node (node (node (lf 1122313) (lf 123709890977949) (lf 3539315) (lf 1122313)) (node (lf 22542605918217) (lf 136904835899593) (lf 109963242962996) (lf 22542605918217)) (node (lf 11658900734477227884572) (lf 2056315) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 16040714439) (lf 3375413) (lf 16040714439) (lf 16040714439))) (node (node (lf 46732801122323) (lf 69825364353055) (lf 3539327) (lf 46732801122323)) (node (lf 4094009381) (lf 1648378493358686254) (lf 125357748158536) (lf 4094009381)) (node (lf 140750240579760) (lf 69826438225983) (lf 140750240579760) (lf 140750240579760)) (node (lf 119861130461395) (lf 3350935) (lf 119861130461395) (lf 119861130461395))) (node (node (lf 14429708439) (lf 13134550210374361710628) (lf 117658213859356) (lf 14429708439)) (node (lf 29140480991253) (lf 2056439) (lf 138553901154406) (lf 29140480991253)) (node (lf 47834058006599) (lf 2105593) (lf 47834058006599) (lf 47834058006599)) (node (lf 9076798002144061571222) (lf 3473749) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 999903581552427150) (lf 66527500755017) (lf 1753174) (lf 999903581552427150)) (node (lf 12752183446) (lf 16712130743) (lf 12752183446) (lf 12752183446)) (node (lf 12101532530700077023240) (lf 3227925) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 16711885001) (lf 3375461) (lf 16711885001) (lf 16711885001)))) (node (node (node (lf 13490069641) (lf 139103322218653) (lf 3219847) (lf 13490069641)) (node (lf 89464347826477860678582280) (lf 136904835670185) (lf 125356405981236) (lf 89464347826477860678582280)) (node (lf 138551150149788) (lf 8523833435) (lf 138551150149788) (lf 138551150149788)) (node (lf 53331750395977) (lf 3506485) (lf 53331750395977) (lf 53331750395977))) (node (node (lf 10182836931262867980292) (lf 122609976598687) (lf 92368640737296) (lf 10182836931262867980292)) (node (lf 7449485359) (lf 16040960177) (lf 126458065109076) (lf 7449485359)) (node (lf 1613893) (lf 14093884496544365527102) (lf 1613893) (lf 1613893)) (node (lf 1531274456545771540) (lf 3227975) (lf 1531274456545771540) (lf 1531274456545771540))) (node (node (lf 10067542152) (lf 1892455) (lf 138548935098396) (lf 10067542152)) (node (lf 11363464594523139899412) (lf 16712114405) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 56630687948871) (lf 3227907) (lf 56630687948871) (lf 56630687948871)) (node (lf 14564384981) (lf 3408215) (lf 14564384981) (lf 14564384981))) (node (node (lf 29140078370853) (lf 66527500738601) (lf 2031736) (lf 29140078370853)) (node (lf 31339772813353) (lf 16577650871) (lf 31339772813353) (lf 31339772813353)) (node (lf 181425459019852) (lf 3326245) (lf 181425459019852) (lf 181425459019852)) (node (lf 16846135515) (lf 3539301) (lf 16846135515) (lf 16846135515))))))
set_option maxRecDepth 65536 in
private def p1877090 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcf226ec15b0399 0x6ac0e744df8632 0x138e163833c89c3 0x39a272c42507f1) (w 0x10b41ee44e78232 0xe8a1e0c3c109d3 0x109421144eb885a 0xcac1f7c3ef09db)) (q (w 0x22c07844ef8486 0xe3c04480af024e 0xd7c1ae836106fa 0x10aa044c00306b6) (w 0xdf6210808b885a 0x7560ea82d903b5 0x127a0edc2d301cd 0xcfa278c4a5055a))) (q (q (w 0x93413144f3862e 0x7dc0fa84b484c7 0x133c0f984ba896b 0xd1419944b5896a) (w 0x10b41e84345864a 0xcc426d44bb87ba 0x133e18782d705e2 0xc4e18a82d30625)) (q (w 0x10ac18ac42d07d9 0x136e25d81c08857 0x10461b9841105a1 0xf8227ac41b0735) (w 0xc4a27bc405081e 0x10941e944f9853e 0xc5618a83dc89f7 0xb7418744fd839a)))) (q (q (q (w 0x140620d83d489ff 0xcc2281c23d03ad 0xa6c1894505864a 0x113c02284548a0f) (w 0x125c0fb84a2889f 0x142e063813c8a13 0xf32286c3a301e1 0x2bc0bf839307d6)) (q (w 0x143e17a830e879b 0xe52288c2f7061d 0x7221cac0af06d2 0xbec07d4513836a) (w 0x145e08083068a2b 0x113c02080430931 0xe662128398889f 0x12661ec83f1073d))) (q (q (w 0xf5a28cc1c101ba 0x95c0e083fb081e 0x37c16781c28a37 0x14761f883d88387) (w 0xfdc200c42d0801 0x148618f833c8a3f 0xc3a1c9c393015d 0x138c0e7452385e2)) (q (w 0x11dc02b846289c7 0x11c417f80fc80af 0x149608e813c85ff 0xcb227ac4f5084d) (w 0x7c0304527841e 0x14a600f806480c3 0x972295c2e10621 0x106c1d3414f829e))))) (q (q (q (q (w 0xe9e19e80f10862 0xe3c20dc41906bd 0x106c1e544318006 0xcb220dc17f0006) (w 0x10641e543ef87de 0x14be11481cc8a5b 0x14c61e984250785 0x95a299c0cd01e1)) (q (w 0x10ac19e45358106 0xd9e1b483668a6f 0xeac1b4c3f107c5 0x83401d81be87c7) (w 0x8bc09483a68a73 0xa0412b43a78632 0x13f4121453b8106 0x14f60d581cc89fb))) (q (q (w 0x3d21f7c3ef0485 0xfc41e343e387c6 0x14fe0a281bc878f 0x109a2a0c2e30619) (w 0xcac0e285438a02 0x96c12e82a3027e 0xcb416381be827f 0xdb41b7842707b2)) (q (w 0xa1b7c39b073e 0x14321afc36106be 0xf540df436186e6 0x36c21382cf06da) (w 0x5ca167c36f065a 0x14ba0b9c1c50a62 0xdb60d581bf0976 0xdce24b8145093d)))) (q (q (q (w 0x12a21cac3950819 0x11021cdc4ad028a 0xdc41c443d58342 0xeb61b883ac8713) (w 0x2ba1b8c3710741 0xdbc06d43a18862 0xe3e1c780ae86df 0x5fa1ecc543037d)) (q (w 0xb1c19643cb8796 0xdac1e98423037a 0xdae20783c4858f 0xa1e2c5310381) (w 0xe121adc35d06b6 0xf8c0e8435d881e 0x10361a8830c870b 0xc4a1b6c20d06d9))) (q (q (w 0xec1b6442386ae 0x10c60f7852a86db 0xe8e1d1842d0701 0xc4a0e4c2210391) (w 0x12c032422183ce 0x143603c83ee8883 0xc4215bc395056d 0x7d4189439585c6)) (q (w 0x6560ca82448a57 0x143a216c42d07ed 0x7a4187450f83c2 0x14c40bc454585c2) (w 0x138425d81be8a63 0x8541ec832c8a8f 0x109420143d98632 0xacc15a83cc8a93)))))) (q (q (q (q (q (w 0xb2e1658266856b 0x99a2a5c3c102e9 0xf0c20181750132 0x26629d83f9084a) (w 0x2621fcc3590a55 0x70a04cc24d028a 0x70e01d8113042a 0x12b2201c29b0951)) (q (w 0x103c202452b8522 0xf4e2a483d2880b 0x5ac0d583730381 0xc3c171846e8a93) (w 0x2622a6c1f506b2 0x16417f409982b6 0x68c11d824885ff 0x87412541818302))) (q (q (w 0x85c12341a3834a 0x11dc0d181810472 0xe740e180990896 0x14ec1fd840f07ae) (w 0x9bc23d81450106 0x264126847a8133 0xb7c16e854d0902 0x2660fa8359061e)) (q (w 0x129a0c0c29b08e5 0x3a20d1c4b301fe 0xa2418941a5808a 0x103c1fd41c386b2) (w 0x87616581d0842f 0x8e617d812f01f1 0x91e14182790971 0x1312124c2ad0661)))) (q (q (q (w 0xf72125c4bf0356 0x5140e88257085a 0x92165c24d02b6 0xd9c00140258316) (w 0xbee13f83028317 0xcb21b3c2e30a21 0x93413243dd842a 0x3ee17e80fa84cb)) (q (w 0x99a1e2c3c502e9 0x14521fdc15b049a 0xd64288412f825e 0x3b417f440f85c6) (w 0x9fc09f847a85ff 0x11d4181821504de 0x4fe0748035008a 0x10b617682fb08f5))) (q (q (w 0x12042258319027e 0x8e4241811b0232 0x4fc21680e4827f 0x11fc0fa840e827f) (w 0x6ac1ec413f827e 0x112c23a848307b3 0x11423b82f10902 0x43408d8119006a)) (q (w 0x394074850f061e 0x11fc17181f506b2 0x4fe09f84710206 0x5da207c1ab0a8d) (w 0x4b407b43c18782 0x11f404c818081ef 0x141a04cc1f50386 0x26423a418183e2))))) (q (q (q (q (w 0xd6417b83130a8a 0x3fc23f847103ea 0x26609f846f020a 0x5340bf852d0775) (w 0x70e17180e8827f 0x6020f8c2f70a81 0x104273418186aa 0x53e175814e86ab)) (q (w 0x3aa175c27307f5 0xd9400140eb85d2 0xe1b1800286cb 0x2ba1b1c38b015d) (w 0xe44057438b871a 0xe361e4817e815f 0x7ea0bfc3cf02fd 0xfa40fd439187ce))) (q (q (w 0xf261f9824e83f7 0xb42127c3f5049d 0x105c16843cf8826 0xb4620a82d087cf) (w 0xf3a1c8c4250721 0xfc40fd43cf884a 0xd8e20e836283f7 0xe2a1c6c41d0719)) (q (w 0x10641bb438b883e 0xebe20c83ae86ef 0xefa1ddc4190775 0x10641e443bf8832) (w 0xe20580028793 0xef2057c40b015d 0xfac1b243bd87d6 0xdfe1db837e86cb)))) (q (q (q (w 0x12da165c2730595 0x9b21dbc28304fe 0xeb407943e985fa 0xfc6080830487d7) (w 0x95c05a81850799 0x56c25043cd84aa 0xee40a543f3892e 0x6bc0d6841a87eb)) (q (w 0x71401a80e287f7 0xb241b7440b89f6 0x48409a42c9859e 0x89e1138520859f) (w 0x5fa1b7c08f04c9 0x62419944138406 0x4561d881148313 0xe361c684090555))) (q (q (w 0x99a155c0b50555 0x541334415859a 0x2fc05d8264802b 0x46c08c845e8177) (w 0x560098014817f 0xba4132c11b01c9 0x105e151832e85d3 0x1202005c00b0139)) (q (w 0x11c07344198236 0x99a023c2ef0232 0x93413a836f0326 0x49c1c940e7811e) (w 0x107e18c83ee883b 0xeb42034425845e 0xd861b08380885b 0xb1a22fc3430a09))))))) (q (q (q (q (q (q (w 0x38a163c40b021a 0xd54225440b8232 0x6260c4845e89cf 0xce20ffc1ff064d) (w 0xce2193c2430856 0xa94129442b8632 0x79c18741438286 0xa4424742a585ea)) (q (w 0xd8c20482a888bf 0x7ae0f585068553 0x148a27fc34f09fd 0x6dc16d43498692) (w 0x7d417b84fe836f 0x7d416f83488a2b 0x148e1a585228a43 0x43409e82c10661))) (q (q (w 0x90c18a81ce8a5b 0xb741a8830e862b 0x151e020840a8a77 0x153624482770921) (w 0x5320d2c2ef0349 0xcf20a6c35b0772 0xbcc18643b98642 0xbcc144830c8a9f)) (q (w 0x154e148830c8aa3 0xd342a94555868e 0x90e29b82428aa7 0xa1e17982870619) (w 0x71229bc1450a35 0x126406d41c5828a 0x8ac03c83148aaf 0x65611d81948ab3)))) (q (q (q (w 0xf9211dc0c70a49 0xdc41ff43eb87d6 0x15760fa80628ab7 0x77617a81dd03ad) (w 0x157e208839701b5 0xa92281c1e10a05 0x7bc29d456185ba 0x155616f85548ac7)) (q (w 0xc2e17982890615 0x7222b2c2ad04b5 0x36a0e4c2e70086 0x46c28545678226) (w 0x40e08183068a17 0x7022b4c2e50491 0xa7c1fc45578aae 0x15b602080628ad7))) (q (q (w 0x144a017c0cb005d 0x154a289c04503be 0xd2c186455385be 0x15c601a805e8adf) (w 0x15ce16e8343061d 0x15d617081ef061d 0x105e1298201082d 0x10322bbc0d7079d)) (q (w 0x84032440d85ba 0x7dc16e83108af3 0x25c0ba457b85e6 0xc9a04bc2eb02b6) (w 0x62a2bec20b0632 0x149a2bfc037007a 0x19a089c3190226 0x7c0fc452783da))))) (q (q (q (q (w 0xb2a2c0c05f00c6 0x7d41a442cb8356 0x160e1ab82a48693 0x15ba2c2c2e30549) (w 0xd2c2a04587853a 0xabc0a8454185e2 0x59a2c4c25b04ba 0x108a0b3c26b032e)) (q (w 0x31c09a419783de 0x163614e83f88b17 0x7e22c7c11d0271 0x7e6031805f0042) (w 0xcca2c8c105060d 0x7bc189421f843e 0x165618f83ce8b27 0x1492182c2790609))) (q (q (w 0x43406c45978186 0x166e08e85688b33 0x15ca0eec1b503b9 0xbbc289457385e2) (w 0x140e17a85028a27 0x622146c28d0af5 0xb4c0724189864a 0x1556178855485a7)) (q (w 0x6221b7c27506dd 0x104c0de41898686 0x67400c83fb0afe 0xf40b88175033e) (w 0x80c104817e8033 0x104e12685348687 0x70229ac2470a99 0x541d0454d8aee)))) (q (q (q (w 0x36405e81090062 0x14cc07a809b01ba 0x3341d6838906e2 0x2cc06c40bd811e) (w 0xe241b880bd0136 0x26a059c08f019a 0x9d405d80c106c2 0xd9205dc36f011e)) (q (w 0x3d400680150062 0x139427580dd04ae 0x3341c183810732 0x23c13a8083049a) (w 0x2cc00280dc801b 0xf9a00ac0cd06e2 0xd940a5831b035e 0x240b681850556))) (q (q (w 0xffc12b8255079a 0x27404d8011002a 0xd8c1de8409001a 0x9d413380e70726) (w 0x33405d824d011e 0x6cc1f3400d8106 0xfec1f340318646 0xe341dd831d0296)) (q (w 0xfd2059c1850796 0xc41f3835b035a 0x2d400680b30646 0x95c12a816d030a) (w 0x26c073801507fe 0x9d4133809d0022 0xf22008c24d011e 0x304084838f056a)))))) (q (q (q (q (q (w 0xcac26f83390172 0x13b41e78391086a 0xcc27083df06d2 0x560d580d1009a) (w 0x2e40608109071d 0x10d419584df0672 0x7441ef836909da 0xddc1ad815d00a2)) (q (w 0x42420e403186ea 0x10d419584df0172 0xce1ef836909da 0x108419580b9071d) (w 0x3bc08481270822 0xfc03481fa8167 0x10d41e780d502fe 0x93c059833d085e))) (q (q (w 0xcc0e6815702b6 0x1441af83650316 0x49c15440318062 0xcac26f80b90212) (w 0xf7c1b484ed086a 0x6ac00a803109c2 0x560a08147028a 0x3bc0c5824f0821)) (q (w 0x137c0ae815b009a 0x13a404581cd039e 0xcb400a81be8063 0x51c018842107a2) (w 0xada00ac1ab028a 0x56c08481270172 0xce4195832d02ae 0x22c21481cd09be)))) (q (q (q (w 0x6f41e8851d09d2 0x6f200ac1ab002a 0xc60d581450a62 0x382019c2f70619) (w 0x80408681bf0932 0xbaa034c32f0662 0x25c12b40b387a6 0x10041b58217012f)) (q (w 0x6ac29f83d107ae 0x15fc1a140b5849a 0x95a05dc53f0382 0x74205ec0dd0ab6) (w 0x10b407a40d582b6 0x34407a40e185d6 0xdd401f40d1809a 0x63c0bb403f86b6))) (q (q (w 0x292077c1570a7a 0x8ac264414b818e 0x8a42354177845e 0x3920bbc17708ce) (w 0x4a4271418585de 0x11220d6c04f046a 0x10e203ec43b00fa 0x1f603e807900f6)) (q (w 0x3cc078801300a5 0x29600e80a48027 0xcc18682f10965 0x6ce0f084fe8067) (w 0x13620e8c24d0a6d 0x5c20f0c2f105e6 0x3720fdc19d02ae 0x15fc127422b8106))))) (q (q (q (q (w 0x106a117c15b02ba 0xa1413542678282 0xf2c1df81628553 0x38604780e082c7) (w 0x5618c82290029 0x32155c08f0a65 0xaac06c81250172 0x10042758399019a)) (q (w 0xe0c27282550702 0xad613a824d0106 0x26a177c3570271 0x7d429d431d856a) (w 0xce602681ce8647 0xf7204cc09908d9 0xcf608684190632 0xfc10382130795))) (q (q (w 0x20c18e403f86be 0x104a103c275011e 0x14410e4213828a 0x1054078421d82c2) (w 0x2d2078c3ad0802 0x10c031431d84f6 0xd962a1853e86c3 0x216042814904ad)) (q (w 0x8720d3c1a70489 0xc1bd421d8126 0x7942bc40038026 0x6ec0b782408027) (w 0x5b40a640198032 0x2bc1d9416d8012 0x3c04e40af822e 0x5b40ad808f029a)))) (q (q (q (w 0x51c0ab841a82db 0x1860f9806082df 0x2a085c10b0821 0xc7c208400b800a) (w 0x5140a0816f045e 0xee20ddc0370356 0x1fc04441e5824a 0x114203fc083019a)) (q (w 0x8141e5422f823a 0x60c0a642058422 0x5ba0a6c1bf0382 0x9a20a0c14102ba) (w 0x57604782ab066e 0x5be17c82b90551 0x42a108c08f04d1 0xbb41aa40cf819e))) (q (q (w 0x90611c84708217 0x5c208ac3630229 0x3520b8c191031e 0x93412a418f8976) (w 0x69e0f981a68323 0x99a0f9c2e90901 0x93c2ca4245828e 0x56c2a581cc84cf)) (q (w 0x9140c5826684d3 0xbaa133c147028a 0x9b2154c0d509ee 0x98419d416782ce) (w 0xbae28a848084c3 0x42406080b90229 0x137c215832d0656 0x11fa08ac3190416)))))))) (q (q (q (q (q (q (q (w 0x16c18742f98606 0x3a407c80e50266 0x3f417c82e305ee 0x87a02dc2f905ee) (w 0x2cc2a44133869e 0x16c23740b3893e 0x87e147854e80b7 0x10d4196806b0229)) (q (w 0xc541ef836909da 0x8a4105840f09c2 0xb3a035c3190356 0x5c0ba4115818e) (w 0x6ac0c7853e851f 0xab414a825a831f 0xb3e1b2832c852b 0x45218ac58d05f1))) (q (q (w 0x8a416784df021a 0x45610581ab0632 0x12cc14e83470065 0x82c163842f022a) (w 0x12c4254839b0956 0x94417c82e300b6 0x82c00a4033862a 0x4561788586802b)) (q (w 0x45425e432b89a2 0x11cc00a8478865b 0x70e0e182f8866f 0xb8c167810d01c9) (w 0x161c0648446859f 0x7841ca805d015a 0x5d40d0815b053a 0xdfc04380070062)))) (q (q (q (w 0x50c12b817f054e 0xb3c162831b04a6 0xbe417180950386 0x6ac29f83d7042e) (w 0x82c16383c303f6 0xbe4171832b028a 0xbe41718337065a 0xce2408033062a)) (q (w 0x6e423d82990b11 0xce17c803305c6 0xcc010829f0155 0xb8c132403385f2) (w 0x5c4002803e810f 0x147429e81750a7e 0xfdc1fe84e9078e 0xb2c12b804d00a2))) (q (q (w 0x6ac126815b03a2 0x21c17c4005828a 0xd3418940338066 0x1272043c29d007f) (w 0x2b618184a30b1a 0x326181829d0945 0x5c00e83d50061 0x7406480aa803b)) (q (w 0x125c05680330416 0x35200ec033093e 0x125c25083f30a96 0xcc00e84a48063) (w 0x2b614c83f8803b 0x129c064c2f10add 0x1254056849d002a 0xa6424b84a500b6))))) (q (q (q (q (w 0xcc251801d05be 0x1104035401d8606 0xc4c1a384a680d7 0x1ac18184a3053e) (w 0x1424010856b093a 0xcc25283030946 0x21a00ec01d02d6 0xa74055406b83ea)) (q (w 0x6ac1b98031002e 0x72018c3030946 0xc0c01984a300d6 0x2b61a8821e80d7) (w 0x128c00e82dd0062 0xd0a018c0330606 0x13ec1b5853f03f6 0x1c1ef83e10316))) (q (q (w 0x6ac00284dd04d2 0x1405684a0800b 0x8a4018804d00a2 0x7416e805b092a) (w 0x1ac24e83030946 0xcc1b98497093e 0x1408a84a6800b 0xc0c251801d05ba)) (q (w 0x7dc01f40058066 0xc0c2518005053e 0xa52002c033003a 0x1418184a305ba) (w 0x6f2002c033003a 0x7dc27c4007882e 0xf7c27d854c803b 0x5140d580d50596)))) (q (q (q (w 0x35c12b4031849a 0x13ec27283cf0382 0x51426d84dc8067 0xd0c0de403f8356) (w 0x1ae16f830c80b7 0x19401a80170789 0x11ca056c1f50aba 0x31c053401d803a)) (q (w 0xbe408ac29d01af 0x5c61fc84ca8287 0x3740a6800f0381 0x5020bac39909f6) (w 0xfac27041c38406 0x146c16680de83f7 0xe1206fc1c10932 0x2ba0b0c09302c2))) (q (q (w 0x62c12740af816e 0x157c0a38145042f 0x1394003421f8aae 0xc41ef831709f6) (w 0x9340a281ab01aa 0xcc18b80068063 0x17a003c4fb09ca 0x1c02583c3051e)) (q (w 0x6ac12681450062 0x514003403382b6 0x8ec22d4007849a 0x8ee16b859a81ab) (w 0x141a129c2f10905 0x996244825783ee 0x524134c4010021 0xad406e80bd072e)))))) (q (q (q (q (q (w 0x3fc0668083049a 0x147410481be817b 0x36c2ab839f02da 0x5b607f80cd0356) (w 0x26c03fc08100fd 0x5b408681370186 0xaac2978121024a 0x5d41d2838307be)) (q (w 0x3340d5804d00a2 0x26e05e80ff011e 0x18a09bc3e3039d 0x5b601a845303ee) (w 0x48404f83a30555 0x17c0618139002e 0xec0b6811d0a4a 0x4dc025809b006a))) (q (q (w 0x8a4132808f01fe 0x123204dc0cd0356 0x5b604d84890302 0x49405880810111) (w 0x5c155809f013a 0x5d403283a50706 0x6ac025804d00a2 0x2f407f808f019a)) (q (w 0x40c1813e8113 0x13ec0ba81bf0382 0x4dc1d2815f0462 0x2240b080f5070a) (w 0x12d406681ab017a 0x582000c0ff011e 0x1494225408980a2 0xea41ae809f0186)))) (q (q (q (w 0x19c025801701ea 0x401a803b00c6 0x12d40b6808f01fe 0x3340a183010136) (w 0x123c11d85528003 0x6404e4067889a 0x224092807f01ba 0x23c07f82ab01a2)) (q (w 0x1c1b583ed00ce 0xeb41c4837109f6 0xf941ef83e109d2 0x6ac114836d0a5e) (w 0x660ad80cd05ba 0xc40a2804b0159 0x117c0ad82dd0356 0x732018c48d07f2))) (q (q (w 0x13ac274840102ba 0x7d423c406781fe 0xccc16b809b8a76 0x36c0df810d0402) (w 0x165c04f40ad85ba 0x15c42ae801708b2 0xf44056803b006a 0x12c0338381072e)) (q (w 0xc404780ff070a 0x6ac000815b0032 0xc8a000c0cd0286 0x66248848d05e6) (w 0xc8c018c2f308f9 0x20c0a2851880cf 0x133414384ca815b 0xb740d580ad00ce))))) (q (q (q (q (w 0x6600c80ff019a 0xbcc22e811d0265 0x19e16e832305ae 0xb7403385510999) (w 0x124200cc0190076 0x50429740678aa2 0x87c1cb831f09d2 0x2c60d580db0aae)) (q (w 0x14bc0df81c30381 0xe5c1cf84e90a3a 0x33c03f40bd8356 0x3fc1ed83d1075a) (w 0xb441b481cc819f 0x45c10183210282 0x33c29c81bf0382 0x62c1ad824f0762))) (q (q (w 0x2f406e80b70102 0x8a402680510162 0x6ac06680ff015a 0x36c05780dc815b) (w 0x49409383e506e2 0x103c0fd84e1041a 0x3fc11480cd015a 0x3bc0dd805a815b)) (q (w 0x13a41b5851d0a5e 0x6ac1cb839d073e 0x5e202dc57f019a 0xc7c0dd817f033e) (w 0x10441b5852f01de 0x6ac1e883d709d2 0x116a057c57f019a 0x89a058c45d050e)))) (q (q (q (w 0x6f41338245085e 0xf040e640b78686 0x48405b8157033a 0x17c00b80af0272) (w 0xd411480cd0356 0x1442bf804b006e 0xb7412780b1023a 0x2be028857f0076)) (q (w 0x13a41e380ef0175 0xe0c1c0838709f6 0x43409e80c30142 0x17c00b805b01b2) (w 0xd407f80cd0356 0x14405781450106 0x1fc2cc405b8096 0x2341d683710272))) (q (q (w 0x4dc090812507ca 0xdc02d81fb09c2 0x8a403380ff015a 0xb7419481ab0032) (w 0x6600080cd0286 0xbcc26681810971 0xb7418084b5061e 0x1244146848880b7)) (q (w 0xe7c28e853880bf 0x43408e80db0162 0x85c067406785ba 0xdc406d80dd0102) (w 0x23607f80cd07b6 0x3c09e80c30141 0x2340a681c10012 0x3340ba838300ce))))))) (q (q (q (q (q (q (w 0xa3422e400981fe 0x484279400f88a6 0x3c08e81390666 0x80c10481630326) (w 0x14bc29c81bf0402 0xe7c274808b0a3a 0x2404180dd072e 0x8a406682dd0356)) (q (w 0x26028804d01fe 0x834090858f001d 0x334004840f03f6 0x11ca004c0ff0452) (w 0x12c031805183ee 0x47409c812103f6 0x2401a803b001e 0x16c114805f01fe))) (q (q (w 0x3340a180010032 0x2604181d08003 0xc342a782f7095d 0x66028853a801f) (w 0xa2423e405185ee 0x3e00082dd001e 0xc340fb82f70951 0x14416e84030626)) (q (w 0x137400383de80a3 0x1e16e81ab00a2 0xbdc11782490959 0x11ea02dc2dd05ae) (w 0x16e02d830d0522 0x416e8229000e 0x4ca003c03b001e 0xbdc2558451045e)))) (q (q (q (w 0x1c04d82dd05ae 0x16a003c0010076 0x1440ad803f06da 0x3c00082dd0452) (w 0x604254403f800e 0x12d429d82f70956 0x14ac1fc40518602 0x6ac24384ab0012)) (q (w 0xa44265405b80a2 0xbdc246830d0012 0xfc028805b0a2a 0xb740d5800f000e) (w 0x9a2000c0010286 0x9541ff83f70712 0x1e066824d0106 0x149426782c10625))) (q (q (w 0x12f423081f7023a 0xb74194801905e2 0xfe2a984d4801f 0xd414484d90066) (w 0xb74186803b001e 0xce08e844a801f 0x6da028c2c10a49 0x112c1a283250432)) (q (w 0x6e4007803305ba 0x3e129803b0396 0x88c0fe82bb0681 0xb742828189068a) (w 0xa8c0034033864a 0x20c28d80690292 0xc4c14b84d5049a 0x12f425981a303ee))))) (q (q (q (q (w 0xbc417b81e10926 0xb740d5801905ae 0x2401f403b81a6 0x6ac249828909b2) (w 0x2616e830d0076 0xfe0a2808301bd 0xc3428280510065 0x11ea019c32305ba)) (q (w 0x4340d5803f0aa6 0x2423681b90066 0x94c0a1800f0076 0x142428340018002) (w 0x3e08d8009892e 0x2618082d30011 0xee0fb82970625 0xc0400780090031))) (q (q (w 0x3ac25040098002 0x101404b400f8512 0xf7c1f084e506d6 0x127c1b9852f049a) (w 0x5ac0d58485093a 0x3c074801982b6 0x154c19182dd061a 0x3c07184a6801f)) (q (w 0x6414484a0801f 0x46c2538553007f 0xc34191800f00a3 0xdcc05a400f85ba) (w 0x157202dc16b093e 0x944278405f8096 0x1214250820100b6 0xca40ed83310666)))) (q (q (q (w 0x3c17982d705ba 0x6402f82a880b7 0x96a00cc1ab093e 0x17e148825109e2) (w 0x128424a808f0032 0x16c08d8485094e 0xca400782f305ee 0xfc253400f85ba)) (q (w 0xc342a982dd01ca 0xc34191805105ba 0x2d4250401985ba 0xb4c24f8373090a) (w 0xccc100856902d6 0x6417982d705ba 0x23c02f80b2807f 0x46c24284a1092a))) (q (q (w 0x6417982f7007e 0xca4004800f006a 0x26000814305ba 0x3e0dc82f10065) (w 0x24007811b08dd 0x1032000c3510002 0x1222004c00104de 0x9bc189801d03ee)) (q (w 0x4018827304ea 0x1592007c00906a2 0x9bc269801985ba 0x6425b401d85e6) (w 0xd44189827b03ee 0x64247403184de 0xdb424f403384de 0x135406a815b0a16)))))) (q (q (q (q (q (w 0xc4c0fb82f1096e 0xc4019801904de 0x24000826f003a 0x5c2004c00f06a2) (w 0x9bc00780090032 0xa1412d40018002 0x3e17282ad0013 0x11fa00cc00105f1)) (q (w 0x41423640018002 0xc61728564803b 0x9bc236827f08f6 0x7600e83068067) (w 0x8623980210155 0x400c826f0066 0x14d4007848e8067 0x5ac141827d01ae))) (q (q (w 0x400c826f0066 0x6602a80fa8003 0xd7420280850021 0x9341d283a909ca) (w 0x11b2019c0cd0106 0xcc15540218042 0x14613a8190807f 0x11d2018c2910061)) (q (w 0xbd40d940438086 0x17e02a847080b7 0x81a033c2810425 0x3fc006406981fe) (w 0xce07f8032801b 0x42003c275000d 0x3fc03f40118106 0x9640f5815280ff)))) (q (q (q (w 0xb640e381870626 0xb5c10d832f03d2 0x2161a782dd0a8a 0xc72046c0ff0555) (w 0x9d40194097828a 0x4607f80108067 0x26e1ed80f107a1 0x11a2050c34d0615)) (q (w 0x11f2055c46504fe 0xce2056c47b04e2 0x423a40af8362 0x3628f800c8163) (w 0x101411580390021 0xe941d4839906ba 0x11ba008c0ff019a 0x3fc236403985d2))) (q (q (w 0x11ec034847c8167 0x1a6061848308da 0x11ec23e80110119 0x4ec090844b08da) (w 0xc40e4847100d2 0x158c050851105b2 0x8aa008c2e703de 0xffc1c483710016)) (q (w 0x9d4041800700a2 0x21a003c08f019a 0x7401c400b83de 0xc6072846e803b) (w 0x35a028c0a50879 0x20e181806984de 0x164c23f801d803a 0x15cc008408786a6))))) (q (q (q (q (w 0x21c150834d03de 0x264183408788de 0x2040a385188143 0x29605884768103) (w 0x122c263827f0985 0x2d614e84228163 0x16e042805b0149 0x1aa042c29d014d)) (q (w 0xa6423d406b8522 0x95c0058086814b 0x21e000834d08ea 0x9bc13b814f08e5) (w 0x9dc13c8020816f 0xf4001402184de 0x122001c0cd006e 0x5a403081a700de))) (q (q (w 0x1d40ea8199004e 0xde0f1823d00ee 0xb2201ec0cb0269 0x18c01a803d021a) (w 0x1d411f8026807b 0x1b4177402780e6 0x124105803d004e 0x79c29d80630902)) (q (w 0x11e4183847f05ea 0x34c12f8121006e 0x6e402b847708c6 0xa640a2847a806f) (w 0xb54105831102e6 0xbd429d81d70902 0x11e40d0830708fe 0x7540aa8169032a)))) (q (q (q (w 0x1bc036858b00e2 0x124009847304be 0x12603280170372 0xf4404582610821) (w 0xde402981af037e 0xb24088810f0716 0x24404980cd0416 0xb5428140538632)) (q (w 0x14c23c83590a1e 0x118c17a853b0902 0xc22029c05708ee 0x14c030c47f04ee) (w 0x12401381310906 0x118c23b801308e6 0x9e069843d00ae 0x9e013805d0295))) (q (q (w 0x9c03181e700c1 0x11dc236801308e6 0x314028401380ae 0x24c00180130056) (w 0x234079853308da 0x11fa001c0cd006e 0x4e08080b3022a 0x9bc184808508fd)) (q (w 0x160a013c0c7014e 0x11ec182847f05be 0xc013846d0066 0x5a2001c4770026) (w 0x1940ec823f02fa 0x6d417a843103ba 0x2dc056402783be 0xa4c0a7402b84be))))))))) (q (q (q (q (q (q (w 0xae0158308806f 0x40412f802708fe 0xc23a802708fe 0x118c12f847700ae) (w 0x10c2b3844a8007 0x13d40894027806a 0x1fc04e4043804e 0x2c2364049811e)) (q (w 0x87405781e50092 0x13a4200808b06ba 0x120c1cb839d09d6 0x14b406d404984de) (w 0x14ec2c982d70092 0x8a4021848106a2 0x148c24181b9019a 0xd41b0844b05c2))) (q (q (w 0x7bc032801700c6 0x13ac046846c802f 0x4f41cb81210146 0x120408f80270272) (w 0x11e402d835907f2 0xd840318065002e 0x34c015847f03de 0x5e00981b9019a)) (q (w 0x11ec23680e108e5 0x334148829d0536 0x9c184847e804f 0xc00b804b0026) (w 0x65c23f401784de 0x4e00980170056 0x11ec23983570075 0x3d41c2803302b6)))) (q (q (q (w 0x5e04781ab019a 0x11ec24182df0191 0x7dc2398097002a 0xfe423c820b0846) (w 0x11ea013c0010902 0x25c241802b8aaa 0x4240820b002a 0xf4090809a802b)) (q (w 0x2041af8205037e 0x7d403280350046 0x22400084810aba 0x13404781ab019a) (w 0x5c025802704de 0x56c009847508da 0x11e2011c00308e6 0x11b42398023002a))) (q (q (w 0xa6c001801308ea 0x4c23a846d004e 0xe08a80b30006 0x11fa009c0210605) (w 0x5a001c0130006 0x13c08a846d0166 0x11dc0f380b4802f 0x11e2010c003002e)) (q (w 0x148c1ac8483074e 0xbd429d8481054a 0x48c006402383ce 0x3613d803f00ce) (w 0x9e1ab825708e5 0x11ec00382a7001a 0x2cc047802305be 0x14ec240802108da))))) (q (q (q (q (w 0x5c23b82f503ce 0x6b2003c003019a 0xeb423b8369086e 0x23c04680230756) (w 0x4a4066846d0166 0x7bc17085230906 0xd5c14e8592801b 0xc0038475001a)) (q (w 0xc28b847e8007 0x48426f82ea8007 0x74c1b4843501f2 0x56c17b80fd0096) (w 0x1202003c2ff08ee 0x21c23a818f0416 0xd5c035857508f6 0x34c12f800708f2))) (q (q (w 0x3f402582ff08ee 0x118c11a802705ee 0x120c17b80fd00be 0x11c417f84770482) (w 0x36009847e800f 0x11da001c003000e 0xd242c2848307b2 0x69423a84e706b2)) (q (w 0x43407480350902 0x4c23f82e30062 0x5e001846f0072 0x71423d82910b11) (w 0xb8c19e84270a02 0x5ac01a8481042a 0x54236402188ea 0x16141378477000a)))) (q (q (q (w 0x120c120834b0a82 0x11d427380310042 0x11fc17180e9034a 0xc23780390026) (w 0x11fc013801708f2 0xdf419e40038026 0x11d427380310856 0xe40d282e30902)) (q (w 0x9c006401588de 0x39c28f8066802f 0x5c001802b0043 0xbc42ba84750482) (w 0x45423640238696 0x9dc1f840238046 0x90400b802308fe 0x155404b847a8047))) (q (q (w 0x11fc1a5858508ee 0x120410580170026 0x11bc0d284750072 0x1423b402b8046) (w 0xd2c2a0858504de 0xac236800d08de 0x8c23781a508ea 0x11ec14c80d6800b)) (q (w 0x844131802388da 0x11d400580108057 0xd442b084770002 0x9cc13d80228003) (w 0x1014219842a8017 0x1c000802b0902 0x4c23f800b002a 0x1424182b3045a)))))) (q (q (q (q (q (w 0x6001801702b2 0x23c04f801b0879 0x11b404c80c30196 0xcfc090858d0276) (w 0x101c20283890866 0xacc1fc826f06b2 0x16c24083190006 0x11b2002c00108f2)) (q (w 0x9bc1088263014a 0x11dc02b81d48017 0x461128233046e 0x5641fc80050015) (w 0x5ac0b480110566 0x11e40fa825f031a 0x11ba002c0030002 0x1e238800706ce))) (q (q (w 0x11bc010858d08d9 0xb84171847b08ea 0x1424183490a42 0xd640fa80070006) (w 0x11ca001c00108f2 0x423c80030302 0x107a000c47d001a 0x66c01440038452)) (q (w 0x8d403c857c800b 0x11dc273847508f2 0xbb40f9848308c6 0x1c0968018800f) (w 0x2e17e826a800f 0x2a400380a108fd 0xaf415f817b03e2 0x59c12e825b0572)))) (q (q (q (w 0xbf400582b104da 0xdc0b3400785da 0x144a003c2fd000e 0xb6c007816f03fe) (w 0xbb417e8007036a 0xfa40b285888017 0xa1417680070016 0x2e02c8476800f)) (q (w 0xc1c18180690131 0x7c0228526801b 0x46107850c801f 0x11c0c2845d021a) (w 0x2e408482b68027 0x109412180c10326 0xc64114857d09de 0x1042c040158416))) (q (q (w 0x1e403d845d088a 0x92c27e4017899a 0x12fc1058017002a 0x7426b83190026) (w 0x136411481cb0602 0x1312009c4cd025e 0x9e4058849b000e 0x1e1808095020a)) (q (w 0x2fa00ac44f00c5 0x130200bc4550416 0xc00b820f041a 0xe240810d0232) (w 0x1f200bc1ab0ab1 0x9e400940198ada 0xed4083812b000e 0xe2c1818307075e))))) (q (q (q (q (w 0x30405c80fb071e 0x13bc1f781210212 0x11bc0768243064e 0x4e17f80078632) (w 0x4c105820f0029 0xbfc0bb85290032 0x1152009c33508de 0x82c107844f0816)) (q (w 0xbec21f401588de 0xc0c055807b0886 0x7e42c0807d0216 0x9bc00282c28033) (w 0xbc01680250606 0x17403e80cb0352 0x5400380190082 0xcd40bb801303da))) (q (q (w 0x11cc07b846f05fe 0x5a002c027001a 0x11d4231844b0416 0x1e02a804b0016) (w 0x115a001c1a50005 0x46408684670022 0x1f400780068017 0xc6408c800b0006)) (q (w 0xe19a805502ee 0xc2a38185000d 0x11cc24082ff000a 0xe006847908de) (w 0xe400182390905 0xc4c0fb81668007 0x882002c28905e6 0x161ab80050512)))) (q (q (w 0x11ba003c1a508dd 0x1c0a8400b85da 0x2c004825d055e 0x1e13783b7048e) (w 0x11c2001c16b0005 0xe23680030206 0xc23680070605 0x2001c47f0106)) (w 0xe0018005800a 0x35a002c00508fd 0x623680010516 0x1400085910005))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1877090 : (runProg 5 (evenMask 217) (s1877090,get4 s1877090 0) p1877090).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h58 h59 h64 h76 h80 h81 h92 h96 h120 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u12 := (R u76 Z565 76)
  have u17 := (R u81 Z830 81)
  have u21 := Z1042
  have u85 := Z1043
  have u86 := (R u85 (R u81 Z1061 81) 85)
  have u87 := (R u85 (R u81 Z1065 81) 85)
  have u93 := (R u85 (R u81 Z1069 81) 85)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u33 := (R u81 Z3991 81)
  have u97 := (R u81 Z3992 81)
  have u53 := (R u81 Z4007 81)
  have u117 := (R u81 Z4008 81)
  have u82 := (R u85 (R u81 (R u65 Z862 65) 81) 85)
  have u83 := (R u85 (R u81 (R u65 Z868 65) 81) 85)
  have u89 := (R u85 (R u81 (R u65 Z873 65) 81) 85)
  have u113 := (R u85 (R u81 (R u65 Z875 65) 81) 85)
  have good : Claims4 f s1877090 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z2329,Z3784,(R u1 Z5 1)⟩,⟨Z897,Z2663,(R u81 Z4014 81),Z897⟩,⟨Z1398,Z3052,Z1398,Z1398⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3508,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩⟩,⟨⟨(R u76 Z187 76),Z2374,Z3873,(R u76 Z187 76)⟩,⟨Z1015,Z2697,Z4043,Z1015⟩,⟨Z1553,(R u57 Z3118 57),Z1553,Z1553⟩,⟨Z2029,Z3570,Z2029,Z2029⟩⟩,⟨⟨(R u76 Z497 76),(R (R Z2456 u44 44) u64 64),Z3901,(R u76 Z497 76)⟩,⟨(R u21 Z1144 21),(R u120 Z2898 120),Z4122,(R u21 Z1144 21)⟩,⟨Z1723,Z3258,Z1723,Z1723⟩,⟨(R (R Z2141 u44 44) u58 58),Z3652,(R (R Z2141 u44 44) u58 58),(R (R Z2141 u44 44) u58 58)⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z2607,Z3960,(R (R u76 Z613 76) u80 80)⟩,⟨(R Z1314 u58 58),(R u121 Z2975 121),(R Z1314 u58 58),(R Z1314 u58 58)⟩,⟨Z1785,Z3322,Z1785,Z1785⟩,⟨Z2255,Z3721,Z2255,Z2255⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z2340,Z3810,(R u1 Z39 1)⟩,⟨(R Z906 u17 17),(R u120 Z2678 120),Z4022,(R Z906 u17 17)⟩,⟨(R u21 Z1449 21),(R (R (R (R Z3076 u44 44) u58 58) u59 59) u188 188),(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u101 Z1939 101),Z3515,(R u101 Z1939 101),(R u101 Z1939 101)⟩⟩,⟨⟨(R (R (R Z352 u67 67) u69 69) u87 87),Z2388,Z3878,(R (R (R Z352 u67 67) u69 69) u87 87)⟩,⟨(R (R Z1038 u82 82) u83 83),(R (R Z2776 u53 53) u56 56),Z4053,(R (R Z1038 u82 82) u83 83)⟩,⟨Z1572,Z3158,Z1572,Z1572⟩,⟨(R u120 Z2056 120),Z3577,(R u120 Z2056 120),(R u120 Z2056 120)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R Z2486 u80 80),Z3940,(R (R Z510 u66 66) u73 73)⟩,⟨(R u120 Z1227 120),(R u57 Z2925 57),Z4132,(R u120 Z1227 120)⟩,⟨Z1732,Z3296,Z1732,Z1732⟩,⟨Z2166,Z3661,Z2166,Z2166⟩⟩,⟨⟨Z677,(R Z2619 u59 59),Z3973,Z677⟩,⟨(R (R (R Z1338 u82 82) u89 89) u92 92),(R u121 Z2979 121),(R (R (R Z1338 u82 82) u89 89) u92 92),(R (R (R Z1338 u82 82) u89 89) u92 92)⟩,⟨(R (R Z1814 u67 67) u97 97),Z3328,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨Z2261,Z3739,Z2261,Z2261⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2346,Z3833,(R u1 Z92 1)⟩,⟨Z954,(R u120 Z2684 120),Z4027,Z954⟩,⟨Z1518,(R Z3102 u92 92),Z1518,Z1518⟩,⟨(R u37 Z1969 37),Z3522,(R u37 Z1969 37),(R u37 Z1969 37)⟩⟩,⟨⟨(R u1 Z408 1),Z2394,Z3883,(R u1 Z408 1)⟩,⟨(R u21 Z1077 21),Z2806,Z4063,(R u21 Z1077 21)⟩,⟨(R u96 Z1589 96),Z3206,(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R u57 Z2080 57),Z3598,(R u57 Z2080 57),(R u57 Z2080 57)⟩⟩,⟨⟨Z532,Z2541,Z3945,Z532⟩,⟨(R u57 Z1251 57),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4140,(R u57 Z1251 57)⟩,⟨(R (R Z1760 u66 66) u97 97),(R u96 Z3303 96),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R (R Z2194 u44 44) u59 59),Z3707,(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩⟩,⟨⟨Z766,Z2649,(R u81 Z3986 81),Z766⟩,⟨(R Z1363 u59 59),(R u121 Z3026 121),(R Z1363 u59 59),(R Z1363 u59 59)⟩,⟨(R Z1839 u44 44),Z3339,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2266,Z3763,Z2266,Z2266⟩⟩⟩,⟨⟨⟨Z151,Z2365,Z3854,Z151⟩,⟨Z997,Z2688,Z4039,Z997⟩,⟨(R u96 Z1538 96),(R u57 Z3106 57),(R u96 Z1538 96),(R u96 Z1538 96)⟩,⟨(R u101 Z1997 101),Z3564,(R u101 Z1997 101),(R u101 Z1997 101)⟩⟩,⟨⟨Z476,Z2409,Z3896,Z476⟩,⟨(R u21 Z1085 21),(R u120 Z2837 120),Z4107,(R u21 Z1085 21)⟩,⟨(R u96 (R (R Z1655 u80 80) u92 92) 96),(R (R Z3232 u59 59) u64 64),(R u96 (R (R Z1655 u80 80) u92 92) 96),(R u96 (R (R Z1655 u80 80) u92 92) 96)⟩,⟨Z2117,Z3632,Z2117,Z2117⟩⟩,⟨⟨(R u76 Z548 76),Z2579,Z3952,(R u76 Z548 76)⟩,⟨(R Z1310 u58 58),(R u121 Z2937 121),Z4153,(R Z1310 u58 58)⟩,⟨Z1771,(R u96 Z3309 96),Z1771,Z1771⟩,⟨Z2220,Z3713,Z2220,Z2220⟩⟩,⟨⟨Z781,Z2656,(R u81 Z4000 81),Z781⟩,⟨(R (R (R Z1389 u83 83) u89 89) u92 92),(R u121 Z3036 121),(R (R (R Z1389 u83 83) u89 89) u92 92),(R (R (R Z1389 u83 83) u89 89) u92 92)⟩,⟨(R Z1844 u44 44),Z3424,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2270,Z3776,Z2270,Z2270⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z2330,Z3786,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z898,Z2667,(R u81 Z4016 81),Z898⟩,⟨Z1403,(R (R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64) u188 188),Z1403,Z1403⟩,⟨(R u37 Z1910 37),Z3509,(R u37 Z1910 37),(R u37 Z1910 37)⟩⟩,⟨⟨(R (R Z190 u66 66) u67 67),Z2377,Z3874,(R (R Z190 u66 66) u67 67)⟩,⟨Z1034,Z2753,Z4047,Z1034⟩,⟨Z1565,(R u57 Z3124 57),Z1565,Z1565⟩,⟨(R u120 Z2045 120),Z3572,(R u120 Z2045 120),(R u120 Z2045 120)⟩⟩,⟨⟨(R u76 Z498 76),(R (R Z2458 u44 44) u64 64),Z3910,(R u76 Z498 76)⟩,⟨Z1182,(R u120 Z2908 120),Z4125,Z1182⟩,⟨Z1724,Z3291,Z1724,Z1724⟩,⟨(R Z2142 u58 58),Z3653,(R Z2142 u58 58),(R Z2142 u58 58)⟩⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u92 92),(R Z2615 u59 59),(R u81 Z3962 81),(R (R (R u76 Z614 76) u80 80) u92 92)⟩,⟨(R (R (R Z1335 u82 82) u89 89) u92 92),(R u121 Z2976 121),(R (R (R Z1335 u82 82) u89 89) u92 92),(R (R (R Z1335 u82 82) u89 89) u92 92)⟩,⟨(R Z1788 u33 33),Z3323,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R u76 Z2256 76),Z3722,(R u76 Z2256 76),(R u76 Z2256 76)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z2341,Z3823,(R u1 Z43 1)⟩,⟨Z941,(R u120 Z2680 120),Z4024,Z941⟩,⟨(R u21 Z1456 21),Z3099,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R u101 Z1941 101),Z3517,(R u101 Z1941 101),(R u101 Z1941 101)⟩⟩,⟨⟨Z353,Z2389,Z3880,Z353⟩,⟨(R (R (R Z1039 u82 82) u83 83) u92 92),(R (R Z2777 u53 53) u56 56),Z4056,(R (R (R Z1039 u82 82) u83 83) u92 92)⟩,⟨(R Z1574 u32 32),(R (R Z3179 u58 58) u64 64),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u57 Z2067 57),Z3578,(R u57 Z2067 57),(R u57 Z2067 57)⟩⟩,⟨⟨Z512,(R Z2487 u80 80),(R u81 Z3942 81),Z512⟩,⟨(R u120 (R u96 Z1228 96) 120),(R u57 Z2926 57),Z4133,(R u120 (R u96 Z1228 96) 120)⟩,⟨(R Z1734 u33 33),(R u96 Z3297 96),(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨Z2170,Z3665,Z2170,Z2170⟩⟩,⟨⟨Z683,(R (R Z2642 u83 83) u113 113),Z3980,Z683⟩,⟨(R (R Z1340 u82 82) u92 92),(R u121 Z2980 121),(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨Z1818,Z3331,Z1818,Z1818⟩,⟨Z2263,Z3756,Z2263,Z2263⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z2347,Z3835,(R u1 Z102 1)⟩,⟨Z956,(R u120 Z2685 120),Z4033,Z956⟩,⟨Z1519,(R Z3103 u92 92),Z1519,Z1519⟩,⟨(R u37 Z1970 37),Z3524,(R u37 Z1970 37),(R u37 Z1970 37)⟩⟩,⟨⟨(R u1 Z411 1),Z2399,Z3884,(R u1 Z411 1)⟩,⟨(R u21 Z1078 21),Z2823,Z4064,(R u21 Z1078 21)⟩,⟨(R u96 Z1636 96),Z3207,(R u96 Z1636 96),(R u96 Z1636 96)⟩,⟨(R u57 Z2083 57),Z3602,(R u57 Z2083 57),(R u57 Z2083 57)⟩⟩,⟨⟨(R Z534 u12 12),(R Z2562 u58 58),Z3949,(R Z534 u12 12)⟩,⟨Z1288,(R u121 Z2930 121),Z4141,Z1288⟩,⟨(R (R Z1761 u66 66) u97 97),(R u120 (R u96 Z3305 96) 120),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R (R Z2195 u44 44) u59 59),Z3708,(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩⟩,⟨⟨(R Z771 u80 80),Z2650,(R u81 Z3994 81),(R Z771 u80 80)⟩,⟨(R Z1364 u59 59),(R u121 Z3027 121),(R Z1364 u59 59),(R Z1364 u59 59)⟩,⟨(R Z1840 u44 44),Z3341,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u76 Z2267 76),Z3769,(R u76 Z2267 76),(R u76 Z2267 76)⟩⟩⟩,⟨⟨⟨Z160,Z2367,Z3861,Z160⟩,⟨Z1011,(R u120 Z2690 120),Z4040,Z1011⟩,⟨(R u96 Z1539 96),(R u57 Z3111 57),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u101 Z2000 101),Z3566,(R u101 Z2000 101),(R u101 Z2000 101)⟩⟩,⟨⟨Z478,Z2413,Z3897,Z478⟩,⟨(R u21 Z1130 21),(R u120 Z2886 120),Z4111,(R u21 Z1130 21)⟩,⟨(R u96 (R (R Z1657 u80 80) u92 92) 96),(R (R Z3233 u59 59) u64 64),(R u96 (R (R Z1657 u80 80) u92 92) 96),(R u96 (R (R Z1657 u80 80) u92 92) 96)⟩,⟨Z2135,Z3635,Z2135,Z2135⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z2589 u82 82) u113 113),Z3953,(R u76 Z595 76)⟩,⟨(R Z1311 u58 58),(R u121 (R (R Z2945 u89 89) u113 113) 121),Z4167,(R Z1311 u58 58)⟩,⟨Z1773,Z3317,Z1773,Z1773⟩,⟨Z2221,Z3715,Z2221,Z2221⟩⟩,⟨⟨Z786,Z2657,(R u81 Z4002 81),Z786⟩,⟨(R (R Z1390 u89 89) u92 92),(R u121 Z3038 121),(R (R Z1390 u89 89) u92 92),(R (R Z1390 u89 89) u92 92)⟩,⟨Z1848,Z3427,Z1848,Z1848⟩,⟨Z2299,Z3780,Z2299,Z2299⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z2335,Z3789,(R u1 Z37 1)⟩,⟨Z899,(R u120 Z2674 120),Z4017,Z899⟩,⟨Z1409,(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188),Z1409,Z1409⟩,⟨(R u37 Z1911 37),Z3512,(R u37 Z1911 37),(R u37 Z1911 37)⟩⟩,⟨⟨(R (R (R Z298 u66 66) u69 69) u86 86),Z2382,Z3875,(R (R (R Z298 u66 66) u69 69) u86 86)⟩,⟨(R (R (R Z1036 u82 82) u83 83) u92 92),Z2770,Z4048,(R (R (R Z1036 u82 82) u83 83) u92 92)⟩,⟨Z1566,(R u121 Z3132 121),Z1566,Z1566⟩,⟨(R u120 Z2051 120),Z3574,(R u120 Z2051 120),(R u120 Z2051 120)⟩⟩,⟨⟨(R u76 Z501 76),(R Z2483 u80 80),Z3911,(R u76 Z501 76)⟩,⟨(R u96 Z1225 96),(R u57 Z2923 57),Z4126,(R u96 Z1225 96)⟩,⟨Z1726,(R u96 Z3294 96),Z1726,Z1726⟩,⟨(R (R Z2143 u44 44) u58 58),Z3656,(R (R Z2143 u44 44) u58 58),(R (R Z2143 u44 44) u58 58)⟩⟩,⟨⟨(R (R (R u76 Z616 76) u80 80) u92 92),(R Z2616 u59 59),Z3963,(R (R (R u76 Z616 76) u80 80) u92 92)⟩,⟨(R (R (R Z1336 u82 82) u89 89) u92 92),(R u121 Z2977 121),(R (R (R Z1336 u82 82) u89 89) u92 92),(R (R (R Z1336 u82 82) u89 89) u92 92)⟩,⟨Z1799,Z3325,Z1799,Z1799⟩,⟨(R u76 Z2258 76),Z3724,(R u76 Z2258 76),(R u76 Z2258 76)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z2342,Z3825,(R u1 Z44 1)⟩,⟨Z944,Z2681,Z4025,Z944⟩,⟨Z1500,(R Z3100 u92 92),Z1500,Z1500⟩,⟨Z1958,Z3519,Z1958,Z1958⟩⟩,⟨⟨(R Z404 u80 80),Z2390,Z3881,(R Z404 u80 80)⟩,⟨(R (R Z1041 u82 82) u92 92),(R u120 Z2790 120),Z4057,(R (R Z1041 u82 82) u92 92)⟩,⟨(R u96 Z1585 96),(R (R Z3181 u58 58) u64 64),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u57 Z2070 57),Z3579,(R u57 Z2070 57),(R u57 Z2070 57)⟩⟩,⟨⟨Z528,(R u57 Z2490 57),Z3943,Z528⟩,⟨(R u57 Z1239 57),(R u57 Z2927 57),Z4134,(R u57 Z1239 57)⟩,⟨(R Z1735 u33 33),(R u120 Z3301 120),(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R (R Z2191 u44 44) u59 59),Z3668,(R (R Z2191 u44 44) u59 59),(R (R Z2191 u44 44) u59 59)⟩⟩,⟨⟨Z703,(R (R Z2644 u83 83) u113 113),(R u81 Z3982 81),Z703⟩,⟨Z1341,(R u121 Z2981 121),Z1341,Z1341⟩,⟨Z1822,Z3333,Z1822,Z1822⟩,⟨(R u76 Z2264 76),Z3758,(R u76 Z2264 76),(R u76 Z2264 76)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z2348,Z3840,(R u1 Z103 1)⟩,⟨Z989,(R u120 Z2686 120),Z4034,Z989⟩,⟨(R Z1521 u32 32),(R Z3104 u92 92),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R u101 Z1985 101),Z3525,(R u101 Z1985 101),(R u101 Z1985 101)⟩⟩,⟨⟨Z459,Z2401,Z3885,Z459⟩,⟨(R u21 Z1080 21),Z2824,Z4105,(R u21 Z1080 21)⟩,⟨(R u96 (R (R Z1653 u80 80) u92 92) 96),Z3211,(R u96 (R (R Z1653 u80 80) u92 92) 96),(R u96 (R (R Z1653 u80 80) u92 92) 96)⟩,⟨(R u121 Z2093 121),Z3608,(R u121 Z2093 121),(R u121 Z2093 121)⟩⟩,⟨⟨(R u76 Z544 76),(R Z2563 u58 58),Z3950,(R u76 Z544 76)⟩,⟨Z1294,(R u121 Z2933 121),Z4147,Z1294⟩,⟨Z1765,(R u120 Z3307 120),Z1765,Z1765⟩,⟨Z2218,Z3710,Z2218,Z2218⟩⟩,⟨⟨(R Z773 u80 80),Z2651,(R u81 Z3996 81),(R Z773 u80 80)⟩,⟨(R Z1365 u59 59),(R u121 Z3028 121),(R Z1365 u59 59),(R Z1365 u59 59)⟩,⟨(R Z1842 u44 44),Z3412,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u76 Z2268 76),Z3774,(R u76 Z2268 76),(R u76 Z2268 76)⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),Z2370,Z3866,(R u76 Z184 76)⟩,⟨Z1013,(R u120 Z2691 120),Z4041,Z1013⟩,⟨(R u96 Z1542 96),(R u57 Z3112 57),(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨Z2016,Z3568,Z2016,Z2016⟩⟩,⟨⟨Z479,Z2415,(R u81 Z3899 81),Z479⟩,⟨(R u21 Z1131 21),(R u120 Z2887 120),Z4113,(R u21 Z1131 21)⟩,⟨(R u96 (R (R Z1658 u80 80) u92 92) 96),(R (R Z3234 u59 59) u64 64),(R u96 (R (R Z1658 u80 80) u92 92) 96),(R u96 (R (R Z1658 u80 80) u92 92) 96)⟩,⟨(R (R Z2138 u44 44) u58 58),Z3639,(R (R Z2138 u44 44) u58 58),(R (R Z2138 u44 44) u58 58)⟩⟩,⟨⟨(R u76 Z606 76),(R (R Z2591 u82 82) u113 113),Z3954,(R u76 Z606 76)⟩,⟨(R Z1312 u58 58),(R u121 Z2973 121),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z1774,Z3318,Z1774,Z1774⟩,⟨Z2252,Z3716,Z2252,Z2252⟩⟩,⟨⟨Z792,Z2661,(R u81 Z4004 81),Z792⟩,⟨(R (R (R Z1391 u83 83) u89 89) u92 92),(R u121 Z3040 121),(R (R (R Z1391 u83 83) u89 89) u92 92),(R (R (R Z1391 u83 83) u89 89) u92 92)⟩,⟨Z1854,Z3488,Z1854,Z1854⟩,⟨(R u101 Z2304 101),Z3782,(R u101 Z2304 101),(R u101 Z2304 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z2336,Z3792,(R u1 Z38 1)⟩,⟨(R Z904 u17 17),Z2675,Z4018,(R Z904 u17 17)⟩,⟨(R (R Z1415 u12 12) u32 32),(R (R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64) u188 188),(R (R Z1415 u12 12) u32 32),(R (R Z1415 u12 12) u32 32)⟩,⟨(R u101 Z1937 101),Z3514,(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩,⟨⟨(R (R (R Z349 u67 67) u69 69) u87 87),Z2385,Z3876,(R (R (R Z349 u67 67) u69 69) u87 87)⟩,⟨(R (R (R Z1037 u82 82) u83 83) u92 92),Z2771,Z4049,(R (R (R Z1037 u82 82) u83 83) u92 92)⟩,⟨Z1571,(R (R Z3155 u93 93) u117 117),Z1571,Z1571⟩,⟨Z2055,Z3575,Z2055,Z2055⟩⟩,⟨⟨Z504,(R Z2484 u80 80),Z3917,Z504⟩,⟨(R u120 (R u96 Z1226 96) 120),(R u57 Z2924 57),Z4130,(R u120 (R u96 Z1226 96) 120)⟩,⟨Z1727,(R u120 Z3295 120),Z1727,Z1727⟩,⟨Z2164,Z3658,Z2164,Z2164⟩⟩,⟨⟨(R (R (R u76 Z617 76) u80 80) u92 92),(R Z2618 u59 59),Z3971,(R (R (R u76 Z617 76) u80 80) u92 92)⟩,⟨(R (R Z1337 u89 89) u92 92),(R u121 Z2978 121),(R (R Z1337 u89 89) u92 92),(R (R Z1337 u89 89) u92 92)⟩,⟨(R (R Z1813 u67 67) u97 97),Z3327,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u76 Z2259 76),Z3735,(R u76 Z2259 76),(R u76 Z2259 76)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2345,Z3830,(R u1 Z45 1)⟩,⟨Z945,Z2682,Z4026,Z945⟩,⟨Z1507,(R Z3101 u92 92),Z1507,Z1507⟩,⟨(R u37 Z1960 37),Z3521,(R u37 Z1960 37),(R u37 Z1960 37)⟩⟩,⟨⟨(R Z405 u80 80),Z2392,Z3882,(R Z405 u80 80)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u120 Z2791 120),Z4058,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u96 Z1586 96),Z3205,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u57 Z2074 57),Z3583,(R u57 Z2074 57),(R u57 Z2074 57)⟩⟩,⟨⟨Z531,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3944,Z531⟩,⟨(R u57 Z1248 57),(R u57 Z2928 57),Z4138,(R u57 Z1248 57)⟩,⟨Z1752,Z3302,Z1752,Z1752⟩,⟨(R (R Z2193 u44 44) u59 59),Z3670,(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩⟩,⟨⟨Z704,Z2647,(R u81 Z3984 81),Z704⟩,⟨Z1353,(R u121 Z2982 121),Z1353,Z1353⟩,⟨Z1831,Z3337,Z1831,Z1831⟩,⟨(R u76 Z2265 76),Z3759,(R u76 Z2265 76),(R u76 Z2265 76)⟩⟩⟩,⟨⟨⟨Z141,Z2359,Z3841,Z141⟩,⟨Z992,Z2687,Z4038,Z992⟩,⟨(R Z1524 u32 32),Z3105,(R Z1524 u32 32),(R Z1524 u32 32)⟩,⟨(R u101 Z1996 101),Z3563,(R u101 Z1996 101),(R u101 Z1996 101)⟩⟩,⟨⟨Z469,Z2402,Z3886,Z469⟩,⟨(R u21 Z1081 21),(R (R Z2829 u53 53) u56 56),Z4106,(R u21 Z1081 21)⟩,⟨(R u96 (R Z1654 u92 92) 96),Z3231,(R u96 (R Z1654 u92 92) 96),(R u96 (R Z1654 u92 92) 96)⟩,⟨(R (R Z2112 u73 73) u97 97),Z3613,(R (R Z2112 u73 73) u97 97),(R (R Z2112 u73 73) u97 97)⟩⟩,⟨⟨(R u76 Z545 76),(R Z2565 u58 58),Z3951,(R u76 Z545 76)⟩,⟨Z1296,(R u121 Z2935 121),Z4152,Z1296⟩,⟨Z1770,(R u120 (R u96 Z3308 96) 120),Z1770,Z1770⟩,⟨Z2219,Z3712,Z2219,Z2219⟩⟩,⟨⟨(R Z775 u80 80),Z2655,(R u81 Z3998 81),(R Z775 u80 80)⟩,⟨(R (R (R Z1388 u83 83) u89 89) u92 92),(R u121 Z3029 121),(R (R (R Z1388 u83 83) u89 89) u92 92),(R (R (R Z1388 u83 83) u89 89) u92 92)⟩,⟨(R Z1843 u44 44),Z3415,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u76 Z2269 76),Z3775,(R u76 Z2269 76),(R u76 Z2269 76)⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z2371,Z3868,(R u76 Z185 76)⟩,⟨Z1014,Z2693,Z4042,Z1014⟩,⟨(R (R Z1551 u86 86) u93 93),(R u57 Z3117 57),(R (R Z1551 u86 86) u93 93),(R (R Z1551 u86 86) u93 93)⟩,⟨Z2022,Z3569,Z2022,Z2022⟩⟩,⟨⟨(R Z480 u12 12),Z2426,Z3900,(R Z480 u12 12)⟩,⟨(R u21 Z1133 21),(R u120 Z2889 120),Z4117,(R u21 Z1133 21)⟩,⟨Z1712,(R Z3237 u59 59),Z1712,Z1712⟩,⟨(R (R Z2140 u44 44) u58 58),Z3645,(R (R Z2140 u44 44) u58 58),(R (R Z2140 u44 44) u58 58)⟩⟩,⟨⟨(R (R (R u76 Z612 76) u80 80) u92 92),Z2594,Z3959,(R (R (R u76 Z612 76) u80 80) u92 92)⟩,⟨(R Z1313 u58 58),(R u121 Z2974 121),(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z1782,Z3321,Z1782,Z1782⟩,⟨(R u76 Z2253 76),Z3718,(R u76 Z2253 76),(R u76 Z2253 76)⟩⟩,⟨⟨Z894,Z2662,(R u81 Z4012 81),Z894⟩,⟨Z1396,(R u121 Z3041 121),Z1396,Z1396⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3496,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53)⟩,⟨(R u101 Z2310 101),Z3783,(R u101 Z2310 101),(R u101 Z2310 101)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1877090 ok1877090)
