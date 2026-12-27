import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2614025 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 3691421747) (lf 68725718605909) (lf 3473749)) (node (lf 5570224147) (lf 68723570810925) (lf 141302345441489) (lf 139647641436176)) (node (lf 10330320810210796666888) (lf 5704884293) (lf 2105529) (lf 10330320810210796666888)) (node (lf 98967590576260) (lf 663569) (lf 3277077) (lf 98967590576260))) (node (node (lf 11074183301) (lf 103916265447573) (lf 139103322218715) (lf 3408225)) (node (lf 46732801155093) (lf 139101174472877) (lf 1941613) (lf 117658213859356)) (node (lf 1270046982634954770) (lf 4765294601) (lf 1711436586065690684) (lf 1270046982634954770)) (node (lf 162730942431240) (lf 1744981) (lf 3506473) (lf 162730942431240))) (node (node (lf 13356032135) (lf 9076653869361651925158) (lf 9298154428528259072156) (lf 3408241)) (node (lf 99516071190661) (lf 69823216705591) (lf 140203773255855) (lf 116560447045686)) (node (lf 8117414157133615939724) (lf 7315497029) (lf 141304358756543) (lf 8117414157133615939724)) (node (lf 12684992677) (lf 122610110881943) (lf 3473719) (lf 12684992677))) (node (node (lf 95118293082253) (lf 94905178124558541550665754) (lf 140202833862863) (lf 3539325)) (node (lf 47832446984211) (lf 1441187619047702560) (lf 2056439) (lf 139653010145376)) (node (lf 123705863938201) (lf 14966989007) (lf 1157564759124213952) (lf 123705863938201)) (node (lf 1450033) (lf 14564368537) (lf 3227973) (lf 1450033)))) (node (node (node (lf 9798992004) (lf 3691405331) (lf 68725987057749) (lf 3408215)) (node (lf 14161207443) (lf 95509714830349899919622172) (lf 9445746397716005126304) (lf 100065759117336)) (node (lf 1261025489527668744) (lf 14295801989) (lf 8389615707) (lf 1261025489527668744)) (node (lf 3691307015) (lf 114912791199888) (lf 3473689) (lf 3691307015))) (node (node (lf 1543577607) (lf 846776247694688404) (lf 139103053766813) (lf 3514795)) (node (lf 46732801122309) (lf 139100905971869) (lf 16980484301) (lf 1474612)) (node (lf 119859250954395) (lf 180325276237832) (lf 1153060609606910172) (lf 119859250954395)) (node (lf 1532077) (lf 1531270608053633044) (lf 3260715) (lf 1532077))) (node (node (lf 73735) (lf 106115288719541) (lf 53332690001999) (lf 3506545)) (node (lf 117108525670533) (lf 140200686117051) (lf 7449976881) (lf 139650191573046)) (node (lf 35736342732825) (lf 15906513101) (lf 9445881521099197104318) (lf 35736342732825)) (node (lf 1433647) (lf 9076798002144061571222) (lf 3178813) (lf 1433647))) (node (node (lf 918828892453707908) (lf 1548349) (lf 1144036915530088654) (lf 3441023)) (node (lf 100615582834823) (lf 106115691389089) (lf 2056419) (lf 100615582834823)) (node (lf 106113677861009) (lf 13893165199) (lf 3252619) (lf 106113677861009)) (node (lf 4362477613) (lf 6376104027) (lf 3457353) (lf 4362477613)))) (node (node (node (lf 2483200005) (lf 12282388627) (lf 68725987057693) (lf 3539287)) (node (lf 29138736029715) (lf 139101174472891) (lf 1941669) (lf 123155503644696)) (node (lf 101715631349909) (lf 712775) (lf 17114833147) (lf 101715631349909)) (node (lf 3691307015) (lf 5704933395) (lf 3293467) (lf 3691307015))) (node (node (lf 10134560903) (lf 1396149973036711974) (lf 139103322218701) (lf 3424615)) (node (lf 99516071190675) (lf 9298023808194401632412) (lf 1957999) (lf 1753174)) (node (lf 51129505521685) (lf 1794253) (lf 1153060608667254972) (lf 51129505521685)) (node (lf 4094042157) (lf 972894631594852500) (lf 3391797) (lf 4094042157))) (node (node (lf 1677860873) (lf 12953526455) (lf 69825364418639) (lf 3187075)) (node (lf 7822122132367603810436) (lf 140200551866551) (lf 202317522141232) (lf 138551351017536)) (node (lf 53330676293661) (lf 5436465223) (lf 141304359002337) (lf 53330676293661)) (node (lf 12819243183) (lf 123709622509781) (lf 3375425) (lf 12819243183))) (node (node (lf 113261375774854) (lf 68723570860061) (lf 1585320401457348688) (lf 83572547584016)) (node (lf 118209782145159) (lf 141300197728433) (lf 1859763) (lf 118209782145159)) (node (lf 1008911880453062808) (lf 6510223439) (lf 3350935) (lf 1008911880453062808)) (node (lf 532529) (lf 14967070931) (lf 3244363) (lf 532529)))) (node (node (node (lf 10000343173) (lf 1387141674136125460) (lf 68725718491165) (lf 3211615)) (node (lf 29139004497941) (lf 106115557138605) (lf 196819964149830) (lf 98966515908636)) (node (lf 7969822190145161576596) (lf 5839052807) (lf 17114816699) (lf 7969822190145161576596)) (node (lf 3288653861) (lf 14698586323) (lf 3375401) (lf 3288653861))) (node (node (lf 11208351879) (lf 11437260579116744491030) (lf 139103053717661) (lf 3309933)) (node (lf 117110136283283) (lf 69823350956091) (lf 8523735119) (lf 100067638165556)) (node (lf 88521223348365) (lf 5436448837) (lf 1720444884832075838) (lf 88521223348365)) (node (lf 7315365933) (lf 1540282755446358086) (lf 3522869) (lf 7315365933))) (node (node (lf 84122371432583) (lf 12416622745) (lf 123710025195735) (lf 3416479)) (node (lf 47830433718291) (lf 1581121) (lf 1007667) (lf 138552693194836)) (node (lf 53330676293649) (lf 7449862223) (lf 17249050849) (lf 53330676293649)) (node (lf 16040452263) (lf 123709622509721) (lf 3506497) (lf 16040452263))) (node (node (lf 7674638256168252850316) (lf 35738221912093) (lf 1585320401323032608) (lf 105562780467216)) (node (lf 1253401) (lf 9445602264933595545760) (lf 2023607) (lf 1253401)) (node (lf 1315079681447600132) (lf 663629) (lf 3514795) (lf 1315079681447600132)) (node (lf 106114751766673) (lf 1810525) (lf 3359055) (lf 106114751766673))))) (node (node (node (node (lf 1106053) (lf 3959857203) (lf 51133398294557) (lf 3490133)) (node (lf 10134659219) (lf 68723570810909) (lf 9445746397716005191888) (lf 85772107743256)) (node (lf 1261025489527685140) (lf 5704818693) (lf 140753998905528) (lf 1261025489527685140)) (node (lf 1368103) (lf 6510223377) (lf 3375385) (lf 1368103))) (node (node (lf 13221666949) (lf 846777897163571364) (lf 123709890977949) (lf 3440993)) (node (lf 29139004465157) (lf 139101174472861) (lf 8389501005) (lf 123155772080156)) (node (lf 1270064574820999186) (lf 180325276237892) (lf 1711436586065559612) (lf 1270064574820999186)) (node (lf 385069) (lf 51132995510293) (lf 3522857) (lf 385069))) (node (node (lf 1122313) (lf 9076653869361651925142) (lf 1826911) (lf 3441009)) (node (lf 117108257235077) (lf 69823216672815) (lf 17047609550) (lf 117659958689846)) (node (lf 8117414157133615890572) (lf 7315628109) (lf 9445881521099734106334) (lf 8117414157133615890572)) (node (lf 12684992653) (lf 118211661586583) (lf 3506487) (lf 12684992653))) (node (node (lf 112710479126669) (lf 12819341499) (lf 140202699612375) (lf 3359103)) (node (lf 47832446984199) (lf 1441187619047604256) (lf 2023651) (lf 139654889193596)) (node (lf 106113677893777) (lf 16040730831) (lf 3162371) (lf 106113677893777)) (node (lf 4362477615) (lf 15101272217) (lf 3375433) (lf 4362477615)))) (node (node (node (lf 1409359877) (lf 12282405043) (lf 53332555767837) (lf 3424599)) (node (lf 7748434236364146507923) (lf 95509714830349899516968988) (lf 9445746397715736690848) (lf 105563317338136)) (node (lf 101715631349911) (lf 1630279) (lf 8389615675) (lf 101715631349911)) (node (lf 450599) (lf 1728595) (lf 3490073) (lf 450599))) (node (node (lf 4764803079) (lf 846777897163456660) (lf 123709890928845) (lf 3539297)) (node (lf 83418980732527781374738436) (lf 139100905906333) (lf 16980484269) (lf 1490998)) (node (lf 119859250946194) (lf 180325276221448) (lf 1153060609606910140) (lf 119859250946194)) (node (lf 1532079) (lf 1531274456545656852) (lf 3309867) (lf 1532079))) (node (node (lf 1677795333) (lf 101717107974297) (lf 69825498701911) (lf 3539313)) (node (lf 117110136348821) (lf 106115691372719) (lf 202317522370640) (lf 116561118134336)) (node (lf 53328528777241) (lf 14832738501) (lf 9445881518900173848766) (lf 53328528777241)) (node (lf 4228243495) (lf 9076770979996205891734) (lf 3277117) (lf 4228243495))) (node (node (lf 96216999387271) (lf 35738222026805) (lf 1843297) (lf 3473791)) (node (lf 118207768879239) (lf 141300197744801) (lf 2056403) (lf 118207768879239)) (node (lf 123705863905425) (lf 16040845519) (lf 3260675) (lf 123705863905425)) (node (lf 401453) (lf 104576584825608357357961242) (lf 3490121) (lf 401453)))) (node (node (node (lf 4630683653) (lf 1482805) (lf 68725718556749) (lf 3391835)) (node (lf 46730922074131) (lf 103916399665309) (lf 1613989) (lf 138548666662936)) (node (lf 119307817394325) (lf 5839052807) (lf 16980599003) (lf 119307817394325)) (node (lf 100617059360903) (lf 6107619411) (lf 3293473) (lf 100617059360903))) (node (node (lf 11208302727) (lf 1396149973036711958) (lf 123709890863261) (lf 3457383)) (node (lf 117108257235091) (lf 9298023808193998979228) (lf 1040495) (lf 1835104)) (node (lf 51131384602653) (lf 1794255) (lf 2089087) (lf 51131384602653)) (node (lf 7315267629) (lf 990910679573102740) (lf 3424565) (lf 7315267629))) (node (node (lf 1677860873) (lf 12416639129) (lf 12913153249393756520526) (lf 3219847)) (node (lf 7822230220957683957892) (lf 140200551833775) (lf 202317387923504) (lf 139650862661696)) (node (lf 35736342700049) (lf 6376005711) (lf 141304359002305) (lf 35736342700049)) (node (lf 16040468655) (lf 14564384981) (lf 3408193) (lf 16040468655))) (node (node (lf 6493974569610265067656) (lf 35738221977645) (lf 1585320401457348640) (lf 85771570872336)) (node (lf 819738705199775878) (lf 141300197728417) (lf 1728691) (lf 819738705199775878)) (node (lf 1351717) (lf 663631) (lf 3416479) (lf 1351717)) (node (lf 401425) (lf 16846151899) (lf 3260747) (lf 401425)))) (node (node (node (lf 11074084997) (lf 1387137825643986964) (lf 105181121531399715726917660) (lf 3244383)) (node (lf 46731190542357) (lf 106115557138589) (lf 196819964149798) (lf 100066027552796)) (node (lf 7969822186296669536392) (lf 118211393151111) (lf 2072701) (lf 7969822186296669536392)) (node (lf 162730942447652) (lf 14295916691) (lf 3408169) (lf 162730942447652))) (node (node (lf 13355835527) (lf 105015777091735) (lf 139103053652125) (lf 3342701)) (node (lf 86321931657349) (lf 35738356211759) (lf 8523735087) (lf 123157382692916)) (node (lf 103914654638229) (lf 6241787981) (lf 1720444884831944766) (lf 103914654638229)) (node (lf 11879686309) (lf 1540282755446358038) (lf 3359031) (lf 11879686309))) (node (node (lf 84122371432581) (lf 12953526425) (lf 140202833862875) (lf 3441021)) (node (lf 30238247673863) (lf 35738356260897) (lf 811091) (lf 139652204838996)) (node (lf 10625756950164750401552) (lf 7449731087) (lf 17249050817) (lf 10625756950164750401552)) (node (lf 16040583343) (lf 14564384921) (lf 3522881) (lf 16040583343))) (node (node (lf 7674638256168252850312) (lf 68723839311917) (lf 123710025179297) (lf 116557896908816)) (node (lf 18143619768341) (lf 9445602264933327044768) (lf 17114783959) (lf 18143619768341)) (node (lf 99517413499013) (lf 6510223437) (lf 3547567) (lf 99517413499013)) (node (lf 105564995961004) (lf 53332555817045) (lf 3375445) (lf 105564995961004))))) (node (node (node (node (lf 1204357) (lf 3557187603) (lf 68725718605853) (lf 3539285)) (node (lf 10403094675) (lf 68723570745373) (lf 8302034753247350751392) (lf 1245208)) (node (lf 1261021641035644936) (lf 1459212463857246212) (lf 2056315) (lf 1261021641035644936)) (node (lf 3691372583) (lf 123709085573265) (lf 3408153) (lf 3691372583))) (node (node (lf 13221798021) (lf 846777897163571348) (lf 139103053766869) (lf 3473761)) (node (lf 46731190509573) (lf 103915996946589) (lf 8389500973) (lf 138548935098396)) (node (lf 102265051635858) (lf 1477224662940811272) (lf 1711436585126035516) (lf 102265051635858)) (node (lf 163831125229612) (lf 1531274456545771588) (lf 3162411) (lf 163831125229612))) (node (node (lf 1677795335) (lf 9076626847213796245654) (lf 53332690034775) (lf 3457393)) (node (lf 117110136316053) (lf 11732696719620923932718) (lf 16040706222) (lf 123157516910646)) (node (lf 1318945) (lf 14027432133) (lf 9445881521099734106302) (lf 1318945)) (node (lf 15906349229) (lf 9076798002144061571270) (lf 3522871) (lf 15906349229))) (node (node (lf 112710479093893) (lf 12685107355) (lf 140202699579599) (lf 3383707)) (node (lf 100615582834835) (lf 1441187618913386528) (lf 2023635) (lf 100615582834835)) (node (lf 123705863938193) (lf 14966972615) (lf 3187075) (lf 123705863938193)) (node (lf 401455) (lf 1008925627905638552) (lf 3408201) (lf 401455)))) (node (node (node (lf 2483101701) (lf 12550840499) (lf 68725987057741) (lf 3473751)) (node (lf 1220629) (lf 106115557187765) (lf 9445746396616225063072) (lf 116558433779736)) (node (lf 119307817394327) (lf 5839118407) (lf 8523833435) (lf 119307817394327)) (node (lf 319495) (lf 5839167571) (lf 3522841) (lf 319495))) (node (node (lf 2617434119) (lf 1499191) (lf 139103322218709) (lf 3359079)) (node (lf 83418980840616371454885892) (lf 7084401006900703232156) (lf 139104127393965) (lf 1572928)) (node (lf 1286173) (lf 181425459019852) (lf 1153060609606779068) (lf 1286173)) (node (lf 12483674284) (lf 990910679573217476) (lf 3326251) (lf 12483674284))) (node (node (lf 1677795333) (lf 12416639157) (lf 69825498701903) (lf 3252619)) (node (lf 117110136283269) (lf 140200686117047) (lf 202317522370608) (lf 117660629778496)) (node (lf 35736342732817) (lf 15906611405) (lf 9408965512754617893054) (lf 35736342732817)) (node (lf 7449600047) (lf 9076798002144061472918) (lf 3309885) (lf 7449600047))) (node (node (lf 113809185431687) (lf 68723839311931) (lf 53332690051153) (lf 3506559)) (node (lf 118209782161559) (lf 106115557171361) (lf 2056371) (lf 118209782161559)) (node (lf 123708011454617) (lf 16040714383) (lf 3293443) (lf 123708011454617)) (node (lf 4362477613) (lf 14967087323) (lf 3539273) (lf 4362477613)))) (node (node (node (lf 4630814725) (lf 33538661720085) (lf 51132995575837) (lf 3440987)) (node (lf 29139004465171) (lf 139100906021045) (lf 129757540286628) (lf 139648178307096)) (node (lf 6789122479188201341064) (lf 581639) (lf 16980598971) (lf 6789122479188201341064)) (node (lf 11678310534) (lf 5839151123) (lf 3178789) (lf 11678310534))) (node (node (lf 13355786375) (lf 1396146124410372118) (lf 139103322218653) (lf 3506535)) (node (lf 99516339626131) (lf 1564735) (lf 909391) (lf 2064508)) (node (lf 88521223397525) (lf 14631420108) (lf 69826438225983) (lf 88521223397525)) (node (lf 4094009381) (lf 1761367) (lf 3473717) (lf 4094009381))) (node (node (lf 139273) (lf 106115288703129) (lf 12913288357932669026382) (lf 3375485)) (node (lf 1237015) (lf 864796144299327662) (lf 1007715) (lf 117661971955796)) (node (lf 53328528744465) (lf 6375989319) (lf 17249067233) (lf 53328528744465)) (node (lf 12819226791) (lf 119311441764505) (lf 3440961) (lf 12819226791))) (node (node (lf 7674566190327676371080) (lf 35738221977629) (lf 12986944728738600452128) (lf 1179664)) (node (lf 963853893275631750) (lf 141300197630113) (lf 2089207) (lf 963853893275631750)) (node (lf 3557138469) (lf 6510223439) (lf 3449251) (lf 3557138469)) (node (lf 4362477585) (lf 14967070875) (lf 3293515) (lf 4362477585)))) (node (node (node (lf 13221568645) (lf 1387141674136010772) (lf 105181121517887267174711324) (lf 3318163)) (node (lf 29138736029701) (lf 139101174472885) (lf 196819158614054) (lf 105563585773596)) (node (lf 7969822190145161576584) (lf 13826056326) (lf 68726792364093) (lf 7969822190145161576584)) (node (lf 162730271342600) (lf 14698602707) (lf 3424553) (lf 162730271342600))) (node (node (lf 11208417415) (lf 100617327796375) (lf 8265136760400524181660) (lf 3285391)) (node (lf 99516339658901) (lf 69823350956087) (lf 8523735119) (lf 139650057355316)) (node (lf 6936696433977169445004) (lf 7315529805) (lf 1720444884026638398) (lf 6936696433977169445004)) (node (lf 12685025453) (lf 1540278906820018198) (lf 3408183) (lf 12685025453))) (node (node (lf 83572078723204) (lf 864792845495992472) (lf 123710025162959) (lf 3473789)) (node (lf 47830433718279) (lf 11806208975238779502624) (lf 811059) (lf 139652339056726)) (node (lf 88521223381137) (lf 100949364644900102929432590) (lf 141304224555201) (lf 88521223381137)) (node (lf 16040452239) (lf 15101272277) (lf 3547567) (lf 16040452239))) (node (node (lf 1543675923) (lf 68723839311901) (lf 141302345490641) (lf 117657408552976)) (node (lf 13745439023113) (lf 9445602263833815416992) (lf 17114783927) (lf 13745439023113)) (node (lf 12148121765) (lf 794705) (lf 3383707) (lf 12148121765)) (node (lf 97318457409680) (lf 68725987057755) (lf 3391829) (lf 97318457409680))))) (node (node (node (node (lf 1204359) (lf 3959873587) (lf 53332555767885) (lf 3359063)) (node (lf 10403111059) (lf 95507501207548606221221916) (lf 9445746397716005191840) (lf 98966247473176)) (node (lf 1261025489527685128) (lf 14295867589) (lf 8523849851) (lf 1261025489527685128)) (node (lf 385063) (lf 123709085556881) (lf 3424537) (lf 385063))) (node (node (lf 1105927) (lf 828761849185206420) (lf 121510733455517) (lf 3490145)) (node (lf 46732801187861) (lf 139100905971885) (lf 1639378441399271468) (lf 139648446742556)) (node (lf 119857237680274) (lf 180324605132808) (lf 141304224522429) (lf 119857237680274)) (node (lf 1433773) (lf 1531274456545771540) (lf 3244331) (lf 1433773))) (node (node (lf 1677795335) (lf 9076653869361651826838) (lf 69825498701915) (lf 3482023)) (node (lf 99516339626117) (lf 106115691405495) (lf 7449976913) (lf 138550679928886)) (node (lf 18143888220177) (lf 14832771277) (lf 9445881521099733975230) (lf 18143888220177)) (node (lf 8707709976289488437388) (lf 8191327264458147414166) (lf 3391803) (lf 8707709976289488437388))) (node (node (lf 918820095555379332) (lf 9224227824150620029082) (lf 1144037465621479630) (lf 3408255)) (node (lf 118207768879251) (lf 106115691421873) (lf 2023603) (lf 118207768879251)) (node (lf 123708011454621) (lf 16040714439) (lf 3227907) (lf 123708011454621)) (node (lf 4362477615) (lf 1794139) (lf 3424585) (lf 4362477615)))) (node (node (node (lf 4630585349) (lf 12148170899) (lf 53332555702301) (lf 3490135)) (node (lf 15944596496403) (lf 106115557187741) (lf 1941701) (lf 117657945423896)) (node (lf 119307280507017) (lf 647239) (lf 8523833403) (lf 119307280507017)) (node (lf 3691372583) (lf 6107603027) (lf 3244315) (lf 3691372583))) (node (node (lf 4764917767) (lf 34638307581975) (lf 123709890928797) (lf 3408231)) (node (lf 86321931657363) (lf 9298023808194401697948) (lf 138554371571884) (lf 1736788)) (node (lf 33537051025429) (lf 1695949) (lf 1139548160517701820) (lf 33537051025429)) (node (lf 3288703013) (lf 990910679573217428) (lf 3375413) (lf 3288703013))) (node (node (lf 73733) (lf 106115288719513) (lf 69825364451415) (lf 3449251)) (node (lf 6641530511650192507012) (lf 140200686117039) (lf 1657385143260282928) (lf 123158187999296)) (node (lf 53328528777233) (lf 1695823) (lf 17249067261) (lf 53328528777233)) (node (lf 11879702695) (lf 9076798001593970114710) (lf 3277119) (lf 11879702695))) (node (node (lf 113811198713999) (lf 68723570860085) (lf 53332690051105) (lf 3539327)) (node (lf 118209782145171) (lf 106115557105825) (lf 1859795) (lf 118209782145171)) (node (lf 123708011454609) (lf 1712209) (lf 3326211) (lf 123708011454609)) (node (lf 4362477585) (lf 14832853147) (lf 3195211) (lf 4362477585)))) (node (node (node (lf 9463472261) (lf 1387141674136125476) (lf 68725718556701) (lf 3277149)) (node (lf 46732801122323) (lf 139100906021021) (lf 7449665575) (lf 1277980)) (node (lf 7969714099905612644488) (lf 5839118407) (lf 17114816731) (lf 7969714099905612644488)) (node (lf 12215181446) (lf 14430150867) (lf 3309861) (lf 12215181446))) (node (node (lf 10134610055) (lf 1396149973036613654) (lf 139103053717709) (lf 3539303)) (node (lf 117108525670547) (lf 35738356244535) (lf 909359) (lf 2080894)) (node (lf 103914654638235) (lf 1679437) (lf 1720444884832075870) (lf 103914654638235)) (node (lf 7315234853) (lf 52232641372183) (lf 3506485) (lf 7315234853))) (node (node (lf 204809) (lf 12953526453) (lf 12913288357382577635406) (lf 3391869)) (node (lf 30238247673875) (lf 1144019871287689390) (lf 1007699) (lf 123159530176596)) (node (lf 53330676293657) (lf 5302181903) (lf 17249067201) (lf 53330676293657)) (node (lf 11745419407) (lf 15101272279) (lf 3473729) (lf 11745419407))) (node (node (lf 7674638247921714299016) (lf 68723839311925) (lf 1585320401457250336) (lf 100065222246416)) (node (lf 963870385950048390) (lf 9445602264933595545776) (lf 2023639) (lf 963870385950048390)) (node (lf 3557072901) (lf 6510223437) (lf 3482023) (lf 3557072901)) (node (lf 106114751783057) (lf 9224371956933029675162) (lf 3342667) (lf 106114751783057)))) (node (node (node (lf 13221601413) (lf 103915996995749) (lf 123709890978005) (lf 3375457)) (node (lf 46730922074117) (lf 106115557073053) (lf 196819963920422) (lf 116558702215196)) (node (lf 7969822190145161560200) (lf 5436399685) (lf 1711436586065690716) (lf 7969822190145161560200)) (node (lf 162730942447624) (lf 14430134419) (lf 3457321) (lf 162730942447624))) (node (node (lf 13355901063) (lf 7010591510958326464662) (lf 9298167940976811278492) (lf 3375473)) (node (lf 117108525703317) (lf 69823350956079) (lf 8523735087) (lf 105565330604086)) (node (lf 8117288054694580748428) (lf 6241755205) (lf 14093884496544365527102) (lf 8117288054694580748428)) (node (lf 15906250925) (lf 1540282755446259734) (lf 3424567) (lf 15906250925))) (node (node (lf 86321394720901) (lf 4228358203) (lf 140202833862871) (lf 3506557)) (node (lf 47832447000599) (lf 1441187619047702576) (lf 679987) (lf 138553498501216)) (node (lf 106113677893785) (lf 14027448519) (lf 17248821441) (lf 106113677893785)) (node (lf 8781505959783715618958) (lf 123709622493337) (lf 3178821) (lf 8781505959783715618958))) (node (node (lf 1812111379) (lf 33538661785629) (lf 141302345490593) (lf 123154966773776)) (node (lf 18143619768329) (lf 1613893) (lf 16577650871) (lf 18143619768329)) (node (lf 12148056197) (lf 6510223377) (lf 3178773) (lf 12148056197)) (node (lf 1466419) (lf 53332555816989) (lf 3424597) (lf 1466419))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xee2372c3110771 0x22373c3170892 0x139c12346e980b6 0x193c311423f847e) (w 0x82c12142478b0e 0x1bb6283853a8dd7 0xe92377c38d0775 0x6b2378c51f09ae)) (q (w 0x14ea164c2c9059e 0x181c1df46f389ae 0x86237ac5830afa 0x1be610086f78142) (w 0x1bee27d84650789 0x178c37ec6650c0d 0x127426e82348dff 0x15dc2bc86330b86))) (q (q (w 0x62c1df860d0c1e 0x19942dd45778622 0x8cc381c5830e03 0x195a382c2010206) (w 0x1c2631087078cb2 0x8c2385c4730a3e 0x694161870d830a 0x42b385690b4e)) (q (w 0x1c461f683348e1f 0x150a389c4b30a71 0x49238ac4e509d6 0x4aa042c135010a) (w 0x4d609f814304ca 0x8ca38bc6fd0b05 0x137c1dd471989b2 0x2de05b80088e37)))) (q (q (q (w 0x1c7629484eb075d 0xe9a38fc5110a51 0x13ec1e44721871a 0x2c406080088e47) (w 0x1c9e33286628e4b 0xf1e1e384e50799 0x147c1e6c7070c81 0x26410c47298996)) (q (w 0x1cb626f82750e57 0x1b3a397c54f0e3d 0x1b42398c55b0ab2 0x1b7e39886df0abe) (w 0x1cc628885530a59 0x1cce30386650bf5 0x1b4239ac6590ba5 0x1b4a39bc5570a9e))) (q (q (w 0x1cde39b86e30ab6 0x1aca39cc6530bdd 0x1444296473b82da 0x1cfe14e87308e7b) (w 0x198c3a0c6650c3d 0x16ca3a2c4770e87 0x191c30647478c9e 0x1c042d747498c66)) (q (w 0x1d3632c85fc8e97 0x1d04303474f8c42 0x189a3a0c3b90c0f 0x1d4e2ec87518c52) (w 0x193c2ff475588ee 0xee426b85368eaf 0x1d6e288852a8eb3 0x17423aec2bd0a75))))) (q (q (q (q (w 0x154439e475f8cca 0x1d8e0af86968ec3 0x1aa23b2c7010ba1 0x139c1124767817a) (w 0x1dae100821a8ed3 0x18b43b6c6650c7d 0x1dc630f84768edf 0xcb42d5861d0be9)) (q (w 0x13dc2814773834a 0x1dde27c85028eeb 0x1d623bcc20f0449 0x14b21abc35706b6) (w 0x15c42d6435b853a 0xe5c1d745ad834a 0x1dee27e82428eb3 0x14b2379c6f30771))) (q (q (w 0x14540d6477d8552 0x1e0615a82e28eff 0x6b23c1c439075d 0x19642d847858376) (w 0x1e2631485b68f0f 0x1e3610d878b8c06 0x1e46100878f8752 0x8923c9c74f08f1)) (q (w 0xb440d647958552 0x1d7e3af86628f2f 0x180a3ccc7930755 0x584359479b8c52) (w 0x1e7e332862c8f3b 0x91229dc50d0a75 0xfda3d0c4e509e6 0x13f412247a38a26)))) (q (q (q (w 0x1e9e21483348f4b 0x6923d4c4df0751 0x13d428145ab8b56 0x1db63b686628f57) (w 0x1c4a3d6c4350ef9 0x39c00447af8ebe 0x2f408f47b181d6 0x13fc12247b382be)) (q (w 0x1e5610587948f6b 0x1ede07480e50011 0x1ee60af82a305f9 0x196a3ddc76505c1) (w 0x8743a3c5230e8e 0x1efe18383348f7b 0x223e0c4110a45 0x11d23e1c0c30166))) (q (q (w 0xc241d847c5829e 0x1a3412986c08f8f 0x1f2e15e82308f93 0x195a057c0af0011) (w 0x1f3617087358e6a 0x1f3e2ce864f0ba9 0x8623e8c3990669 0x20c00447d389be)) (q (w 0x19a430786f28fab 0x16fc2e185750af2 0x1bce15e844b0462 0x19a4305c64f0c15) (w 0x137c3ae87d78772 0x1bce22586f309b2 0x188c3ecc64f0bcd 0x11dc3eec3290fb7)))))) (q (q (q (q (q (w 0x1f8628885428fbf 0x16fe334864f0b7d 0x159a3f1c0550ce1 0x42d387e58c9a) (w 0xa9e15381ac8fcf 0x190c2cec64f0b39 0xa9a3f5c19b0fd3 0x1f942f842a7852a)) (q (w 0x148a3f2c32d0002 0x148a3f6c5730cae 0x1fc623c87ef8e12 0x1fce2be85bb0469) (w 0x89a3fac64d0be1 0x112c1dc47f78416 0x17f432c85e48ff3 0x1ff610082308ff7))) (q (q (w 0x6b23ffc17d0445 0x1e9a400c2970556 0x15c42b747a78876 0x31c05a80088adf) (w 0x19b43a884708ae3 0x2016314860e9007 0x2d43bc48078b86 0x202615e87fc8ef3)) (q (w 0x202e20580a7074d 0x148a406c4a90669 0x1c2423c480f8a0e 0x1d063a084728e13) (w 0x17fc2ba865b0a3d 0x1f342914811874e 0x204e1be84788f9b 0x11ca40ac7ef08e5)))) (q (q (q (w 0x14640d648178c0e 0xb9439a85208a33 0x37c355481984ee 0x207640382349037) (w 0x168440fc6290bd5 0x208e0cf83291043 0x1632412c1f106fa 0x209e084858d8af6)) (q (w 0x1a62414c38308ed 0x1d5c32d46998136 0x148c26b83a68eaf 0x15d42bc865b0c06) (w 0x22bcc5b30b6e 0xe9a2b3c5690ace 0x196c26f85750bfe 0x15a62bc85230432))) (q (q (w 0x15d60ea81cf05ed 0x15a22d9c24d0d51 0x147a2ffc0a104ee 0x82c111465b8682) (w 0x168e2bd85a29057 0x15ec2e2482d833e 0x22417c2310b8b 0xdf41944831841e)) (q (w 0x1daa41ac0571067 0x15ec2dc476b8142 0x1f9e3f381a48b73 0x8ac112817f1061) (w 0x1fde12687f69063 0x86241bc7db08f1 0x20e626c85798af2 0x17fe2ff82770142))))) (q (q (q (q (w 0x8c22d3c5a70349 0x15c193483b89ba 0x17c62f8832c907b 0x6b241fc28d0359) (w 0x1492420c2a50526 0x135c29148438e6a 0x15cc2fe8657074a 0x191632386448bfb)) (q (w 0x11e426988458c4a 0x16c432c8584908f 0x212e0e081809093 0x176c269857b0c95) (w 0x213601082248af7 0x86a0e0c1c10449 0x55c356484f8142 0x17a632385e890a3))) (q (q (w 0x28434c48538b12 0x215642981088d33 0x1d7242bc7fb0751 0x16ec33187cb09b2) (w 0x934415457d8afa 0x15c42a88328cc7 0x42412384788ebb 0x215612686ea8f97)) (q (w 0x21660ab814b0d39 0x1c0e11b8703020d 0xe9242dc74d0b09 0x158c000485d880e) (w 0x159606d85638aca 0x16242cfc6470b3d 0x218638b83bc90bf 0x40a40ec81d0779)))) (q (q (q (w 0x1ab2431c3a710b6 0x153c35b48658ab6 0x1754327858690cf 0x112c40b87f88b0f) (w 0x205e28885448ff3 0x1aaa434c0df0d61 0x80411a486b84a2 0x2341fc83ae90db)) (q (w 0x10dc212833490df 0x21c61cd8008886f 0x1f32439c0250011 0x1ff23e6c507057a) (w 0x136429147bb8f76 0x16c432b88758432 0x9dc3dd45738ae6 0x162c3c482188b63))) (q (q (w 0xefc30384768caf 0x1eee42981068f13 0x18aa429c3090765 0x136410c4827904e) (w 0x197c2db887490ef 0x1d4e3a9847890eb 0x1d23c4c37d0f11 0x19942cc487980b6)) (q (w 0x1e4c40545bb8b76 0x15e243dc38d0816 0xf222bcc283014e 0xa04290487d872e) (w 0x181c238487f894a 0x180c31488749103 0xcb439c86188c07 0x21e222bc4570e73))))))) (q (q (q (q (q (q (w 0x56433a487580be 0x18a42ec82e490f3 0x1a72313c4790c4e 0x201c1de48838506) (w 0x96435442398472 0x221622586b6900f 0x89a41fc299107d 0x6a4159488782fe)) (q (w 0x1db426642af855e 0x12ec0f282b38a6e 0xb8c3b282369113 0x222e21786a68ecb) (w 0xec23f4c7e9033d 0x524172488d872e 0x105c2bc488f84fa 0x22463ab85228af3))) (q (q (w 0xa0c05384170e42 0x67c42f81089127 0x15c0cf489580ae 0x126426a853e912f) (w 0x226626d84988a7f 0x7dc41f489b877a 0x1c8244ec2fb05f2 0x1244111489f882e)) (q (w 0x140c27084e70a56 0x228e04180d09143 0xbe417e81f90591 0x1dd61eb8774914b) (w 0xe9a453c3810651 0x224628384171122 0xe9a454c4b30a6d 0x1db426848ab882e)))) (q (q (q (w 0x19a2457c537115b 0xf7428148b18c9e 0xb5c0d481fa9167 0x6a416b48b583a2) (w 0xb2c0d648b7834e 0xc07a48b9858e 0x6f40fe48bb800a 0x7f617d82f903a6)) (q (w 0x1dd245ec7fb0655 0xa3c0d648bf8abe 0x230617d82f9037a 0x2136105884d0cc5) (w 0x230e1ce84590789 0x18d2462c0ef0011 0xa7c0d648c78c52 0x1d241de428f851e))) (q (q (w 0x231c2f5429f893e 0xfc02082448bd7 0x23262208482918f 0x232e25e84bf0ee5) (w 0x652466c64f0c85 0x1e84467c24303aa 0x113c3b948d189e6 0xcf425282c10586)) (q (w 0x133429c853706a6 0x193c31f866909a2 0x127c31686310cca 0x18b625985070316) (w 0x472469c63f09a1 0x1ccc1de48d58066 0x235e1c683110e42 0x30408f801b044d))))) (q (q (q (q (w 0x18a431a849c91b3 0xa3a307c60f09ba 0x236e17d82fd0596 0x126246ec0d511ad) (w 0x183c11c48df89aa 0x22c43184239877a 0x22be28388ae8c1f 0x121a319c6470c65)) (q (w 0x652323c4590846 0x90412181cf01d2 0x238624983b09163 0x238e0c180d50489) (w 0x239608e80190231 0xbea2f3c8cd0bcd 0xb1c0d648cd839e 0x13f41668240858f))) (q (q (w 0x23a61e8887c91cf 0x6600c801b0455 0x1e12475c4a10929 0x3141d8478583a2) (w 0x23be25988ae91db 0x23b2478c2ff0655 0x74c2a248f3872e 0x23de1a4848c91eb)) (q (w 0x1a022b7c56f0001 0xc4411c48f983e6 0x23f6188849e91f7 0x1e5a47fc26305ad) (w 0x764120479785a6 0x144416985451203 0x754122490389fa 0xca2482c20b0dd6)))) (q (q (q (w 0xe0425984d10bce 0x1bac48288fe920f 0x7060e0822691ff 0x3da484c45f0e45) (w 0xc9a485c0050006 0xad411f490d90ae 0x12cc266490f8306 0x176e2ee85da9223)) (q (w 0x1baa2eec1cf047d 0x6ec0fd46eb8f2e 0x82c47f82248377 0x1bae27e86ea91ff) (w 0xa7a489c1f30ce1 0xa9a14fc4b30622 0x1dda48ac20b1206 0x7cc33d49178abe))) (q (q (w 0x26c1c688909233 0x247601e82409237 0x18c248fc60f0a79 0xe0433846318c9e) (w 0x248621683ae8c9f 0x6b2491c1d30a31 0x22aa492c2a10522 0x74c40b4927814e)) (q (w 0x177417d4929924a 0x15445345dd8596 0x224e2838892914f 0x14a233cc1f30cf1) (w 0x141c29c492b891e 0x1b1c13e869a925b 0xcb43fa85e0925f 0x24c627484948feb)))))) (q (q (q (q (q (w 0x13842a549338a52 0x83c07b45498a92 0x13e442a40f78416 0x21561ea88f28a97) (w 0x21323d9c2550f65 0x57443a484d849a 0x23ce12b891690eb 0xd5a468c4e511a1)) (q (w 0xbc4494435788a2 0x15b62b6800085e3 0x692000c56b0001 0x16a40d2456b8b4a) (w 0x9862e38260834b 0xcb22d2c5ef0659 0x17d419645a98be6 0xcb62fb832c8b8f))) (q (q (w 0xfaa1aec5f906b9 0x18541f545ef8c26 0xd76332835c87d7 0x17ba130c65904c1) (w 0x18a42c545ef8cb2 0x15ae328856a8b17 0x17822d2c6530b49 0x18f400045e18c9a)) (q (w 0x69631e81a48003 0x16422d4c63d0b51 0x18742c945918c3a 0x15b630e856c8b27) (w 0xbc22e3c61d0b8d 0x23ac29242e785ce 0xecc1d883f909de 0x105c301892685e3)))) (q (q (q (w 0x9dc35244ef814e 0x80c3f345f384ea 0x8640bb85f5840a 0x15cc2e945f7843a) (w 0x180e23083348bf3 0x714296461388b6 0x18763cb877a8c2b 0x1f842a381db05a9)) (q (w 0xc4c2b346298a22 0x18f61dd83bf072a 0xbea0dec1bd1245 0xb9e49282e7059e) (w 0xbe40fb81f9058d 0xb2c17d42c785fa 0x1936163892503ee 0x204a173c2e705f1))) (q (q (w 0xe3c3f2465182ae 0xdf419546538722 0x42442d83aa8cb3 0x20de41b832a8ccb) (w 0x86242dc443079d 0x1ea63c3874d0f52 0x14c429681bf0efd 0x15a641c8568837f)) (q (w 0x1dfe27b83d30a05 0x20e60c3818d0fcd 0x6b2475c5110a8d 0x159a0fcc1f903ee) (w 0x111c29d491781ae 0xdd41bd832c8a77 0x24a627583ca9247 0x24d6083822f033d))))) (q (q (q (q (w 0x24de25884430a85 0x192a49cc1f105c9 0x163449a493b8b1a 0x18e425349358b46) (w 0x1d0c23946398b8e 0x24fe1048232927b 0x25061fd844708e5 0x1ada4a1c4fb11d5)) (q (w 0x20aa4a2c6ab059a 0x118c19a49478492 0x172e0d285ca9293 0x1272000c0010b01) (w 0x32c1d745818316 0xd34296494b8872 0x6260c48234929b 0x90a4a7c55311d5))) (q (q (w 0xdec23c49518492 0x245e06d891692a7 0xa1a4aac0f10011 0x173a143c56b0b92) (w 0x69612f82c5034a 0x9c4162c50b0a45 0x173e27d854c8b93 0x892462c0f11189)) (q (w 0x12724abc20b0492 0x4056495989ba 0x2b6017849c8003 0x2b24adc29d12ad) (w 0xad411840ad805a 0x92414e882a92bb 0x24c047841c9057 0x17c42d485670c2e)))) (q (q (q (w 0x8a4276852c811f 0x257e02b8328883b 0x24a8c20b12a1 0x440ce400180fa) (w 0x24c04083a692c3 0x258e27f89508103 0x2596084885f0341 0xf1a4b3c0d5078d)) (q (w 0x25a606a830b0886 0x41a4b5c50f0a71 0x7a42d5496d848e 0x1f6c195496f83c6) (w 0xb8c3e7819e92e3 0x13a6274854c8f9f 0x4223eec7dd08f1 0x17a419545878b0e))) (q (q (w 0x32c4ab49738b12 0x62c0ce49578536 0x25de16185aa92eb 0x3544bcc30b078d) (w 0x24f649e86ec92f7 0x18da4bec5071029 0x111c2e3497f8b8a 0x111c2f84981889a)) (q (w 0x1d341d44983889a 0xe5c1e983ae930b 0x26262a7875a930f 0x67c42fc85f020d) (w 0x176c49a82e29317 0x26360f884770c56 0x424123c24708ed 0x25c64b88470931f)))))))) (q (q (q (q (q (q (q (w 0x8ca4c8c29b0455 0xb924c9c5d10e02 0x210e13d84a51086 0xec23b2c18b0ec9) (w 0x62c3e740b98172 0xf0e1e188d0932b 0x2346239874f074d 0x1f844cbc1db0989)) (q (w 0x25344c449439286 0x141c3d782e2929b 0x11cc3a185368f5f 0x266e28385369333) (w 0x1c324cec30b0789 0x5c03c470d8576 0x118c1e2401780f6 0x268613b8520933f))) (q (q (w 0x140a4d1c3670639 0x11c24d2c4f707b6 0x35411f49a786fa 0x12cc28387289353) (w 0x12cc28382b29357 0x26b62ac85028567 0x205a4d7c5550f55 0x13e44d649b189fa)) (q (w 0x10b41d949b387c6 0xb3427e82e6936b 0x26de336853c85cf 0x241a2eec5dd1181) (w 0xd418e48c18622 0x26ee1f189ae9373 0x46a3d5c5570f55 0xeea4dec2450066)))) (q (q (q (w 0xf22303c4730c0e 0x1fb433349bf81da 0xb9a4e0c6ed0a0e 0x154c40b42e78aa6) (w 0x271602d811e9387 0x156c28149c78176 0x3b43d083ca9393 0x27361b2831c9397)) (q (w 0xe7c1e589cf8792 0xc3c24c49d189ee 0x12cc29e49d3896a 0x1344422847893ab) (w 0x276616482f893af 0x276e02c80eb0239 0x277608c8031023d 0x9408f82f30455))) (q (q (w 0x1c2429249df803a 0x1dbe3b7849e8e13 0x26da4f0c4910a55 0x26de37284b3100a) (w 0x221a480c1db1201 0xe5c1e549e3819a 0x13e448e854a93cb 0xf40ca491d8416)) (q (w 0xa8c21c873093cf 0x1dfe2ad877e93d3 0x15ba4f5c4b90a6d 0x18f44f6c0d901ba) (w 0xd7231ec5f1065a 0x1bf425c830d06ae 0x1d2424c43578e4e 0x27be3a4849c86bb))))) (q (q (q (q (w 0x22a43b6c76d0995 0x13d447549f18966 0x151c480851893e7 0x1ffa4fac7970a92) (w 0x155c2a347ff8532 0x27e61e8875893ef 0x226e37e879f1135 0x14c24fdc5e30651)) (q (w 0x5bc32649fd885a 0x27fe1c6829e8c9b 0xef2500c0f113c9 0x80410c4a0381be) (w 0x281e2af8486940b 0x28261d68023075d 0x21ca505c14b08f1 0x21ce1158225041e))) (q (q (w 0xd6a506c0990205 0x1e2c10c435b8ab6 0x19603281348f17 0x49a507c0a70431) (w 0xa8c298412782be 0x284e151852c9423 0x12ac28882a10a55 0x1eb62ac87ac942b)) (q (w 0x40a50bc3850915 0xd941e54a198e2e 0x5b408c43658792 0xf2250dc25b07c6) (w 0xef250ec4f707a6 0x9641124a199432 0x288612b8224943f 0x27ca511c25b1349)))) (q (q (q (w 0xd2c1d849f38a9e 0x12c424c4a25875e 0x28a621583b2944f 0xfe1e2803f0791) (w 0xfa18dc31b078d 0x28ae27b839707a6 0x26d2516c03d0795 0x151a4dac71d091e)) (q (w 0x13d4517c543132e 0x1bce0c586f29463 0x1e0a0aac1551051 0xe5c1ea8783817e) (w 0x1384275803e9053 0x23de47b85309467 0x2c4107839f0115 0x3ac18d408b81ce))) (q (q (w 0x1e8e22c87a28637 0xfda51ac78b0751 0x14a251bc45b0a2e 0xd241d68a3989d6) (w 0xe042684349868a 0xe7401f4a3b83ea 0x28fe0f884d0947b 0x1d62520c31d0789)) (q (w 0xf223acc0c507aa 0x3a44de4a43873a 0x29162a78502937b 0xeb2523c2cd047d) (w 0x3141134a49885a 0xcc01a89ca9497 0xcc423349cb89fe 0x21f627f887c949b)))))) (q (q (q (q (q (w 0x4fa38dc71b0469 0x1dca031c43300c6 0x1c2a527c2c10586 0x89a385c4090a0e) (w 0x2946105824d0196 0x266620485071331 0x17f2529c1570d09 0xe743d145fd8812)) (q (w 0x1e5c4d847a38842 0x71413181ac9363 0x8620e2c52d0a52 0xe744cf45f58bea) (w 0xa0c3e0499f89f6 0xf641e347c18a0e 0x38c0c44a5581da 0x29662d5856d14af))) (q (q (w 0x13120dbc1b70a49 0x85a52dc1dd06da 0x1c1c3c38281036e 0x104413e8814836f) (w 0x29761be87dc902b 0x1de03d813900ed 0x4e6525849311d9 0x89a476c9cb0239)) (q (w 0x247c24d422789e6 0x297e12c89a4923f 0x298625884430a91 0x216a531c5bf0a71) (w 0x22a242dc0d50616 0xa641644a658886 0x141c225853694cf 0x29ae208847894d3)))) (q (q (q (w 0x11e2536c4090e41 0x1fcc2cc4a6f86fe 0x254e20389528fe7 0x14b24d9c2531365) (w 0xd842464a71886a 0x13f416689c286c3 0x29ce12d89c89387 0x1ee253ac45f090d)) (q (w 0x10c447b4a7783c2 0xe5c1e8892091ef 0x474175823e94f3 0x2476126891c94f7) (w 0x285250ec3971439 0x13d45224a158aa6 0xd261a38348948b 0x28024fbc4f513ed))) (q (q (w 0x5940314a0189fe 0x274600389d080c7 0x250a4a6c5111299 0x8c4ef494389f6) (w 0x19362ae864c8047 0x210a277c28309dd 0x11441ab484383da 0x277e27e89f486af)) (q (w 0x8a4a6c54f1299 0xdcc1ab402384aa 0x26360ab898c86af 0x27d61fd84070659) (w 0x232a3f1c0570fc5 0x1bb429b81b904be 0x1c1c2f7866d0a3e 0x1fc3778609100a))))) (q (q (q (q (w 0x25da03fc38d01c2 0x147c37681b904be 0x182440287070cda 0x38c2b686e50bdf) (w 0xfac097812092ef 0x14dc12f84b90b8e 0x17bc33685910dda 0x25dc37788050c16)) (q (w 0xc04181838d00fe 0x48637e86e480ff 0x17ec291807f074d 0x1fe1c681210caa) (w 0x1fc1d281210bf5 0x15443f0407f871a 0x13942738138825f 0x4e61f082590a06))) (q (q (w 0xc4408287171405 0xef21f5c0df00ae 0x1646188839501b2 0x137c29187571155) (w 0x20ec24d45ef89b2 0x1d5e18884988e2f 0x34a41dc0df0209 0x1152069c0070006)) (q (w 0xef22d2c5a50c32 0x82411a46198622 0x196c1d2420981c2 0x22ae383874d0826) (w 0x5e20d7c1af02f1 0x3044e241798b2a 0x39c058811892ef 0x29f644286b0938b)))) (q (q (q (w 0x29fe33a814f0d2d 0x1f821b0c361090d 0x6cc31c4a818a9e 0xb7a541c4cb09a2) (w 0x1041e349939326 0xd41e34a85807a 0x22b429e4a878062 0x14342278536915b)) (q (w 0x113c22887729513 0x2a3610186f69517 0x2a3e1c383850669 0x11ca548c4ab0a51) (w 0x1a3a549c4770676 0x1a3254ac3d307c2 0x127236ac6d507b6 0x2a5436a4a97862a))) (q (q (w 0x2a5627a8a808dab 0x22b254cc3d71359 0xdf426848ad86fa 0x8d426e849a9537) (w 0xb2254ec5c50f3e 0x298c3fe4a9f942a 0x63e0c784bf0586 0x21f2531c24b1209)) (q (w 0x6ac156487d81da 0x11142f84aa1834e 0x92c4434aa38892 0x1e5c2a64aa58182) (w 0x2aa613a8a0e954f 0x1fa555c3010fc9 0x67a03fc5070896 0x62c3fe4aad8b76))))))) (q (q (q (q (q (q (w 0x2ac62838712955f 0x412559c0a10209 0xe5c5204ab58b1a 0x127a55bc4f71456) (w 0x12943b9497992f2 0x2aee26e87569573 0x2af62ab84f50a89 0x279e12089e70485)) (q (w 0x47a55fc7490dc9 0xc441914ac18186 0x23c602b88f09587 0x282201ec03d11a9) (w 0xf2246ac42d072e 0x9cc2d647a18f42 0x81441c4ac584d6 0x15c3e74ac78406))) (q (q (w 0x9ec3b94ac982ae 0x25641184acb84da 0x45a4acc5c50f3e 0x26a2566c3cb1372) (w 0x10451649a9856a 0x2b3e020831c945b 0xb92568c4b70ee5 0x1bf430c4ad3842a)) (q (w 0x37c4ff4ad58ba2 0x136c3ab4ad78316 0x7cc4574ad98dca 0x2b7605f811895b7) (w 0xb9256fc89b0b05 0x1f5c45445878b0e 0x179e2f3895e8faf 0x19a426d86310ead)))) (q (q (q (w 0xc4425988a90fae 0x2b8602c811c8faf 0x204a571c2bd1329 0x1d7c16f4ae5904e) (w 0xec18e475f9562 0x2ba648b85a695cf 0x85a575c0d70205 0x81c1184aed8406)) (q (w 0x27ae22689ea95df 0x25aa578c8390939 0x60c1204af38572 0x2bde02b832a95eb) (w 0xb7a57cc25f1519 0xff44914afb83e2 0x22a2239c47308ee 0x12945274afd8a0e))) (q (q (w 0x13440d984ca95ff 0x2c0e19d84d29603 0xcee28f833b0995 0x2c1615f82b90b55) (w 0x2842455c38d1155 0x126a583c55d086a 0x12cc4548b0989aa 0x2c3607185669617)) (q (w 0xb7c3fe8199042d 0x6662ed85c50b72 0x134a587c3030755 0x57c56e4b118372) (w 0x2c4e054856695bb 0x2c5602280dd0209 0x2c5e1ac835309a1 0x106e2d486170835))))) (q (q (q (q (w 0x16a621184330669 0x185e29785050a6d 0x14e258cc1670d65 0x6bc0cf4b1b857a) (w 0xc8408241af833a 0xc861c683a9077a 0x1aa2144c5cb0511 0x116c19a45cb8142)) (q (w 0x2f41258794963b 0x1e9612587a4963f 0x1f96181830d0fc9 0x1b22523c24f148d) (w 0x90a590c6a7163e 0x2752591c24f059a 0x90a487cb0b121e 0x2c4b04b259172))) (q (q (w 0x2c00881a092c3 0x1e9610587a48023 0x1a52593c16b0ce9 0x9cc10e4b219642) (w 0x12ec29e4b2982ea 0x8040ba870e9657 0x2c8e27e8b22965b 0x2cbe34d82a30d7d)) (q (w 0x2cc60f581e50b4d 0x2cce20984010be1 0x1a5a576c26f15d9 0x147a59ac6b5086a) (w 0x9541154b3789b2 0xc0418987e49673 0xd061a084d28fcb 0xfa420d83431605)))) (q (q (q (w 0xd041964b03962e 0xb344a743419246 0x9fc10e494f89fa 0x14d424f427f82ea) (w 0x8d229ac18b155e 0xb342a34b3b8316 0x62c24f4b3d89fa 0x24fe070893e967f)) (q (w 0xcd25a0c1f109a5 0x1aa25a1c4310842 0x53c23c473f8e7e 0x2d1e39d8684968b) (w 0x2d260af816d0d45 0x16925a5c2bb0b55 0x2c6434b45a5949e 0x172e2e586849633))) (q (q (w 0x14925a6c6450999 0x136410b4b4f84ee 0x9ac13985aa96a3 0x1a4405086ba96a7) (w 0x2d465a885228d77 0x1a1a189c3130779 0x1a1e34c8683014e 0x1a5a189c0e30625)) (q (w 0x57433a479d8f3a 0x84c2e54b558d2e 0x2d660b386ac96af 0x1a725adc94f0d59) (w 0x150a5aec16d02c2 0xe0c33b4b5f86ce 0x2d8e20486b496c3 0x1a9a5b2c3870669)))))) (q (q (q (q (q (w 0x1e543534b678816 0x13425b4c08d0136 0xd441964b6b896e 0x11dc4a08a9313da) (w 0xd4622580fb013e 0x15ba549c3031555 0x1a12555c093013e 0x12ec29c4b6d81be)) (q (w 0x1d5c26a87128977 0x29c3ce811496df 0x132416f4b71811a 0x148443f8b050a72) (w 0x1a12264c50704ee 0x1d2430c4b738136 0x5841f181188e93 0x2dde42284d096eb))) (q (q (w 0x2de6351809b0d21 0x1d4437783510771 0x1a5a1a8c38d100a 0x2c9447f4b7396e6) (w 0xa1a5bdc20b0382 0xcfc20d42878372 0xc07480d096fb 0x153c39e40d18106)) (q (w 0x18cc3368b0a8e7b 0x29c25bfc60d100a 0x5645374a718ab2 0x27be4f78a0294df) (w 0x1d342c588050641 0x27ea5c0c5bd0b86 0x237a186c357061a 0x12ac0d64b838966)))) (q (q (q (w 0x2e1e0708a92970b 0x26b203fc40900fd 0x11145c349ad87c6 0x1b9437386190646) (w 0xc4e1c683130622 0x8ca5c4c5db0c95 0x2ad43084b8b8b7a 0xc640c88238956b)) (q (w 0x2ae62518ab88473 0x2e241714b8d8a12 0x2e3e1b98ab89713 0xca24b9c973020d) (w 0x19b429f4b918bd2 0xee430688050c66 0x12f618b8451097a 0x1eaa479c3e311e5))) (q (q (w 0x2e4e37086cf07ca 0x17143198abb0465 0x2aee30c86110c1a 0x1bf42c5879b0641) (w 0x1be4190c5af0b6e 0x2237cc0a101be 0x1bfc1914b95918e 0x1bf42f483128dff)) (q (w 0x27ea189c5fb0c02 0x27ee25983111136 0x2e5e20984010ee5 0x22061be88810dc9) (w 0x141c53484c71021 0x18842388409071a 0xe9c2fd874d0e4e 0xd72534c409071a))))) (q (q (q (q (w 0x1f5c18886e509aa 0x2e66259844b06bb 0x161a534c44b14d1 0x161e0a9805303ea) (w 0x1d3e1d3874f08e1 0x17a4387800d064d 0x1804139826b0b8a 0x1e441d48a350c0a)) (q (w 0x14343eb400d8402 0x3840068a93089e 0x12cc25e8abb01c6 0x3615e838d0622) (w 0x2072139c57b05bd 0x1f9a0c8c1910632 0x2d2a387c2b70576 0x20043b04791856e))) (q (q (w 0x6d414447e7886a 0x52c431428984be 0xde420d48638816 0x17ec2f18323074a) (w 0x106e1f1848a86f3 0x2e621aec4b306b9 0x5245be4a35871a 0x16343a681030752)) (q (w 0x186446b86110c12 0x29c3534abb871a 0x132c42284769697 0x2df627a86b6908b) (w 0x2cb25cdc645099d 0x38c0c84b2d82ee 0x1e7c29a83b88323 0x6fa29ac7010dfa)))) (q (q (q (w 0xbf45cec2f903a2 0xe9c13483f905fb 0x29dc0cf4b9f8432 0x2dc450d80430d46) (w 0x2e7c34280a7011a 0x14d42cc85af0bf6 0x62c40e80d5168e 0x8041c68311146a)) (q (w 0x2d1e1518a7094ef 0xe9a5b8c8050771 0x96c342478d8f1a 0xf9253bc6ad14ee) (w 0xed45cfc3a108d6 0x10d45ce88da9743 0xa8c5d086bb02ce 0x9444e482130d0e))) (q (q (w 0x243a35dc68909f2 0x1e7c39383bb01aa 0x2e7c4e443bb8dfa 0x2e761da84f904a2) (w 0xc04228844f0c71 0xea41dc84cf02ea 0x1d3437e86490342 0x17942f1881f0b46)) (q (w 0x193c25983290bda 0x193418887e31226 0x94435d8b9d0d22 0x133e28d838d0d12) (w 0x28d435589b30d65 0x1b3a267ca77099e 0x1a2c35f89b3146a 0x1cc2267ca77099e))))))))) (q (q (q (q (q (q (q (q (w 0x57c4ec464d8546 0xc045518b708c9f 0x1ff41d285670b86 0x8040c583130322) (w 0x20ca35dc311071a 0x25124ecc0550bd2 0x6fc1fc837d0d76 0x57c17c82b503a2)) (q (w 0x1a9c37082a30f72 0x26b405380970152 0xfb447546bb84b6 0x2854327843d0592) (w 0x96c4d6894d0e62 0x29de02a88328c9f 0x5a430689d90ce5 0x74c22182fb0772))) (q (q (w 0x2494164854511d6 0xa8415186738d46 0x1aec28883110c9e 0x96c1c683a1135a) (w 0x251235dcb7d014e 0x6fc1fc83a70626 0x1ee40af82f903a2 0x29f437241bf871a)) (q (w 0x1a9c40585fb0dfa 0xe341da81bf03a3 0xa8c0e841bf86fa 0xe341da86e1037e) (w 0x19ca0dfc25b135a 0xc44288825b135a 0x1b120e8c2a30542 0x1d34319880b167e)))) (q (q (q (w 0x434304860d047e 0x74c22182fb0772 0x151447584b103b2 0x14441c689250592) (w 0x29cc1c681d10542 0x193c188825b135a 0x2df435d81bf0742 0x23aa086c4cf0d0a)) (q (w 0x14442a281bf86d6 0x43608686ac83a3 0x8ac50f84ed13c1 0x1adc5cc86b28543) (w 0xe3435488a107c6 0xa74354431384b6 0x4343428313099f 0xe8427a864e8627))) (q (q (w 0x4341898685099e 0xccc1f68a30821b 0x14b415080bd087a 0xc4e2888259129a) (w 0x12c42218abf167d 0xc44288854511d6 0x219408686ac8c9f 0x19ce3228a9a821b)) (q (w 0x1aee12883e50a05 0x2cea3dccab50ddd 0x28406f82011702 0x213c1018b3090cb) (w 0x26b62d185b90342 0x20e24eccab50c31 0x5d424f853f15f2 0x26b4319866d0966))))) (q (q (q (q (w 0x184430688050b72 0x243418185670772 0x276406c80dd0622 0x14fe1c680a100ae) (w 0x14fc228844f1525 0x276406e80d9121a 0x2841c6831100ae 0x15c1c689d88a7f)) (q (w 0x15c4ec48058142 0x278656b86aa935b 0x228a50fc55b0d75 0x5f42488b25160e) (w 0x82c4ad882b109a 0x3e41d086a9053a 0x14fc4f08a1f04a2 0x43407c83b50742))) (q (q (w 0x37406c8a928a7f 0x219643286aa9147 0x1aa24adc1450915 0x27840864ab584ae) (w 0x8fa29fc53f09f2 0x5d40d249e183b2 0x8cc37c876b030a 0x8045c08321046a)) (q (w 0xc86050823381be 0x1444296894d0e21 0x2afe13f85f68df3 0x72406e86050b72) (w 0x2cbc49288631016 0x23ac0e886f904d2 0xe343648a150592 0x1aec19080a10ab6)))) (q (q (q (w 0x156c07c83b50742 0xc86086846b0a7e 0x144435e829d1441 0xa7434c46bb89da) (w 0x74419a46f98546 0x1af434c82c90852 0x95c248822a8d33 0x14ac1a684ab0d32)) (q (w 0x23435d855b0a5a 0xf94450422b8df2 0x1c421a6c55b04ae 0x285416488eb03a2) (w 0xd3435e894d0e62 0xed41d084cf0ab6 0x11ac29f810d01f2 0xc8629f8b7d0642))) (q (q (w 0x434050853f0465 0x253c23d82e68467 0x140c5c982e78d56 0xe8411986b710d6) (w 0x156c08680f9076a 0x26b2119c3210a7e 0x4341c680df0456 0x1ae2115c2330a7e)) (q (w 0x1b121a6c25704a2 0xb9c35b452b943e 0x8ac1a685030a56 0x43407c83b50742) (w 0x8cc190853f0ab6 0x1a9c04d89ac8457 0x1b843648b4701be 0x8ac27084f509f2)))))) (q (q (q (q (q (w 0xc8429f810d071a 0xdd4047410d8d5a 0x11dc4a98941008a 0x27c1c681070c0e) (w 0x1bf430f86110b1a 0x1312047c44b0dde 0xf8c45041d983b2 0x8ae14e82570ab6)) (q (w 0x2c2a119c80d0eb5 0x1c9c585429d8cde 0x212410e42e78f3e 0xd36214852c8643) (w 0x2962214c1490d45 0x2abc3868209056e 0x18140ba81770b8a 0x8041c683a70f1a))) (q (q (w 0x80c578452b8316 0x1bca29fc4dd040a 0x94c28146998622 0x131440b46b989f2) (w 0x1440a989648d77 0x1af628a8b8480a3 0x10ee254843b0a51 0x1bbe1b08b1d090d)) (q (w 0x18e2379c4b31699 0x114083433d867a 0x2c140da81a0808b 0x3f417182e50ada) (w 0x23c2ec85a101ba 0x55c1a88093013e 0x112c08681f10a36 0xe34090863e836b)))) (q (q (q (w 0x18e42dc8b288243 0x12d420383fb0c22 0xe3428d88810dca 0x48426984d1021a) (w 0x486086837d03e2 0xc4437283a30dfd 0xd461be838d1102 0x12ac4c441218242)) (q (w 0xb8c23787208df3 0x192c32085db0e9a 0x27cc25882b5147e 0x12454946ff9502) (w 0x8541d281a10e23 0x1d3417182df08de 0x192c32085db0b46 0x27cc25882b5147e))) (q (q (w 0x55c3ae42159502 0x221427a86fe8e63 0x4340f8837d0886 0x221427a82148dff) (w 0xdf40f886ff012e 0x4842218449088a 0x1232090c10d071a 0x14c210ac3e302c2)) (q (w 0x1af6400852d0d7a 0x17dc024818d033d 0x1af429681c904d2 0x1d34594872107f2) (w 0x184430485a30b72 0x12ac3cb86c48dff 0x20041fc89890a56 0x2a044f981db038a))))) (q (q (q (q (w 0xc4437f83b90886 0xe3427a8511021a 0xc4437f83b88a57 0x144408681f1071a) (w 0xd8458e86288dff 0x13d41f189b302c2 0x10ec5388297086a 0x76c3f342978a22)) (q (w 0x1bfc2218a8113e6 0x43427a81f10a56 0x2aa4181853e8a57 0x16e43d486331652) (w 0x9d430886090c1a 0xccc21e81c48a7f 0x27cc51881db065e 0x14fc1dc84431502))) (q (q (w 0xe341d086a30622 0x14fe27a8511021a 0x1c8235dc1d10d75 0xc441fc83b90e66) (w 0x14441c681c50dff 0x1d82399c4f50d76 0xe343998aa10dfe 0x1bfe29f810d05b2)) (q (w 0x9ac0bb80d91071 0x2aa410c821b0d06 0x2ca43ab849f09ba 0x18142fd85b90f3e) (w 0x1cce188872111ae 0x2a44156c2630559 0xb723aec5110ec2 0x2abc0a2869b04ea)))) (q (q (q (w 0x171439989b30836 0xfe439086050bb6 0x12c415a83630eba 0x110c54089f31462) (w 0x14ac29f81f10dfe 0x13d4288810d05b2 0xde6549837885bb 0xb64359829716ad)) (q (w 0x29c34b82dd021a 0x48609086b705ba 0x1aca14bc33d147d 0x14ae09082dd946a) (w 0x584243844306b9 0x2aec451890c8a7f 0x43428d838d00ae 0x114422786850622))) (q (q (w 0x2aa237fc38d06ba 0x3435547338402 0x14ac23586ff1366 0xde2006c121021a) (w 0x10d429f43798322 0xde229fc3e3071a 0x80429a8451089e 0x14fc34d831106ba)) (q (w 0x14ac23585cb1366 0xe3400680a7012e 0x20ca006c1210a36 0xb7443341218092) (w 0x12e446943798ab2 0x321abc37306ae 0x79c5a9400d86f2 0x3600686a886f3))))))) (q (q (q (q (q (q (w 0x2c00888210cb1 0x14ae21a86bc8973 0x2b4229ac5e7147d 0x1d54172453f896a) (w 0x85e0ba82168b97 0x2232cc3f50255 0x13dc54c46ff80b2 0x1d761ea887c8eab)) (q (w 0x23523b0c20b1549 0x13f4553478d87a2 0x1f9e1e98ab68f53 0x17ba3d0c4ff0f41) (w 0x38c11c45ef882e 0xc361b9830c8473 0xf74272848f0759 0x22cc270842d0a52))) (q (q (w 0x10ec19a44e58ab2 0x208602b883a9003 0x279c48a86f90f2d 0x13e4126854f1206) (w 0x29f444046f98416 0x3437c86b69067 0x218e1c688d09077 0xfae355838d07d5)) (q (w 0x76c3f084431101 0x102c34b4867854e 0xc4c154886710d7 0xe84235864f0d0a) (w 0xc4e2a784f5071a 0x964327c9bb0d65 0x1aac1f583130d0a 0xc4e006883b0d6e)))) (q (q (q (w 0x247c33784dd105d 0x225a1f5c4b313aa 0xc9c0c185ed0b46 0x36406e8a93048a) (w 0xd744ec844f01aa 0x82c0f8830d0622 0x15c1c6824d09f2 0xea2417c6ab021a)) (q (w 0x1bf449f8a030fca 0x160c227874d0e02 0x37c41087b90b0a 0xe3402b882f057a) (w 0x26cc34243a9821a 0xb7635582dd0752 0x1914266833d09a1 0x9e409983ab0c02))) (q (q (w 0x174a099c2df05c6 0x432099c133130a 0x2c0c1d542798d32 0x2a4c3a6863f0266) (w 0x113c070862f0f3e 0x26dc259829f093e 0x9e40c583110472 0xe3428d81f106ae)) (q (w 0xc4c08682dd057a 0x14c0844133801a 0x1d2c557405382a6 0x18144ac85fa853f) (w 0xc4e4bf849c85bb 0x1eda1d4c1490205 0x5dc10d474b8ec2 0x1f963db811c8f73))))) (q (q (q (q (w 0x23e28d808f16d1 0x1a0c225840b0c0d 0x1e541c6808f0d2a 0x55c341408f811a) (w 0x2de4047882182a2 0x6d4364408f81aa 0x27bc26e881c836b 0x23c47f482f81be)) (q (w 0x23427c824d0f2a 0x1942047c10d05b2 0x25cc2c683a30c56 0x37c02b837d020e) (w 0x6d60868157036a 0x6d434a86990d11 0x1b120dac08f021a 0x6d434886e115ae))) (q (q (w 0x23e099800d011e 0x3416c874b11fd 0x13e4099808d021a 0x1aaa047c08f04a6) (w 0x23c35986b704f2 0x3437c86aa811f 0xb8c5a685d6836b 0x27cc3f082b50962)) (q (w 0x13d40f886070886 0xe3406f81570a9e 0x14443be83f9021a 0x153c154875b0942) (w 0x4cc0da8b730d0a 0x18a20dac08f001a 0xd42126c54f09ea 0xa5448a824d0886)))) (q (q (q (w 0x2340da82590542 0x3408682d90266 0x45a047c08f0a9e 0x23c35941b580b6) (w 0x10742488530811f 0x9362ac84350552 0x2dca13cc18b11f5 0x23c099808d049a)) (q (w 0x26cc355424d801a 0x2c9c0f888c0852b 0x35408d81190086 0xaf4046838d04f2) (w 0x9641f182950d6e 0x4340478133049a 0x1eb45b9410d801a 0x9644dd424d8a22))) (q (q (w 0x4cc006810d049a 0x98c16a400d811e 0x229a047caa10d76 0x2c24389410d8bd2) (w 0x93616d88768267 0x11da13cc6f50205 0x9444e442a196ee 0xd4616681d085b7)) (q (w 0x284220ec25109c9 0xdf44c746998872 0x15c41346f580ae 0x144430a871e8df3) (w 0xb841bc82e28c2b 0x2e442c44379960a 0xb940f68b048e3f 0x68c5a9474b85c2)))))) (q (q (q (q (q (w 0x8620d1c3790e96 0xd7c19a43798406 0x1d6e0f781a08e97 0x2962022c0dd0089) (w 0x2b4c0d0477d82ea 0x162c2cf85d90f2b 0x1eb60f881070b12 0x1eb23bec2010ef9)) (q (w 0x168c3ca47ad80ae 0xedc23b47958bb6 0x1e542f6862b106a 0xdf40ab81f10f5a) (w 0x91c08347ad80ae 0x7c00e8074848f 0x158c2bf80aa803f 0x12e600984b88157))) (q (q (w 0x61616181850ff9 0xb0e1be81f10b95 0xd42035c06b00e5 0xe641d6435189fa) (w 0x7422e5c4250aff 0x21245024827953e 0x26432b81029077 0x195e10080df0296)) (q (w 0xb52424c3e114e5 0x42216ac1a70352 0xc84084471f8e3e 0x219e13a80990643) (w 0xca243bc4391425 0x136c18947bb8f76 0x137c189c81d046a 0x12c456c481d905e)))) (q (q (q (w 0xc4406f881c905f 0x164035481d8316 0x20c067406b8012 0x22161f086b890fb) (w 0x228627c82510a05 0x26d2451c4eb1491 0x172a453c3dd085a 0x228a2e5c5131256)) (q (w 0x10b44fe852d091e 0x203451c8a489147 0x228a459c42d0f7e 0x137c30c48d387ba) (w 0x23ae230848a91ab 0x11e247dc2b514c1 0xb8a481c377081e 0x1543ad41e383c6))) (q (q (w 0x78e15f81e28eb7 0xeea486c1510d2d 0xd721ddc8a909ae 0xb9a1aec7d709ae) (w 0x12c4f647d78316 0x95612a86a88097 0x177a062c0c50d51 0x52c34245638ac6)) (q (w 0x247e05f86968bbf 0x2c32495c4b31511 0x3c182493f81c2 0x1aaa4a0c3290646) (w 0x1784551494f96b6 0x110c4a749539282 0x256606f8a0c929f 0x24604e80910add))))) (q (q (q (q (w 0x20f21ddc7270775 0x8bc24f483d8622 0x2dba117c79f1136 0x2596259879f0e4e) (w 0x1cc24b9c1490d2d 0x2d5408f47ad8f5a 0xd9c262497f8086 0xe5c1e987c6898b)) (q (w 0x261612887aa8f8f 0x26ba4c7cacf047d 0x12444c449af87ae 0xf1248ac9150cc6) (w 0x29124dac39707a2 0x110c29e49b787b6 0x272611f87a1056a 0x22824eac167140d))) (q (q (w 0x1f4c1d349d98abe 0x29c3c5892693cf 0x5dc181878e8f17 0x7560ea88cc8f1f) (w 0x492466c5511285 0x249e0438265026e 0xc724a1c00d0d61 0x249c09283c7000e)) (q (w 0x14b2092c52d04ca 0x144c24387a3026e 0xccc09241378842 0x1e8c21084870a26) (w 0x49600686b1026e 0x24841fb82650109 0x1abc21085130732 0x108424385130a5a)))) (q (q (q (w 0x54c33a4085824a 0x4de20e86ae824b 0x99625482ed0a61 0x4da1fbc2510ee9) (w 0x15741fb41379286 0x15d41204137826e 0x4be27d812e883b 0x285a210c25b0ea9)) (q (w 0x1e1c502457588ba 0x2123d1c5bd014e 0x1384494492788b2 0xc07949298a52) (w 0x25b602b896c81e7 0xf1c1e583f108cd 0x195e141865687e3 0x27b613d826d1515))) (q (q (w 0xeb24c9c7911325 0x27be19a87bf0856 0x27e210bc281042d 0x13cc1e249f98196) (w 0x3436049fd89ce 0x18ec2534a038d86 0x112c1ae44a78b5a 0x28362858b8c8c77)) (q (w 0x2a6a508c27705bd 0xdac0ec476f8ede 0x157c35c4a13957a 0xc443c44a1587c6) (w 0x285e29f84ca8f13 0xefa50fc1f10ebd 0xefe37e889b126e 0x19fa07ac08301e9)))))))) (q (q (q (q (q (q (q (w 0x186249bc4d10702 0x160c3c386fd0e5a 0xea604c83a90b0a 0x114a396c4651291) (w 0x117c09744538e72 0x1d744e683ca825f 0xf541cb84ff01da 0x252604b8b128e73)) (q (w 0x29aa4e6c391074d 0x110c4ce4a3586fa 0x28e61f186b8933b 0x12cc55889a91135) (w 0x2e2454d489b8e4e 0xc0425186f09353 0x292621783b28de3 0x17da52cc45f11d1))) (q (q (w 0x16140ba81870f0e 0x7d40a982e48bef 0x27e621789f882a7 0x298627b83d70789) (w 0x1bc2535c4010a45 0x27c2b646f18826 0xf4c1d84a718126 0x1714319829c94e7)) (q (w 0x15c559429d8b82 0x2a4620484709503 0x90a530c45f14c1 0xb341288b3d09da) (w 0x6f417c4a9989ea 0x29220dec54905f6 0x117401f4a4987be 0x2a9622c803e953f)))) (q (q (q (w 0x2b0a1dec4d70779 0xe961c683a50ff6 0x98c0d382cf0561 0x149439a8938859f) (w 0x1e1c3838b508e6b 0x2ace26a8522954f 0x1b8a3c5c2830f15 0x1c72371c00d0812)) (q (w 0x68238ec3b3091e 0x103423c485f90be 0x91a1bbc377156f 0x524433424780ae) (w 0x21b60c5886c90cf 0x66a0fbc1f7051d 0x7c44d4419b83e2 0x62c1888312851f))) (q (q (w 0x28460f88a109353 0xe5c012802114e5 0x107c215874a8043 0xf1a012c4870916) (w 0x25d21b5c36706d6 0x21c09e441f80ae 0xa0c10e40838106 0xfbc09549758132)) (q (w 0x2e61cd80b894e7 0x2aee14284a50a49 0xb9219cc3390609 0x23b255ec27d029a) (w 0xd8445948ed849e 0x290e22c8a4295a3 0x2b4e0a580570fbd 0xeba56bc0bf0d4d))))) (q (q (q (q (w 0x2fc5244427884e 0x2b6627286b49493 0x47c1d7801d10e1 0x5842178a4913ba) (w 0x21c6225897c803b 0x1d7a4bec3071451 0xd7c1e34a29857a 0x11741b084830216)) (q (w 0xcc4219806495e3 0x1c60ee807080cb 0x1c6a0eec1fd0a89 0x7f60c58b7f053a) (w 0xa7615e818b07d5 0x1c5a067c003019d 0x1a621f5c5c50c62 0x268c5304699891e))) (q (q (w 0x127a38bc4eb1466 0x218a38dc8350bd6 0x1fbc23848638812 0x2a7432a4a618812) (w 0x1be44094a9d8cc2 0x19bc1f586688df3 0x7ac26943eb8a72 0x236c0fb82c695f3)) (q (w 0xb1e18181ae83ef 0x267e4cf8a3d0639 0x159a038c36d00e1 0x26fa581c04d008e) (w 0xc3c54949bf89fe 0x1c5437d4b07862a 0xf121afc36306be 0x2c2e27b83d3072e)))) (q (q (q (w 0x1f12586c5e11281 0x2b40c447c58706 0x2c4e27d88268313 0x8f41e74b1d8aa6) (w 0xc2c24c423d89e6 0xf3e1c584db078a 0x233224cc7191635 0xcbc526471988be)) (q (w 0x2176180885c919b 0x2936226837108e1 0x912034c1c300d1 0x70e27f821101de) (w 0xf2418584430fbd 0x32405b4b1b8796 0x28ac3ea8a1c816f 0x1f5621583348193))) (q (q (w 0xc9a067c007019d 0x203219cc3290672 0x145c517480d88c6 0x7140ed87e0964f) (w 0x261a0e2c5110a8e 0xe5c1e98a090192 0x29c3e9880a83b7 0x18843a6862b0b72)) (q (w 0x1405d80648fa7 0xd0c2e34b2f82c2 0x14842918451160a 0x1984544899b0a72) (w 0x141c2d785b90e4e 0xd944dc83ca8687 0x20560a888149337 0x22e441f817d128d)))))) (q (q (q (q (q (w 0x26e61348938928f 0x82c0e0861d11fd 0x1a34006868e8383 0x1a3e4a186ae8c3b) (w 0x17ba33cc1f10cf1 0x1e2a2bcc579014e 0x28435745ef871a 0x23fe0f78abc8f17)) (q (w 0x15d2143c25f050d 0x27e4354416f82de 0x296627d8a5893f3 0x141426a8a270a99) (w 0x2a2625384ca944f 0xb6a1a8c55306a1 0x156c51142db89f2 0x2cee12b88be957b))) (q (q (w 0x234a453c559114d 0x157c1fb48d38ab2 0xe761ce8aa487ef 0xd7a54cc5571531) (w 0xb2c4a3435f88ca 0x109621285ca928f 0x1922e5c54f1229 0xf645784065800a)) (q (w 0x23b607488ec87b3 0x29ea2bcc2830af1 0x7bc028424f849e 0x24561b28acc80a3) (w 0xaba3c7c0a90f1d 0x3435a408f811e 0x29ee20b8696855f 0x1ad2220c32f0881)))) (q (q (q (w 0x13be1c6800d09de 0xfa628483e90a45 0x42408380db1555 0x15bc5558aea820f) (w 0x11e083804d008e 0x41e21a82a90285 0x2ce2395c2830e55 0x117c01f4aa58182)) (q (w 0x2d942464aab89f6 0x29022bac6470aea 0x13ac270832f1466 0x72c0e6849e959b) (w 0x2bae12c85028397 0x122a578c35f0915 0x12621a3c487068e 0x18dc31985c50cd6))) (q (q (w 0x11042344499857a 0xf8c20d848d07da 0x62c25983ea8883 0x225c2dd823688d3) (w 0xe3442b883c8b77 0xce62b1833890af 0x7f22b1c93f1661 0x15ba0fec0df0896)) (q (w 0x27740044b3182ee 0x3040588b94968f 0xe445494b4d8416 0x2d461d583a7071e) (w 0x284a3dac20b0f69 0x2a645918a4709da 0x12c0844a13859a 0x248c55b404b8206))))) (q (q (q (q (w 0x11cc2248445065a 0x11ce29f87568207 0x149426a85090946 0x61c24d47578a46) (w 0xe2c1e44923896e 0x10443134a4781aa 0x160213ec15104fa 0x26a426e84df0e92)) (q (w 0x188426b87ec8c4f 0x11141c987408e93 0xdf42088a0a8fdb 0x2ee05d81b49417) (w 0x2be20dac2bb0ad5 0x13419542bb894a 0x15ae1998b26809b 0x28821b4c36915cd))) (q (q (w 0x1aa2107c20f0162 0xcfc32d483f907e 0xe7454f8334867f 0x2a662d181ae8cb7) (w 0x143c10382c104c1 0x98620586d8840f 0x14e41ac84bb0ee5 0x79c3b943598dda)) (q (w 0x12ee5c188a883cf 0x1bb6105824b1495 0xa0c40584d70fe1 0x102423c86210e9a) (w 0x2a7e231856a9497 0x218a55bc9430d69 0x21cc44648638896 0x92612486a895cf)))) (q (q (q (w 0x2be60198031047d 0x4f609e8a730285 0x2a924abc9570d51 0x104434f417b82f6) (w 0x1fec1d54a738812 0x9ae1358a8c8ff7 0x1aca546c3e10d09 0xf5c4934aa58abe)) (q (w 0xf5c3594b238ab2 0x68e4c081a2964f 0x1a2a1c3c3870919 0x27625abc25304a2) (w 0x10e44c34b5b87ba 0x91c4ce87ba96d3 0x1eee02b8b1b01aa 0x394374499d86fa))) (q (q (w 0x1ba608c811f13ba 0x29b60068a6d0d69 0x2ee08b80bb0dfd 0x264208bc4590f7d) (w 0x8c354425784ae 0xe5c1e983ac8047 0x1aa40658256875b 0x116613b8a0484af)) (q (w 0x220ccc2010331 0x116c5b246ff93b6 0x2646243848d06c2 0x1a745ae85a9090d) (w 0x2b9e57386a893b7 0xa6c4e28019168d 0x660af87b3017a 0x1ece4528a671139))))))) (q (q (q (q (q (q (w 0x9f21ccc399084d 0x1c3a213c1f106fa 0x8042e2819914ae 0x2f44bb8b468333) (w 0x2f61ed8259138a 0x1aa212cc54f0389 0x2c2a05ec15d017a 0x2384114470f8886)) (q (w 0x8a62a1871509da 0x15d21c3c165070d 0xad44f9457582ca 0x1d345a848a58886) (w 0x170c2c5810494af 0xe1e1c386ee8b87 0x1522377cb5f145d 0x155427a85470e2e))) (q (q (w 0x232238bc45f07ae 0x28bc2a1832f06c6 0x156404245438ad6 0x40641d8100810b) (w 0x6d20cdc18b0335 0x227c35a41b5856e 0x13dc461483b801a 0xa6e14d86a8913f)) (q (w 0x961eb80251615 0x116e27a845b0ad5 0x2502401c80315f9 0x4e435448c38946) (w 0x23260e980168273 0x10dc517c7bf0759 0x1bec1b387e094cf 0x223237dc4fb08ca)))) (q (q (q (w 0x5c02e43098612 0xfa422a405d80f6 0x32e06586a888ab 0xf0a446c55515d5) (w 0x26fc3d083c70082 0xff43f6404181da 0x1e8613b85688787 0x1c222a5c54b0d51)) (q (w 0x267a1bdc37b0946 0x89a231c33308c6 0x89e1d783b30926 0x1aa2249c2531379) (w 0xa9435447ed909a 0x88e11186a8854b 0x1aa2112c2250d51 0xa64354428d851a))) (q (q (w 0x31e06386a88533 0x1aa205ac0b50d51 0x30435440b18162 0x88611086a88183) (w 0x1aa2066c0cd0d51 0x82c354424b8496 0x87e10f86a88417 0x1aa2106c20d0d51)) (q (w 0x5f435442938526 0x5fe0bf86a882fb 0x60212ec21304b9 0xaa435441818426) (w 0x198e33186a88553 0x1aa2420c8410d51 0x215435447f78fee 0xa9e15386a8909b))))) (q (q (q (q (w 0x1aa2375c6eb0d51 0x23643544855920a 0x221e44386a891b3 0x1aa244ec89d0d51) (w 0x3dc35449059296 0x252e4a886a881ef 0x1aa24a8c9630d51 0x2474354482b9056)) (q (w 0x15c62b886a8923b 0x1aa24b1ca210d51 0xd6c354487390e6 0x22e04586a886b7) (w 0x1aa24cfca5f0d51 0x1d6435447258e4a 0x26f652886a88eb3 0x1aa24e2c9c50d51))) (q (q (w 0x84c069497792ee 0x288653186a881a7 0x2a823b0c7610d51 0x2c843544a518426) (w 0x298e58f86a894bf 0x1aa23d2c7a50d51 0x84c3434aa196f6 0x1da63b486a88d0f)) (q (w 0x1aa23bcc7790d51 0x84c047422b8456 0xab610982ac811f 0x21f22e5c5cb0d51) (w 0x2ce4354487d8426 0x212e109884a9637 0x1aa258fcb3b0d51 0x251c35440b98172)))) (q (q (q (w 0x7060e086a8928f 0x1aa2067c213019d 0x278c35442139062 0x23ce47986a89063) (w 0x1aa2083c1070d51 0x2d3435447b58f6a 0x1bb637686a893c7 0x1aa20bdc17b0d51)) (q (w 0x2bac354420f841e 0x6600c86a895d7 0x1aa23d9c7b30d51 0x1ffc35442298452) (w 0x223644686a88fff 0x283a113c2270d51 0x34c4ee46a98402 0x283e0ba821c81a7))) (q (q (w 0x2c8609586590ad5 0x80411a818515d1 0xe9c26d849a830b 0x2cb61608b2c95d3) (w 0x1ee22e1c5c30469 0xb040c2409d813a 0x6160bb81750ffa 0x16d4380859f083e)) (q (w 0x176c0d1441f8b5e 0x91401e81948347 0x17e62fc89388f73 0x4a23fec09b0d2d) (w 0x2ab411a412987de 0xb3c17781de87df 0x720d5c1ab0562 0x1d843db401d87be)))))) (q (q (q (q (q (w 0xb3e206837a8563 0x214a1bdc7d70c3d 0x135c40a48538186 0xfac45585a4902b) (w 0x18b40c5862f03d6 0x11442598507167e 0x117c57845a5889e 0x1ece12a87b2955b)) (q (w 0x279e3c3874d13cd 0xbc2485c90b11c9 0x18cc58442f182e6 0x12cc578c5c107d6) (w 0xfaa404c2bd1012 0x292a59cc18b057a 0x12cc51f4a4b829e 0x62c5788aae9677))) (q (q (w 0x1a6c14186c695e3 0x137449185f4968f 0x87410c817502ee 0x2d7e0f28b6a969b) (w 0x1b0a5a2c3831689 0x13a2361c81b10d2 0x21a434244e389c6 0x206e31c84d289d3)) (q (w 0x2afa434c8c512a1 0x127c2dc818d030e 0x15cc291862f0cc2 0x2afe14184b30a0e) (w 0x149429184c711bd 0x12c0228090898f 0x22641dc40458206 0x12d418b86fd0f3e)))) (q (q (q (w 0x16cc2e5404b8892 0xae015856e8123 0x21fa081c6fb14cd 0x141c2dc83430cc2) (w 0x96627a8258862f 0x7b426681b905bd 0x9a437b82a883db 0xb7e29b861709b2)) (q (w 0x14a1a1c4651019 0xafc59540538142 0x17c06381428773 0x13661be8a908287) (w 0xc722e5c3730995 0x13dc1eb889f073a 0x120c566874a873b 0xcd230bc4eb078a))) (q (q (w 0x28ea1a3c347155a 0xccc1ce46f79276 0x1bee4a48b50873b 0x12cc26b8a65079d) (w 0x1600280f2879f 0xf741b082ed11a5 0x3ce216855d09ca 0x1e7c11a897b093d)) (q (w 0x12cc0cf85990e02 0x117458989130d2a 0xf5c0b787e30316 0x3cc100861d0aba) (w 0x1086210868e8c3b 0x1a3a30ec0f30c3a 0x2cd4503480d81e6 0x7cc44a8145028e))))) (q (q (q (q (w 0x117435780a10cea 0x51e0c583d702de 0x51a0b7c1850ed5 0x1874079855d0a36) (w 0x249c4f740f3901a 0x22ca0a3c39707a2 0x3cc198855d07ba 0x110c27485768663)) (q (w 0xcc419a83dd010a 0x15740a380f30d62 0x9943aa408581e6 0xcd20a3c4310aba) (w 0x51e0798147073a 0xc002831d1251 0x12341a289331096 0xcd421888f70952))) (q (q (w 0x157411683d71646 0x1a3a002c14701e6 0xbf2002c005010a 0x2d0c0b6855d04b6) (w 0x120a3c0f3000a 0x2cc03542658842 0x1a43e881f91242 0x123442983490712)) (q (w 0xa8c492826507be 0x5b45a181470522 0x162ae80f3000a 0x234a034c0c50d5d) (w 0x1ae3578005099e 0x2c7a079c65b0011 0x250c0354005800a 0x37c13c4005800a)))) (q (q (q (w 0x1aec528852c80d7 0x1e5c0df41478a22 0x24e20dfc9b109fa 0x996345869304ee) (w 0x12cc3cf87270265 0x9e643785228267 0x2a5a17ec50914d5 0x8140bb8b4d1072)) (q (w 0x86410e84dd0406 0x8ec38a87228407 0x15541eb89af08be 0x8ec1b58996843b) (w 0x8761eb89af043a 0xe4019847d00ed 0x3c445a8245078e 0x13e446383d70eea))) (q (q (w 0xaa03bc5b30416 0x2e19583230016 0x1a92015c0d70ac9 0x1b7206bca7304c2) (w 0x19f211dc6db001a 0x1662006c67b001a 0x3fc24c42618266 0xcbc199843c81ff)) (q (w 0xa840d1864a8657 0x16220d1c1f1147e 0x225408484970ce6 0x55c0f880570e62) (w 0x2b24452898c8543 0xcc60f8837d00ae 0x152a199c76d0a71 0x22a1c4c91d01ea)))))))))) (q (q (q (q (q (q (w 0x2414d828d0252 0x954426875910e6 0x133c21f408b818a 0x2a1c4f283ed0ed2) (w 0x46c56e816d006a 0x31412a80eb13ba 0x1d64426834b07aa 0xd2e2ab899e8253)) (q (w 0xf7e060817f1635 0xfb63588b1f0d65 0x1aba210c94710d1 0x13cc11244318812) (w 0x5ee14c817a887f 0x22a23ec8b912a1 0x3b4510408b8252 0x27144bb86fe8253))) (q (q (w 0x125e1ed825502d2 0x35c53f88d10d5d 0x2a1c1c584430933 0x277408e808d1336) (w 0x644e2800901d6 0x99a274c08b04aa 0x5f40e34267841a 0x77c0338267035a)) (q (w 0x130c46683f507e6 0xf24250803b08ce 0x147c51683cb06ca 0x266a033c4d70716) (w 0x9544b1811b09e6 0x19a0e3c4f707b6 0x11d424c86210e0e 0x19e1be80d708d6)))) (q (q (q (w 0xec0ef87ff0359 0x130c09384f304ce 0xfc5428a33078e 0x19c221831b147a) (w 0x6455e86b509ee 0x514045849704aa 0x23417582f507b6 0x83c00480eb038e)) (q (w 0xf6c274899f05e6 0x6624b8abd09ee 0xcbc466831d13f9 0x13c410f8495095e) (w 0x8c1ef82f311b2 0x267c00c800302f6 0x1ac412a83db157a 0x274a001c3ed08d6))) (q (q (w 0x135430f8a0d0f3e 0x663f884790e12 0xe358834b0005 0xf2a011c16915c1) (w 0x3ac08d8035087e 0xee2768224806b 0xbda01fc2550449 0x5f416481ad11ea)) (q (w 0x1da401f820d0aae 0xee58d82550076 0x1adc359863b0005 0x3dc112403b8076) (w 0xed412a89dd0232 0xf8c01d816d0006 0x2942b3403b8076 0x97c143802f0b4e))))) (q (q (q (q (w 0x181c03e81b9039a 0x1c2c4cc88710ff2 0x10241c6893d10c6 0xdbc4fd86b6805f) (w 0x47c06a80430882 0x286c3d5855f0272 0xc1da825507c6 0x5b401d84cf0536)) (q (w 0x1acc1be8a60807f 0x7742a485050886 0x9a417781f903a6 0xb2441f84f5051a) (w 0x15452e40678532 0x1acc53983110cea 0xe8426786b50536 0xbec0b481450006))) (q (q (w 0x133c35a825500ce 0xec14c82c9007e 0x1f609c86ae80cf 0x1fbc3e2406780ce) (w 0x19ec53985070896 0xc09c869f0db6 0x133c35a829b04d2 0x22c09c86d68117)) (q (w 0x29601f86b28117 0x112c530807f16c1 0x24fc303407f8a0e 0x29b400985a70892) (w 0x17f42858a0d094a 0x18843f887090e9a 0x1a045a28383029e 0x102403f86c90d4e)))) (q (q (q (w 0xc045838d014a 0x133c35a829b04d2 0x20fc0e48067007e 0x270435b40138076) (w 0x1acc1da840914fa 0x5a444e82b500fa 0x9a400182550026 0xfc01d84cf0d6a)) (q (w 0xbc357401380ce 0xbe35b83b514fa 0x25c201fc5570025 0xfe405c82ff06fa) (w 0x242c11380090086 0x9541f089dd023e 0xed40528a7d05e6 0xec01f80130006))) (q (q (w 0x195439388a88027 0x29cc35b85070a46 0x1ad414d82690026 0xfc53e803b099e) (w 0x4e00183b5014a 0x247407287610011 0xec14c88b90a96 0x26ec36d40138026)) (q (w 0x9544dd403b818a 0x1544168604807f 0x1a9c04681f31076 0x1b24001818b0ece) (w 0x4c01d803f11e6 0x2374011406784aa 0xf8c20b80670d02 0x234004803f0d4e)))))) (q (q (q (q (q (w 0xabc05887670182 0xc12a80130076 0xec1ae80028077 0x1aac2d286ae807f) (w 0x11ac00980c5007e 0xec11586b511e6 0x4a01dc0030622 0x227433b403f80d2)) (q (w 0x24fc4a28a77123a 0x111418083030be2 0xe9446b804b0bd2 0xdf42fd86011102) (w 0xabc1c68a6d14e6 0x43433f40678622 0x1b8441d87b30c02 0x95418880670d46))) (q (q (w 0xfc0628767011a 0x2c4004803b0006 0xd62033c0130182 0x128c17c8727056a) (w 0xa1413885fb089e 0x20ec1ae881104d2 0x29a435184171122 0x23412a80670a0e)) (q (w 0xabc1c680130ece 0x19e01d8003007e 0x1e7c39381cb06b1 0x17ec22784a31516) (w 0xd74408828504e2 0x105c448883b0622 0xe342838a690d46 0x17242d64069855e)))) (q (q (q (w 0xc0419682bb16be 0x111422486450cbe 0x2204300879b074a 0x1a9c3718a6d06fa) (w 0xe342ab80690dc2 0x1a4370407d855e 0x51408987ab005e 0x95416c807d00ce)) (q (w 0x4c0628767011a 0xc01f82af0076 0x17c449f86aa8007 0x111446b80d51426) (w 0x6f44fb40138892 0x8e4549402f8aae 0x1d8c01782b5128a 0xc0c00980a7012e))) (q (q (w 0x110c22284490602 0x96c1be8881074a 0x1024299838d0006 0xee10089a88027) (w 0x4e009825b0c9d 0x1aaa01fc055120d 0x19e1f1825b0eee 0x19fc0f080551181)) (q (w 0x1a8c37081f711b6 0x96c5a480670d8a 0xed441940678026 0x1a62048013071a) (w 0x1a4552406780ce 0xc449806780ce 0x1b8450a86c880fb 0x1d5a03ec01300fa))))) (q (q (q (q (w 0x1e7c32f8abb0b92 0x1f440585fb0f36 0xc0338283082e 0x18ec35b4067871a) (w 0x1fe0c5882280fb 0x1aca009c0130d6d 0x2cb4557408b80d2 0x16643c387010436)) (q (w 0x234021819f0b36 0x3540708a1b023a 0xf8c12d818b0076 0xc100838d0322) (w 0xb745998720814b 0xbec04682b5097a 0x35449f81e11436 0x62c01d8311014a))) (q (q (w 0x1cec1c6825b0f1e 0x4c001820100d2 0x4e045855f00ce 0x2cfa01dc5570a05) (w 0x19e2598afd0c1e 0x2201dc25b0075 0x23b44e8806991ca 0x292c340408b81da)) (q (w 0x115a052c7ab0d4e 0x2d7c0d2830f07d2 0x1bc45578a7709b2 0x1c0440f87510c96) (w 0x168c3a68707036e 0x67c2cd85990b42 0x102436482010316 0x22a058c05506fa)))) (q (q (q (w 0x2c2045c3db04b6 0x22c01d868111f2 0xb641be80a502be 0x13dc1ed825b0006) (w 0x22045c0130d62 0x96c4e888e50046 0x1ec2011c16907b6 0xec3538023138e)) (q (w 0x1ac427b83db04b6 0x15e404581690026 0x155c370403b8006 0x1ac401d8a230abe) (w 0x39c4e8403b8026 0x200c01d408b87b6 0xfa052c37d0812 0xf1c185867503e6))) (q (q (w 0x1541f7403f87b6 0x19d4100818b03e6 0x10401f80d50d56 0xfe1ed825b0006) (w 0x15e43d889c70d2d 0x110c01f81690046 0xf6c12d8003014a 0x8e01d80130d62)) (w 0x13dc0118aa50a05 0x96c00986b107b6 0x27 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,25389360799404313821626372),(1,12953264180),(2,139103321989175),(5,15090913876957219430418),(6,1139528367697166352),(8,162730942308357),(9,106113140760661),(11,7674638256168252850309),(12,37782510945682611572686880),(14,8301994201055535243412),(15,7674732831760427630725),(16,118211795525765),(18,9445746397715669622944),(21,1751930493294796804),(23,9408839382824771846304),(26,4990007617581981817374267178803252),(30,7969822193993922060423),(32,8191327264456402460825),(34,871594417076403652994768568345),(35,15090697706923012390937),(37,227055661408335),(38,1477224662806241285),(40,292753768666267665),(41,10330559522983360274449),(46,62870636594534175841828998),(49,8301958157414907936913),(50,8301958159064376705157),(51,572025878461595703),(52,65288783381669163635458182),(53,28412966809694823700963348),(56,16040190086),(59,345764273690248421130868849975052811165748),(62,17046446167),(63,360326456787992584),(64,12544200348019135275027),(65,6936696433976968110220),(66,76472860084831298301386805),(69,14429659283),(71,633902378211778012667857567797),(72,140204712583220),(78,1387137825643896837),(85,25388475337673277540712452),(86,196819158228999),(87,707149264137011332),(90,86321663205428),(91,117108525670534),(93,534838459797035636284502196369),(94,968360241816281140),(98,117108257234996),(99,86321663090740),(100,999917329071644804),(101,117108525670452),(102,117107988668468),(103,702645114753835061),(104,7822243731756700311687),(105,534854176828846334940351094837),(107,1135023664799686749),(121,609134509375722247366269616260),(122,963853893275656326),(127,888879335660252262284533112841),(128,148569429399764334885707350024),(129,633902378470149538135724957906),(131,76472859846120726573711412),(139,8302039254097997709509),(144,180326417088519),(146,79169199546393),(148,9076766458802043297844),(151,1148557009174143191),(153,227057674469414),(154,66498963579883003948712076),(155,139103321989303),(158,56826376431345253139759244),(161,66497856775238581174181940),(163,5192928284428498052077739171872821),(169,1441187618913198097),(170,1585320401456799761),(183,767615916330901927814588842009),(188,1747425245675167748),(191,11074052148),(192,94569074032693),(194,93696436740855602379792409),(196,13209264926540284968967),(199,572024226576769071),(204,8782498779595267375490681006080004),(205,162732083437604),(209,314470019017554672182328991776),(210,4648867771589669011500),(213,42374254122180900571708623038769758350),(215,10921787571317099266052),(218,1751935993403334700),(219,15385147558008279416877),(221,105564995960997),(223,9445881522746383851692),(224,74356022284786945529905204),(225,968375087236694163),(226,9445881522749001416924),(232,9445881522749001294014),(234,9445602261634188107936),(236,16040706215),(237,122060556394709),(241,1441221704109383712),(243,27203708975713964821717036),(246,13578244850608490659885),(251,77378373727311666556936337),(252,106115355779217),(254,572010484828921881),(257,13209255898450175033364),(259,15385156547615750807578),(260,1396163716931960851),(261,12282388532),(265,846777894948618292),(266,9445746396615687774361),(267,1387177408264028205),(270,1148541614467571895),(272,103916265185332),(273,846777896962129972),(274,846777896961998900),(276,42540468488704677714881361521472077876),(279,15237506048676554334263),(281,9445881522747122237628),(285,1144053407936053374),(286,74357129229051205103542439),(287,855785096552431766),(291,3579091732647238639638),(292,106115288719412),(293,101717107744820),(294,93091826302137192954470420),(295,636366469308212113727013699720),(299,959372834509135924),(300,140204712902876),(302,864792845495762997),(304,163286000058406),(306,96723363592958178486386712),(309,11363577191111498047513),(313,3984857043629741932592),(316,940899719710406998948449845269),(318,4612122911576070422557),(319,1387137825308385300),(324,37479061875055253954797596),(327,495449289687285792),(329,103916399468596),(330,139103321661494),(331,911161349673222573888914333740),(333,106115556941876),(334,69825297129527),(335,169878707691573),(336,53330676228116),(338,103915459944500),(339,139100905914420),(340,139100905775156),(342,7084410015748688412725),(343,8322211925),(344,100615582834740),(345,572025879401316400),(349,202318528774189),(353,436900845264011296),(354,1711436584052031547),(355,89471283932865510274023432),(359,563003284903133216),(362,105565935550637),(365,139102718009527),(367,520002637065065695352271441937351114924057),(371,227057674731558),(376,940899719710343961198251704357),(382,1711436583985127484),(388,972895731307413637),(390,69824827482120),(393,3210048751039303434262),(395,765085332285319236583472726069),(397,8191327264457945718919),(400,18135842811238431282331656),(405,1008927826794635420),(406,224306412503116),(408,77078355489818808594776089),(409,4686022494357153251390),(412,99135016576665845588082692),(413,114861530230045052840542285),(414,4575283472122811891756),(415,1711436586065436741),(416,123324010841229073163264048),(417,1148557009107017943),(419,633902377437149885506078302368),(420,9445872495206566863053),(422,9445872513898667016349),(424,1148557007093506231),(427,69824827482160),(429,1139548159443738676),(430,8523595863),(431,9445881502405955821775),(432,9445746396616225054880),(434,9076770979996205965462),(436,1630351),(437,1076479072627450006),(443,1585335794821341216),(444,1387141674538803220),(445,194072325898295),(451,633902377437140877203553362065),(452,7896062248092404195380),(460,986407079945412756),(462,15101288663),(466,414379000178802756),(468,3210026231940245561366),(470,120960709206212),(476,1720444882952658991),(477,15237839367829363343447),(478,1540298698364862486),(479,1022615853111144956078341013526),(481,4612122917624860950560),(483,999917878962077846),(486,3121521),(487,115465624749958132241784915),(492,77379554481079565893968025),(501,4686022494354066038822),(504,628947897159993720095716720790),(507,123709488111799),(525,9445746397715199426713),(526,5192905983371837441557511305314479),(527,11400659824945305796633),(528,968380035038740532),(530,1153060607526371541),(531,68725986828317),(532,8264843959344669401113),(536,116556621946973),(539,139103053717710),(541,1153060609606656157),(553,3542202753600629358668),(554,940940215515247798287283634236),(556,11363757335096324431892),(557,140754602959067),(561,1148553159608303831),(564,69827176153143),(569,108202476822719558528221228),(574,7932969247040047595572),(585,74356907723996135383269511),(595,4575283464424686731308),(604,53329535344645),(605,1720571878760497222),(610,16040648878),(611,114861161295147084028624956),(612,1000371018179327176932072103989),(615,139101174472756),(625,1148548762098712766),(626,139103322153144),(631,47834460495901),(652,140204578291884),(661,1153060607928680605),(666,495439944174018585),(669,1720444883154198590),(671,499949041762123820),(673,42540468503563585849249021592172396700),(676,1153061708313116862),(677,104465886789684),(689,3209994707843707756548),(691,218254266122244),(692,4612100396326377136148),(693,1153061708849987803),(694,222652312633348),(695,224851335888900),(696,86321663098932),(697,15385147558008749203476),(698,77379554481080116186423441),(700,68725181423645),(701,176478864670768),(702,15237582613718174720038),(703,990912329042010308),(704,196819158614071),(707,292766962805800977),(709,3514649),(710,3547417),(712,188022327025683),(713,3318049),(718,3449129),(719,3481897),(721,3547433),(723,217707194990636),(724,123709890871453),(725,222105241501740),(726,224854020571180),(728,37781330218940160975093792),(729,12416639028),(732,3547445),(733,2287643989510319185942),(735,3137847),(737,16624574865259053319356424),(738,3547447),(739,222657145061452),(741,202317522370639),(743,9408965508355497582782),(749,3547457),(750,633883637795502617563149607062),(751,83569393541149),(752,3252549),(755,202865264607257),(756,3481929),(757,2941257),(759,4612077878327770497053),(760,217709342736460),(761,1134992872366907445),(762,762589200042650530362150666244),(763,84929252675928767879872518),(764,37782326356633688952012820),(767,4612100396326712680473),(769,1148541615004664012),(773,3449175),(777,140202833862860),(778,1153061709319733421),(779,5192918378791788830481437419045079),(780,188022327492630),(787,47833453879318),(788,633902378470275642222282490038),(790,4686035992509101301808),(792,3449191),(793,3481959),(796,4575283472122610548780),(797,8523620439),(798,846779399948766841137961050116),(802,3481969),(803,77379554476576516559077533),(806,1148557007965921437),(808,1585320401322909721),(809,3136320334185749331972),(811,37782510923150869070585881),(812,122608030015634),(817,103366375276596),(818,27808430103891370167140360),(828,12886081585),(835,702645110458195989),(839,16980295892),(844,9445872493556225548445),(852,11363577188362450542621),(860,140751985369241),(862,1153060607593136285),(865,117659958190103),(874,119302783664152),(879,141295566454848),(882,188022797295698),(883,1540284404713799759),(884,65288783485255803557019793),(885,9408668240540165390388),(886,959367336950964276),(887,9445881521099733975239),(888,1711554783766814797),(889,233654744612912),(890,436900843049132052),(891,154488766210065),(892,436899743537504276),(893,119998431797099968281878534),(894,3383639),(896,3383607),(897,18740379517029239962648584),(898,18740379584583234373206036),(899,3416445),(900,37782916796576829731733536),(902,1396151622304153647),(903,118211795796063),(904,3320796782121629925385),(905,210015244730430),(907,140202833797310),(908,1148557008301646030),(909,495449290022633497),(910,9445872497405791477908),(911,2951794321361308123144),(914,84122639843380),(915,3383679),(916,4612235518062315143248),(917,11363757328498918924313),(918,140202699579596),(919,140204713017564),(921,11363577191111229612061),(922,4612172457769041362976),(923,141295700901952),(924,968391030155190406),(925,106113677860960),(926,140204712886460),(927,1148557007965921332),(928,29319919527919614859722784),(929,3137889),(930,1724931989905735712),(931,1391681012522254396),(932,1589839394113216572),(933,119860794851527),(934,3416405),(935,29319919527918515348176916),(936,3514721),(937,1445708812874547232),(938,139103322169528),(940,990910129816936500),(941,162732083281937),(942,999917329071923353),(943,4686035980413936566320),(944,100615582687284),(946,2398355982998929932310),(947,86321931657268),(951,495449290022715430),(952,1855536379099480096),(953,3320765255823988736044),(954,140752589611192),(956,846777895552704564),(957,9408695262688423854230),(958,6287762396230307252567782931447812),(959,1139528917520490680),(960,1441256888481480736),(961,9335025395928627650713),(962,105015844151461),(963,3416373),(964,436900846740176918),(965,116551789518869),(966,1139534415213011077),(967,382851051860410373),(968,1819489987813892140),(969,1535780805421957152),(970,130868618288730361081012232),(971,140200551833772),(972,29319845709414273399390228),(973,3514709),(974,88520954478620),(975,3383655),(976,4612100396326712680468),(977,11474257652804707852317),(978,9408663727593414115380),(979,139103053660317),(980,9408965508355497320620),(981,140202229637304),(982,3579060201954503729177),(983,4686035980413936468000),(984,118207768879236),(986,7932928714642998607924),(987,100615582834820),(988,4990007608212622220910101892636822),(989,609131789255712046174341169177),(990,37783433282875301464145940),(991,119861063303365),(992,14020097521897922011165),(993,117108257235078),(995,118211795386501),(996,954864831465701400),(997,29319845686869884097691656),(998,38388006873149807557795872),(999,2398355979149968146440),(1001,13023838211936069525533),(1002,1013431426824708302),(1003,227057674731575),(1004,3449161),(1005,2892105),(1006,3579082725450534092808),(1007,3579091732649788833800),(1008,9445881522749001547998),(1009,10201726985),(1010,65288783485255803556921476),(1011,122060220833998),(1012,202863116861448),(1013,202863116861476),(1014,103366375022644),(1016,37783433305410893599178784),(1017,1337599329254555670),(1018,178676679950412),(1019,100616321007668),(1021,1481734860644581396),(1022,85767611424789),(1023,869295895099056180),(1024,9445872513898600054941),(1025,4686035998008270356560),(1026,391859900382388246),(1027,12416393268),(1028,571992890495377446),(1029,12544222866021097578525),(1031,1711437685778513980),(1033,193520556802080),(1034,4612122919273859915805),(1035,9445881522749001547966),(1036,37783433354935644281241632),(1037,911161348935222199954134401068),(1038,5838921753),(1039,3514697),(1040,702645111263600673),(1042,436887651124297736),(1043,9445881522749001294017),(1044,1139528917520195737),(1045,1139516820879081524),(1047,1612476699126775895),(1048,959367887646138420),(1050,180326417088537),(1051,3579082725450399875080),(1052,261232970260692996),(1054,180325745983513),(1056,103915527053364),(1057,563000535318634528),(1058,4058770138308480204832),(1059,3984933619668022067232),(1060,1139545959950721177),(1063,11363577184513824161817),(1064,105559626096665),(1065,990910679572750469),(1066,9076626847213594787892),(1067,391859901389021204),(1068,864776896871931929),(1069,9076766473640080891927),(1070,1531277205324841037),(1071,1771049578256566239240),(1072,1265559329550417942),(1074,819702966641926169),(1075,2398315440155648008200),(1077,85768417288277),(1078,170427993726998),(1082,7674552683927042113669),(1083,9445872513898264404125),(1084,79171347292193),(1085,29319661241973535297241117),(1086,5756068781163868618805),(1088,436900847076171858),(1089,7084252354570109820981),(1090,140751784042649),(1091,828760197904244788),(1092,572024230133874735),(1093,9371959420870940672028),(1094,9408947486809759359028),(1095,11806479192864883712025),(1098,216193674982400020),(1099,162730942447641),(1100,196819964026950),(1101,1022594089789682378351930171462),(1104,140751985451191),(1105,9445872500154570547388),(1107,139103322153108),(1108,210015244730462),(1109,15385147574503235821645),(1110,4685968444013859553328),(1111,4686036005155095838768),(1112,74355948497810652570984601),(1113,77380587521267341637361870),(1115,139650863194285),(1117,117657945956485),(1118,187472101801992),(1119,123709488111800),(1120,572004984653225992),(1121,99143871261569238558179398),(1122,118209782145156),(1123,9076694401758298259591),(1124,72240992355726661814173829),(1125,4685972943763988234284),(1127,74355727132375418911506566),(1129,139103322153148),(1130,188022327238678),(1131,414379000178327572),(1132,65288783462737805420044340),(1133,77378373727311667630702749),(1136,972894631594598548),(1137,9076626847213795205143),(1138,7969822190145161576581),(1139,9408708773487305965734),(1140,9076811516241478590614),(1141,77380661308242536427020448),(1143,572025878461677616),(1144,180333128056857),(1147,77380587521266241387331744),(1149,1153061699789250623),(1150,196819964059686),(1151,1441220604597608465),(1152,9076874545743393079471),(1153,1585320400316006429),(1154,9335025395928627650612),(1156,9408852906269715611798),(1158,85768417058849),(1159,115465624470716809040879710),(1160,202318663221296),(1161,83572547788824),(1162,609131789255712080813857357972),(1163,1787959290313760772),(1164,116557896908849),(1165,38388006850642804537008153),(1166,104465886666804),(1167,117108257234972),(1168,9335065929974743187604),(1169,24025776175),(1173,210015244476503),(1174,1720444885033402430),(1175,9297978754048064987190),(1176,138004548583588),(1178,130868544510761265497579528),(1179,13577812523738980941872),(1180,175926223011872),(1181,3023129),(1183,1787976884513071108),(1184,12102523324817591599174),(1186,106115690905654),(1187,106115691372596),(1188,1787975784867209222),(1189,9076667383459068690484),(1190,140204712763580),(1191,1148556999576256566),(1193,812117985727608348448565854278),(1194,968374535333232772),(1195,959372835784204340),(1196,84628017354219986402648089),(1197,9445746397715736690721),(1198,1396220891536703526),(1199,180325276237849),(1200,162730271219717),(1201,869298094122106932),(1202,227057674674238),(1203,999917878962077719),(1204,972895723387936791),(1205,1720444884026376251),(1206,194065949990934),(1207,222105711362097),(1209,85766269313049),(1210,11363757328497979400217),(1212,108207052182773765256364070),(1214,1013428677710028948),(1215,65288783350141209276448777),(1216,1824027674583752780),(1217,1783495277937418316),(1218,140202229637303),(1219,120960709206164),(1220,140204713017532),(1221,1771058585455820980232),(1222,29319919473864322891063304),(1223,7600954879160136163478),(1224,77380661308244735986761873),(1225,1000275199001013014158245199894),(1226,2398355982998929932296),(1229,9076770979996205498505),(1230,74356907868128911886123033),(1231,140751918014516),(1232,14020088513050138124341),(1233,16040648838),(1234,140751918268569),(1235,193520556818524),(1236,47832447205398),(1237,572025879401300048),(1238,391858249235873812),(1239,140202833797304),(1240,9445881522748464226476),(1241,139103321907353),(1242,9076811516241478590662),(1243,1148557007630303385),(1244,175934544551968),(1245,140202833543321),(1246,959367336950997044),(1247,8191327264458147291289),(1249,1148557009173881015),(1252,7748415323678461416582051009650798),(1253,65289927187904617560219783),(1254,1531274456545263635),(1255,74356907868128918732193926),(1256,118761685434515),(1257,24025776207),(1258,8302034753247350628509),(1259,4058720595962860273696),(1260,123709555220663),(1261,5192853998655858959553049280380956),(1262,7969822190145161560199),(1263,77380661294714143680905388),(1264,8818399452329718177942),(1265,74356280539203977664962612),(1266,9076770979996407218326),(1267,15384998935372755279892),(1268,1148557007496159389),(1269,1720444884831969359),(1270,314474552415622775944287592494),(1272,572024230133874768),(1273,140204712902846),(1274,1837521980522930254),(1276,1013428127953821748),(1277,572004986800750600),(1279,572004987136426006),(1280,7969961830873688367239),(1281,1139528367697477686),(1282,1387141674270367764),(1284,990910679573217413),(1285,1585335794820947993),(1286,563017580701925422),(1287,1387141674136084500),(1288,1441220604597878837),(1291,111225160306633757365321772),(1292,26297162157915840696205332),(1294,122060220833942),(1295,572025876515373116),(1296,9076622339214444511284),(1297,140751918342297),(1298,972894631594926228),(1299,108208269802994469883043910),(1300,4686035980413802307632),(1301,122060220833927),(1302,9076770979996205637767),(1303,990911779219087566),(1304,1153061709118423246),(1305,1130525566757953671),(1306,1585335794820972573),(1307,9408852908469007302810),(1308,140752589349017),(1309,202317522018321),(1311,202317522141249),(1312,74357129233564152391909510),(1313,9076811514592278274198),(1314,140204712853688),(1315,9076798002144060530711),(1316,1013427027301343385),(1318,1585336894333091919),(1319,38386715538020300621275180),(1321,83569393803297),(1322,8302034750497363517593),(1323,15384998935373962969094),(1324,1148541614467752086),(1325,1958031),(1326,436899746087698440),(1327,76776124165513492979482648),(1329,1139511321576022068),(1331,1139530566922313934),(1335,1585320401322909713),(1336,1824004580007124998),(1338,77380661308244735987212448),(1340,1139534415213011092),(1341,85770296336469),(1342,139652338819167),(1344,1261054628464893974),(1345,111225750692521606445121612),(1346,999917878961823879),(1348,911161349673091961801796861996),(1349,38386900045993434027507756),(1350,14564368408),(1351,123709689569425),(1353,3320796782121629925382),(1354,140204713033950),(1356,15976195447513516408836),(1357,202317522280496),(1358,1715931934858985494),(1359,1153061708849963223),(1360,76775866172376164510892084),(1361,1783478785128718412),(1363,15385147558008749203492),(1364,11363577191111095369757),(1365,9408852906269715611783),(1366,77380661308242536896782496),(1367,170428463505461),(1368,210015244755006),(1369,1711436584522055740),(1370,12953526324),(1371,14362312789),(1372,4612176960270029504558),(1374,139102650900633),(1375,38388006873152555866890260),(1376,65289853400915678338285701),(1377,180325746081860),(1378,1842007985816510510),(1379,238718820750254084),(1381,37782252628212986168188974),(1383,13826056359),(1384,633901772974231070992236191904),(1385,3579091732649788809241),(1386,176477455400982),(1387,9371905340287721914396),(1388,123709353820284),(1389,4686036005155095838737),(1390,65289853441461269392728214),(1391,1265571974269681686),(1393,4685765758937796444168),(1394,3579082699059235029000),(1395,534855084593248318369779728436),(1396,108211405136925975881498644),(1397,1153056759033831476),(1398,1387177408666705956),(1399,1396149973305188390),(1400,572017629976780853),(1401,1720444884026400827),(1402,9076653869361651925031),(1403,180325276221465),(1404,855785096552194183),(1405,175926223028284),(1406,210015244755038),(1407,314474552932145121907286990903),(1408,202317522141229),(1409,218254735982601),(1410,1819524072808636460),(1411,405370700472819730),(1412,196820836663334),(1413,122060220833990),(1414,14648192021388019204166),(1415,1531274456545263621),(1416,1657368647431487533),(1418,1261055726097432583),(1419,202316515500080),(1420,106113677393948),(1422,1148557007630491841),(1423,123709488111668),(1424,9445881518896683638930),(1425,139103322202327),(1426,74356059178275094828253334),(1427,14564384864),(1428,1387144422915153940),(1431,1013422626637553797),(1432,1842001387135844358),(1433,1783494178157273166),(1435,1711436585126035507),(1436,572024230267854903),(1437,202318662991937),(1438,9445881521098123124919),(1439,196819963920439),(1440,202317387923521),(1441,139103322218702),(1443,9297978754047796494389),(1445,9371648620261259255829),(1447,14020088505352482988085),(1448,12544200348022692020230),(1449,1819489987679658030),(1450,88520953921552),(1451,101717107015704),(1452,123705863938112),(1453,123709353894071),(1454,1013398437112578076),(1455,24696717359),(1457,138544975421525),(1459,9371648620262064889941),(1460,1139528917520195732),(1462,83568722632727),(1465,85772108210197),(1466,8301863581822666064020),(1475,222855504344242878904793227270),(1477,1873531533537984534),(1479,4612176960270230831150),(1482,74356280539203979342659716),(1483,37782363340203724858834988),(1485,1914090322020401200)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2614025,get4 s2614025 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2614025 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ac4011cabd0d69 0x93a009c013055e 0xe5c0768739145a 0x7e431f89368077) (w 0x2cfc0f082910f3e 0x1cec18882fb05f2 0x12cc57882b50c76 0x1ad42ad80030d62)) (q (w 0x1adc011825b15b2 0xfe35a884909ea 0xfc364863b0d89 0x96c56c80230d62) (w 0x212427a855b110a 0x8e00986af0d6a 0x1aaa009c0130d5d 0x4c359803f96b6))) (q (q (w 0x2c60468202814b 0xee076899b0075 0x2e612d88bf0d65 0x1dcc383863f0675) (w 0x18bc3cf81eb1572 0x127c3168451089e 0x12cc283831100ce 0x9e450240678316)) (q (w 0x2bf2060c7870e0e 0x199c11a8b3f076e 0x62c25985bd0c5e 0x2e403386b081cf) (w 0x2940c78af10582 0x12cc01185070006 0x2fc3e387b080cf 0x1ac434b80a595ba)))) (q (q (q (w 0x4c1f0825b0c76 0x19c01187070f82 0x13dc4f240b98006 0x2cfc35880d50616) (w 0x16f431780e7046a 0xc100818b0172 0x12cc00983e10046 0x110c02086aa8173)) (q (w 0x13dc1f0803a8083 0xee00983971446 0x1f0401d80a50d35 0x10457e86670e0e) (w 0xf84011825b0006 0xe05c80670026 0x19c001863b0d61 0x7605f801c8007))) (q (q (w 0xf843d580030d6d 0x25aa001c25b0026 0x7a42d6401384be 0x2b1417082e50572) (w 0x10344d5402383c6 0x16c039403b8946 0x3940eb800900be 0x1bac458824101d2)) (q (w 0x82c15288410f2e 0x82c112824b09fa 0x1a5c3b386750496 0x5140a8815914a6) (w 0x184041813c8083 0xf2033c1a9054a 0x28843d2819507c6 0x1acc158824b09fa))))) (q (q (q (q (w 0x1063428041028a 0xb4c2a5408392e6 0x16cc12240a5832a 0x29610584fd014a) (w 0x1e405cc7850cc5 0x10cc19a838500da 0x1b603082a50846 0x196409585550ad5)) (q (w 0xa94030806d0282 0x1c27e879705a2 0x51409280a50a96 0x55c35980830082) (w 0x1554244406d8082 0x28dc19a8461070a 0x3d4043808900c6 0x2474031c8bb0012))) (q (q (w 0x18405c807280f3 0xc43cb82d1054a 0xc60318079006e 0x277c033808d11ad) (w 0x1abc23085b30aaa 0x108c219842f066a 0xc406a820b07f2 0x1c446440318d62)) (q (w 0x145c231854d0902 0x4d442082931642 0x31c22f8143027e 0x6c24a403780be) (w 0x130400f807509c6 0x6e3cb845f00de 0x153403881fb002d 0x2a3c257801b0a32)))) (q (q (q (w 0x1e5c01b84230b52 0x17c0338065020e 0x3bc0788009018e 0x13f4092803108be) (w 0x3e40ab806d0d66 0x1a5c16c81450082 0x1a1200dc0410292 0xc634b801f8292)) (q (w 0x1a4201bca530d65 0x19d2020c8210852 0x1a5c004814d00b6 0x4644ee811f01ca) (w 0x13e4122405b828a 0x31439280d1007a 0x51410583e300b6 0x92c5ba403d8496))) (q (q (w 0x2202dc03d0ece 0x43c125820b11b2 0x51402d80e901ca 0x16c158811480b7) (w 0x92c01e8767028a 0x16e43c86b2807b 0x1aca02fc4f91541 0x1d9c486403d807a)) (q (w 0x92c158803d00be 0x18601b803d8036 0x82c112808d1359 0x3c435786b1071a) (w 0x8943bc80090196 0x18e06a820b0fda 0x6c35b82b5143d 0x15c1b789fa80cb)))))) (q (q (q (q (q (w 0x2407786b100ba 0xe74547405d81aa 0x75c02e80171176 0x19448e8241039e) (w 0x9a442082a90d6a 0x13e410586b700c6 0xf40a2801b00c2 0x1a1200bc03d0d0a)) (q (w 0x5c02ec125007a 0x12cc31f8a3e802f 0x1dc35b86b112ca 0xe40dd807b06de) (w 0x51416c80090066 0x2d406382b50036 0x91442a88410cc6 0x82c27c854b00be))) (q (q (w 0x17400b80610036 0x5e2d9803d0062 0x116a00dc5e51079 0x139c11e40338aaa) (w 0xf627d8a9e8073 0x223202ec4fb08c5 0x246c157405f87c6 0x18e45582ae80c3)) (q (w 0x278a032c16303ed 0x13e424940678496 0x1be0b2838680db 0x6aa038c15d0175) (w 0x5dc3be4073834e 0x1de0d981e680eb 0x264a03cc4e10c2d 0x251c4a540838402)))) (q (q (q (w 0x22613b87cc810f 0x29653889cd0ad9 0x2d628982a30699 0x2e633686350975) (w 0xce205dc409169d 0x225c0d0818d002a 0xc44305859d0b22 0x31e3ec883d00ae)) (q (w 0x22068c4b50b95 0x263a072c7e515f2 0x13fc1cb89e506ca 0x4644e580ae81cf) (w 0x2be47280ed023a 0x2b3c11f85410a05 0x3b44df82530796 0x652074c36509ea))) (q (q (w 0x1dec1698541150a 0x3b412986b9048a 0x7c44ca40f589ea 0xadc03a40f780ae) (w 0x1d6c17f82f080eb 0x1543ec859d064a 0x39e07680e6820f 0x13cc1cd806d0011)) (q (w 0x1c3403a819a80db 0x1c042cf82310412 0x62c10085af0b6a 0x40e1cb810280eb) (w 0x1e7c3308ab30b01 0x173a086c5af0b72 0x160425884dd12ba 0x62c380879f167e))))) (q (q (q (q (w 0x44e4e789e4821f 0x1c3a08acab50f55 0x60c4bc41198616 0x1c9c48789c90886) (w 0x1f9208ec4b30f3e 0x16640cf411f9582 0x1bb403688e0824f 0x2804004412b818a)) (q (w 0x843fb4135972a 0x7c43b24021819a 0x44e1cb81128273 0x84407788cf0385) (w 0x49e1738126827b 0x4fe0f88261033d 0x148a095c7610255 0x12cc18b4141944e))) (q (q (w 0x53613783788287 0x128c5768b310659 0x1e44577414f9572 0x24b20afc1e912de) (w 0x2c520b1c2bf097e 0x5a606e831910c2 0x1b020b6c18b1011 0x5ee3658005026e)) (q (w 0x13ec22f8aab1481 0xf444da854906ce 0x18f20bec45f072e 0x1b9426f8393013a) (w 0x6860d88b108323 0x13ac51989a30789 0x6a627d85470a92 0x6ae0ab80170d11)))) (q (q (q (w 0x23f20d8c1650ce9 0x2d0c0e241b38306 0x103428e8a168373 0x128c29241bb87fa) (w 0x6f659982fd0be2 0x506383879f0281 0x144458e803d1001 0xf411941c38aa6)) (q (w 0x133c01ec553163a 0x71e34786b4838b 0x6e622f85510371 0x69c16989e10f51) (w 0x173c2628038834f 0xe60d3823f0ef6 0x2a22090c3150241 0x70c34b41a78a7e))) (q (q (w 0xe627680388397 0xf1c275830b021d 0x43e06a84fb0792 0x7362a88aad0e31) (w 0x84a0d2c1a10349 0xe8c57b41cf8ae2 0x74e1be86510542 0x2c3a0e7c29b039d)) (q (w 0xdac0dc40118022 0xf2097c4fb025e 0x16540d741b984d2 0x3f64b0802b01fa) (w 0x11520ebc8e501c9 0x6d40bc41dd962e 0x6d6100821682f3 0x2b9a0efc26f0589))))))) (q (q (q (q (q (q (w 0x1d640628527006a 0x2d4c2fa403587aa 0x13ec01c824283c7 0x79e58183268073) (w 0x2892061c0c30611 0x7a61cb83d5018a 0xdf415d81bb0405 0x9dc44141bb829a)) (q (w 0x7de48686ac83e7 0x14f20fccb670db5 0x2cea0fdc537049a 0x8c4fa420986fa) (w 0xca2011c44d08de 0x86a106c3230e22 0x1cb2107c2190512 0x9642a785110876))) (q (q (w 0x87e07686848427 0xb7a113c4b31159 0x187c25085b90e4e 0xdd423b88450c56) (w 0x14ba115c4b3089a 0x1284422423189da 0x1cbc1a182588467 0x8f639686b68473)) (q (w 0x1cb40a384ad0559 0x1cbc12c873d0a9e 0x33c089414789ee 0x23437a40cf90fa) (w 0x55c0ed89870886 0x44e1fc84090d5e 0x1a520a7c18d029d 0x247c342424d95ae)))) (q (q (q (w 0x104408986af130e 0x18aa089c3f90812 0x12d431c424f8f2a 0x191413f84d3147e) (w 0x24e42e985d70f0e 0x54413a81f106fa 0x1914594881a84ab 0x7c42e985d70f0e)) (q (w 0x606155818084b7 0x96c32284b5147d 0x94c057425b8bae 0x261c35740af87b6) (w 0x1a4a12fc3f9011a 0x1b644c380bf0542 0x20a4150868484c3 0x98635783f904c2))) (q (q (w 0x99e20783ff04a9 0x1a9a138c2610d4a 0x103c12a426784ce 0xeb43df869707ce) (w 0x2427b80eb06ca 0xe5c50489870166 0x282406783d307f2 0x13dc1cb83d3130e)) (q (w 0x9fc3b940b387f2 0xdd423683b915e6 0x174c12d87270f0e 0x9d40a882e50ba2) (w 0x1a7c0f8840f07fe 0x51c13380b30966 0xfe412f826104e2 0x2ba059c11305b2))))) (q (q (q (q (w 0x84c35b425581da 0x27d212fc6b507f2 0x1f6425d800b061e 0x190c237879f0e4e) (w 0xdf410481a30c7e 0x12cc1d18097080e 0x2d2a130c25f0017 0x98406b81470016)) (q (w 0x2e1d082d907f2 0x3b407a84f301d1 0x1a52074c3db09ee 0x1c9c0fd40f58426) (w 0x18fc0d180230b72 0xdf4104825b0c96 0x8e1fd84070966 0x1a9a0d1c25f0016))) (q (q (w 0x68c06b81470046 0x2cc1d0840b0016 0x2e08982d907f2 0xf4c4c38a09019d) (w 0x45a011c4f7072e 0x76c35980b388ba 0x1e451840cf875a 0xcc22f848306be)) (q (w 0x33c35741138aaa 0x45e2aa8a74819f 0x33e00583f9019d 0x9520d1c6f700a5) (w 0x4b40b686c50f3a 0x84e00586b283f7 0x1a140d1c1a30ce9 0x176c4dc425b8966)))) (q (q (q (w 0x28fc03c864b0a5a 0x121c241814506de 0xf5c2ba825a84bf 0x1e1c2fa425b8ab2) (w 0x9a40ba8177031a 0x72402888950b0a 0x12a429580530a62 0x117422f83350d02)) (q (w 0x156409280a11646 0x1e7c1348202824b 0x160c29681750f0e 0x14c03c80510b0a) (w 0x28409282590d02 0x15d40f88b2301ea 0x96c028c55907ae 0x23dc0c0893080a7))) (q (q (w 0x2cbc254843b068a 0x58410a83d9066a 0x1564591875500a6 0x33c1fc821307ae) (w 0x13dc003813c80a7 0xacc5c788ae800f 0x179c58b40798966 0x1e4229837306aa)) (q (w 0x7c450f82b9057e 0x3d61da868504ee 0x1adc089c3d70225 0x104c20083f901ea) (w 0x33c00580530d6a 0x28a435540cf8426 0x95413b80f583e2 0xf5c08b412582c2)))))) (q (q (q (q (q (w 0x33c0b081250d6e 0x84c02986b507f2 0x33e01186ae80a7 0x137456388cb0935) (w 0x1e1c3cf8aa904d6 0x5d40bb85850b06 0x100c02b88670212 0x117419a83370d2e)) (q (w 0x15641fc84b304be 0x1a1c34283d71646 0x6342fb41178062 0x15c44a88670212) (w 0x1a54092c1f104ea 0x51c01881170d4e 0x1a1c16c83f90d6a 0xfe40678a7b0d66))) (q (q (w 0x1a6a067c0530016 0x2c8c517411782da 0x4f63aa855907b2 0x1d5409e816d0f91) (w 0x2cc1d6418181f2 0x3920c6c1db0167 0x76c504847f13a2 0x22140768253072e)) (q (w 0xad435583db0d5e 0x1ad42f9816d143e 0x1b6a072c6b30302 0x1acc08980e5031a) (w 0xae415f84a681cb 0x18fc57d827f1222 0x94c08e85d10b5e 0x7c40b686c501da)))) (q (q (q (w 0x1b8413a80a707b6 0x105420b86b5028e 0x51e16c83f90d46 0x1aac39982bd053d) (w 0x75a0c0c9b3022e 0x94c15a80070f3a 0x105c08b8a1f01da 0xf6c0c086b50be6)) (q (w 0x51c08986b7028e 0x14c06780e507f2 0xab2005c00b07f2 0xf4c3574053916e) (w 0x3960c5841e819f 0x1dcc0c285bf13d5 0x62c100814d0436 0x45e0da8507031e))) (q (q (w 0x51e3578b630d65 0x8c356855b0d31 0x60600583f9075a 0x2e605c881f1069) (w 0x27d4541893b008d 0xfec28d83f90456 0x11e1be84b3080e 0x61612882cb0839)) (q (w 0x1aac4f8846f008d 0x1414250818506fa 0x1af4296853109da 0x1a5c2ad83f90546) (w 0x1ab427b86af0816 0xcca023c00b0302 0x1fac488418d8966 0x2bc452781eb02ea))))) (q (q (q (q (w 0x1a241a784b30316 0x1af42548185066a 0x128429684ed016a 0x1a0c2ad82a30a62) (w 0x1a341fd84070816 0x1ab427b83f9008e 0x6b2023c00b0302 0x13b428a84ab030a)) (q (w 0x2d62ad852d0a62 0x160c3c3879f0405 0xc8408481750b0a 0x11e02386b28303) (w 0x16e431886450375 0x61633786690cd6 0x10341fe80e5022d 0x2e2072c6b50d56))) (q (q (w 0x76c2218a010616 0xf4c1fc8987016e 0x8c4c3808d01ca 0x61457e40b787f2) (w 0x110c02380b70d26 0xfe44c3808d03b6 0x10c435a40b78d66 0x45e1408a0e81cb)) (q (w 0x11e02380b7028d 0x2de1fc82390d6d 0x51e364864d0d35 0xeb40ed83070479) (w 0x654473418587f2 0x152407884ed1202 0x155c27b8039167a 0x151201cc2cd04a2)))) (q (q (q (w 0x1dec11f84ed03b2 0x3c41e0850281e3 0x944166803908ca 0x39201cc55709ee) (w 0x1acc02380b7030a 0x2de00a8304808f 0x3961b8874513d5 0x2e5a026c3030099)) (q (w 0x80c28e80d11112 0x18c43228117029a 0x19bc334866b0b72 0x1aba068c5071152) (w 0x1aaa078c697082e 0x3c209bc137000a 0xfe409b86b50046 0x24644574023808e))) (q (q (w 0x1ada0c2c6db0966 0x23ba068c0a101a2 0x61406886951226 0xcd41b78345075a) (w 0xd8424686470886 0x8c0b389d50aea 0xf5c2af81370d6a 0x1ab402383f90226)) (q (w 0xc35640238016 0x2e011800b008f 0x8e1c8838f160d 0x169a068c7471409) (w 0x11c20c2c26f0502 0x1884540883512d2 0x63e1be85850bca 0x40614180990201)))))))) (q (q (q (q (q (q (q (w 0x13618187fb0099 0x12cc0c587e91535 0x6ee1bd8470835b 0x194a0ecc7d308f1) (w 0x136c0c4849d061e 0xeac40583030602 0x16f431785b70f36 0x29c10089e70d52)) (q (w 0x27ac3a18a4c814f 0x24541cf80708313 0xc3c3ca8a5680e3 0x1f743158621062a) (w 0xdfc0f7815914de 0x1bc43b9415980aa 0x84e3a6870703be 0x2a0a10ac26f1571))) (q (q (w 0x136c1c784b313a6 0x1d343cf8645074e 0xc04310861f0c4a 0x55c1be879908f2) (w 0x1fa2115c5ff0142 0x7965af81e5030e 0x132c18084470c71 0x2bdc52684711602)) (q (w 0xdf42f286210c82 0x18e4107818c847b 0xe3c427818902ea 0xe9c18084df09ae) (w 0x8f43c3874d0756 0xdf428d84b303ca 0x15c572814b0456 0x6361e986af0142)))) (q (q (q (w 0x15a40c484470429 0x1ad428388031356 0x28402b818d03ca 0x1a141be83d30d5e) (w 0x6841c781a6831b 0x1c9c32283a70026 0x160c2c4874d13ce 0x199408483010b0a)) (q (w 0xeaa009c4b30142 0x22641d341a1917a 0x16142c1874d0f3e 0x69e3328109063e) (w 0x257a0c6c18d164d 0x1d342f483a70046 0x15c0d085850b12 0x2b42f5820c8047))) (q (q (w 0x2d4426d838f062a 0x5ba040c3a70102 0x2b62dc85c50316 0x5be005818d0d6d) (w 0x6362c281b913cd 0x634084814b0395 0x63602b86af0142 0x70c13480a70d05)) (q (w 0x1b54344818b007a 0xf4c1da8039031a 0xa840f8824e807b 0x12c40d38022814f) (w 0x9a44a6872d0fc2 0x13dc084858513ce 0x214405080570a9e 0x1e0440b41b98d5e))))) (q (q (q (q (w 0x275c31584b10bb6 0x7c452981c388f2 0xf40dc868b06fa 0xf61e984f70a9e) (w 0x79435a81850ad1 0x8040c585c3122e 0xdf402686ab0142 0xe406780a100ae)) (q (w 0x29a01cc03d0d0a 0x15c365865102ae 0x28415086ac814f 0x1d4c13240a7814e) (w 0x252438381bc819f 0x67c18a830f0b36 0x6160f88277104a 0x33a0cfc1b70b79))) (q (q (w 0xdf4053868b14a6 0x1acc1e9803d0072 0xe600583d702de 0x18ac41a811908e1) (w 0xdf42c4858d0bd2 0x110c05c86b6807b 0x13dc4f28a1d0616 0x2345b48696814f)) (q (w 0xf405380d5020a 0x15c27b87bb0296 0x1b6a053c39706fa 0x12cc25a874d16a2) (w 0xc2c41a871b0bca 0x170c06a80db078e 0x2e602b82010316 0x1d345408a47074d)))) (q (q (q (w 0x2e4360818f0046 0x83c55740b986fa 0x1d3c36041198402 0xc2c1e5838b0232) (w 0x1f64082883501aa 0x188c2e2858d0b72 0x2e422184710c56 0x1f2c0ab814b03ca)) (q (w 0x62205cc37d00ae 0x4141d3808109ae 0x1b2c0c780230e9a 0x55c05c82db0da6) (w 0x146c02b84f70f96 0x29c35780a106fa 0x2e62a78102814f 0x17405c818d0371))) (q (q (w 0x17405c40a7814e 0x20d43ed84708207 0x279450e830b0886 0x1aaa08cc37d09ee) (w 0x2bdc2f685c510da 0xc241d888c505fe 0x46406a8105011a 0xe5c1be8057007a)) (q (w 0x14fc187871a807b 0xe3c0a682131072 0x137c10d81750722 0x2843c3874d074e) (w 0x68418081e50d6a 0x1abc0c780a1009a 0xf41be80a700ae 0x67c041403d8d0a)))))) (q (q (q (q (q (w 0xe4005803c8107 0x29e547848a807b 0x34406080fb1715 0x8042838089057a) (w 0x28345a7408984ee 0x18bc330870d13a6 0x15cc2dc84d50b7a 0x9dc100845901a2)) (q (w 0x26444589868183 0x1ab404480c1011a 0x2cc0644089872e 0x2484060c78d085a) (w 0x2c62068c3970d66 0x9406a81450202 0x2ca080c55f143a 0x404059c45d0faa))) (q (q (w 0x22602b800b0112 0x1b2434d8099157d 0x5d42dc82028203 0x148c3de862f0cc2) (w 0x17e208cc5070ae6 0x46435386d30292 0x2314184808d03e6 0xc2c044810107ee)) (q (w 0x76c50e89b5085e 0x1ad4359839d0166 0xe427b800b01a2 0x21b43444089807a) (w 0xc2433088c50b8a 0x2afc283808d0a46 0xc2c34186b50506 0x26d4217842d01aa)))) (q (q (q (w 0x13dc05981db143a 0x1a4434a839d0d22 0xf401c800b0112 0x181431b8ae88113) (w 0x69a056c0ad0316 0x202068c36f12b6 0x1904540834f0e9a 0x97c51f80231686)) (q (w 0x4a080c05701a2 0x61c2ba8031034e 0x11740d181271686 0x15c35781010886) (w 0x7c425985590a36 0x2c09b86ad0f16 0x4060a481248027 0x404353843500a1))) (q (q (w 0x1b6c09b80a10da6 0x224359839d0026 0x2b2009c039007a 0x14625986af0142) (w 0x110c33b836f15b5 0x2b62438575091a 0x8c3a589671501 0x10cc22e80d10916)) (q (w 0x1a6c0b380ad0b52 0x14436080a10af2 0x228435b80570966 0x1ab2028c39d0abe) (w 0x1ad402886af0bfe 0xe400586b30026 0x4e3428089007a 0xd1a01ec03d0d65))))) (q (q (q (q (w 0x1dd410e825d05d2 0x17422f85550352 0x4e01c8013007a 0x1ada01cc10d1409) (w 0x123c297403d82da 0x10dc27680530afe 0x1584463878314ce 0x221407389e506ca)) (q (w 0x1aac07682530e72 0xf6c27b8397007a 0x762028c0470006 0x11a029c15104ea) (w 0x1bec4c1403d807a 0x4842388a4d10ba 0x1c9c3ec8751079e 0x190c324874d0f3e))) (q (q (w 0xdf410486410c7e 0x1a040ae82548113 0x56404486c90d4e 0x14401e86af00a6) (w 0xf6c27b837d008e 0x51415a81d680a3 0x4742e8893915f6 0x1b1413a80ed04a6)) (q (w 0x1b840fd816d0d46 0xc1ed80510d9e 0x10b409e40518116 0xf601e80128113) (w 0x1aac15a825301cd 0x22435a82770ebe 0x2c12044c1f107b6 0x28ec252815b0b26)))) (q (q (q (w 0x176c32289391222 0x15e440786610cba 0xa5435a82770ebe 0x3e425980890d5e) (w 0x1d72044c1f108d6 0x2d2c2fc40ad8166 0x34613b814502c2 0x34405780d300d1)) (q (w 0x26cc35a80ad0d5e 0x22436480ed04a6 0xe7404583db007a 0x2c0098051008e) (w 0x10f4047894c807b 0x7cc01c40518a9e 0x2894185808d017e 0x28ac075872d13ca))) (q (q (w 0x13dc1cb80c30012 0x170201cc00307b6 0x19fc55783811736 0x262402d84a1051e) (w 0x12c452d826310ea 0x2a5431482b50012 0x1cb40e8835f0636 0x2e4028843b0f4e)) (q (w 0x13dc288854f0472 0xf6c02e808b0006 0x1ad2028c22d03e2 0x20c11a40398072) (w 0x1c402480d50ada 0x23404b80a9030a 0x1e8433a8b550d2e 0x1ad40ac805304ee))))))) (q (q (q (q (q (q (w 0x8040f8837d0d5e 0x14401c86b30316 0x11c04583db09ee 0xe407486aa8073) (w 0x734085812e8073 0x2d7455689da80a3 0x42c012405388be 0x1762aa845f14b2)) (q (w 0x1b2c55782830f45 0x2ab2029c6bf00a6 0x14142a18a3102c2 0x28442e987070a46) (w 0x1ad402e805304ee 0x269451c82b500a2 0xe422f85550352 0xf400183db09ee))) (q (q (w 0x292005c0130016 0x6cc44d40138e9a 0xe618884b30f3e 0x25d410280b703cd) (w 0x10642f885e10e56 0x28fc0638642807b 0xf744be405183e2 0x17618887ac80a7)) (q (w 0x1a602583750ee1 0x217a038c57b05c9 0x235410c408381aa 0x16142c187870dfa) (w 0x62c1894089820a 0x12d43fa408f8402 0x29626984d11186 0x2202054ca930749)))) (q (q (q (w 0x2b61be84710e92 0x25040bb8aa70bc9 0xedc55185e1127e 0x18e40ba819a815f) (w 0x1c42ce87511206 0x7c42ea85d904fa 0x9d40a8837d1272 0x104440a874080e3)) (q (w 0xc4403f40b782a2 0x1bc417e85c680ff 0x1974300866b0992 0x1fc205cc2770bae) (w 0x1aca061c2830822 0x1f600586b100fa 0x3464ac80df15bd 0x1b4a069c05714b9))) (q (q (w 0x34434240e78c76 0x3ae2218a950962 0xc440758b6d0f11 0x3ae00586b10d56) (w 0x10dc25882330e5d 0xd444e183e50886 0x14442a78985167a 0x2b4c116894e81db)) (q (w 0x19d2085c3110d16 0x7840fa804300f6 0x5c41b189d714ba 0x28c4258836d07f2) (w 0x153c2218a9504b2 0xd0203dc37d0a22 0xe54007856f03e2 0x19143728ac30726))))) (q (q (q (q (w 0x189401486fd0fb2 0x1a43ef861f0c46 0x42c03d84770f12 0x1ac41be80ed0622) (w 0x177c03e80eb0016 0x12c4147400f8d2e 0x1a64f98a95056a 0x9d403484430585)) (q (w 0x7dc007807d008e 0x1acc34b800f0006 0x1a600586b0801f 0x34403588fb0e09) (w 0x2ba035c09901be 0x17bc38480ad0946 0x1a4c14184111352 0xdf4100855700d6))) (q (q (w 0xea4368406b8622 0x33a03dc65701be 0x1ac03d86930822 0x1e7c491406b86fa) (w 0x142c224861f1572 0xf0c056847909aa 0xa0c20880c30e12 0xdf400186d100f7)) (q (w 0x112403840af8622 0x2bc13a82c3088a 0xc0fb406b80d6 0x1f4035814b0d0a) (w 0x34a035c00f00d2 0x1c620883110296 0x1dc322853f09a1 0x189428584a50946)))) (q (q (q (w 0x54423c80c30e12 0x1c434480030d7e 0x104405684450892 0x1ac3638b4706fa) (w 0x1c7a035c00f00d2 0xdf4188809900ae 0x1c403d869280e3 0xba038c37d0622)) (q (w 0x104416680ad0886 0x1a4c3458b570506 0x1c40a2814b02a2 0x3c034806b00fa) (w 0x1ae00786b4805f 0x1dc3ec86450149 0x112431186250946 0x2dc23c87090a16))) (q (q (w 0x1ac20880c30786 0xdf4057887b04ea 0x3c034802f0622 0x1a5c017800303ee) (w 0xc34a400f8d66 0xc368402f8da6 0xc365406b8d26 0xc34240718d1a)) (q (w 0xd7401986c880ef 0x121c1b084431166 0x97404288d305da 0x139421686df01f2) (w 0x1a4157817b07ba 0x1ee007846b0d6a 0x2c02b86c30111 0x1ec14180690132)))))) (q (q (q (q (q (w 0xd840a2818080f7 0x15c21282691166 0x5ec21683dd1146 0x11ac15786b50dbe) (w 0x178c01e811880fb 0xe4186844f0b5e 0xa0c04c806106ba 0x1aba01cc31100ae)) (q (w 0x251412181ff0bde 0x15c04480d50072 0xa0c27c822d0132 0x26403e825116b6) (w 0x3c03d80690d5a 0x8bc558403980ee 0x2ae201ec4b30e4e 0xe4356406188a2))) (q (q (w 0x1de03b86ac8073 0x12cc49582971221 0x18540df407b83e2 0xe404c810080fb) (w 0x1aac3eb86b6810b 0x14a42508b410c7e 0x110c309833507e6 0x121c1b0836f0692)) (q (w 0x229c12e8111091a 0xb641ee842d09ca 0x1ad415786af0ab2 0x1ada044c00b0d62) (w 0x13bc35740999376 0x1c9c54584ba814b 0x174425284a30f3e 0x141c0f889391032)))) (q (q (q (w 0x2be50f82bf0572 0x16c205bc27501e9 0x10140988ab9056e 0x12d425b85231342) (w 0x19842c08b3f09aa 0x25405181990c6e 0x62c03a82170432 0x2c2051c2750402)) (q (w 0x17541c081070576 0x1c1c3c385d10f3e 0x2c62eb86450ba6 0x2a3c21586030835) (w 0x15541ee816b1322 0x2c605888fe8187 0x1b2401980c30cee 0xc4405b80a30d12))) (q (q (w 0x224052827507ba 0x2143588039001e 0x1f434a40898016 0x1e1c3228b2900f6) (w 0x17442e985d70e4e 0xd3c1b081451272 0x229c04684251166 0x26cc35783dd085a)) (q (w 0x9d435a82af0ab2 0x1e203dc00b0d62 0x45c20284191516 0xd4c0a740798232) (w 0x23f44958911147e 0x1e7c39386450976 0x4c440786550cba 0xae415f8079012a))))) (q (q (q (q (w 0x12cc50f8143015e 0x1e618881f104ea 0x80a03ec2750161 0x1e1c2e8879f022e) (w 0x2d7c50640958ba6 0xfe42918735098e 0xcd41a784610906 0x191404a808d00a6)) (q (w 0x174c2eb879f0e0e 0x2a3c00f89390ba2 0x1554019807d0ce2 0xc441ee82750d2a) (w 0x14e00586b100f2 0x47c37480590f85 0x26ec03e868102d6 0xc4403c805304a6))) (q (q (w 0x1ac427786af07ba 0x3c044807b0016 0x3e34b80850072 0x113c55c86f30171) (w 0x287c15f82b906ae 0xe60f8827706ba 0x2074362863b028d 0x156c43b84e1016a)) (q (w 0x1ad409682a30872 0x14e00586b1001e 0x1ac31d89e9005d 0x1ac400780530d66) (w 0x1e7c417402f8016 0x1afc2f189b10dfa 0x14e188881d12be 0x1a2c05f83e10e39)))) (q (q (q (w 0x96430a844300a6 0x39c1be87370872 0xbc367863b0da2 0xbe00586b1001e) (w 0x19430f81550019 0x112c50182510776 0x1e9a006c55b03fa 0x8ec27a864d104e)) (q (w 0x1b2c038855b001a 0x3c01786d90dae 0x3600586b1055e 0x34005805d0d61) (w 0x214c036402f8d66 0x1b241f0878300a7 0x10e40968695049a 0x128431f84d280b3))) (q (q (w 0x14442a7872f077e 0xdf4047805909ea 0x10e40f883110c76 0x15b459481e280bb) (w 0x1dbc02784b70156 0x38c03f80e100ea 0xdf418881f10316 0x1e7c417881680d7)) (q (w 0x9cc31f82b50dfa 0x9a422184a109a6 0x153c39e82590e5e 0x174035805909ea) (w 0x4b421c863b06fa 0x7c435882af001e 0x34005802f0d66 0x2c0e3400d8d6a))))))))) (q (q (q (q (q (q (q (w 0x2fc029400d801a 0x109409d8ad0805f 0xf742ac843511a6 0x3c00686b5114e) (w 0x2c35882af0d5e 0x27406e8566801b 0x2ae428f8b37077a 0x11423781df0b4e)) (q (w 0x10340c84045888a 0x164415d8045134e 0x1bf402586490c4a 0x17a42c685b90e0e) (w 0x17b42f285e3103e 0xdf402b883503ca 0x1acc034800d0622 0x26a2025ca8d008b))) (q (q (w 0x2c32029c20100d6 0x175402ccaa30fb2 0x1761be8939059e 0x1ae2f281410bc5) (w 0x128c5a083cd169d 0x174237806b12a6 0x9dc188837d0886 0x11c022868480bb)) (q (w 0x1754251805880d7 0x7c413b8a1104e6 0x13d402e405986fa 0x1adc1888059056a) (w 0xbc35540598c76 0x16405683f9075e 0x2fc13b812d00a6 0x34358804b0d0a)))) (q (q (q (w 0x11400586b300d6 0x1a2017c00f0742 0xfc3564045903a 0xeca01fc045005e) (w 0x175404687d911e2 0x1161c081530b0e 0x110c242836f00a1 0x6c435b84b306ba)) (q (w 0xe842178277008a 0x155403786748097 0xf7421780450096 0x3401f806904ee) (w 0xd8201fc02f001e 0x10bc1cc87bf0a02 0x584524801d07ba 0xbc01f8685017e))) (q (q (w 0x1354239401d801e 0x2ec29181df094a 0x182430687070c66 0xdf41d2830104ee) (w 0x10241c68881088a 0xfe00e86ae805f 0x2a4014802d0309 0x1b9c30c8097088a)) (q (w 0x102401787a11102 0x1ac41be803f071a 0x1ac359800d0016 0xb62ab86b68053) (w 0xbe0348865007d 0x7844a288c10ce9 0x94446d80650bba 0x2d64356822d0abe))))) (q (q (q (q (w 0xbc02b880501aa 0xfc014800f00d2 0x12d429a400f80ee 0x215c06c8a9306e6) (w 0x5a40508311100a 0x17fc1c680a10802 0x3400e80690d5e 0xe4357402f801e)) (q (w 0x1ac4007800d003a 0x77437240398016 0x186c308864b0cc2 0x38449f81b50332) (w 0xc44047878f00ea 0x9dc100838d03e2 0x1ac401c86af08d6 0x74014800f0016))) (q (q (w 0x28e4355400b801a 0x3635b85550d0a 0x1bc54788eb0b51 0x2c006400f82ca) (w 0x2e014802f0072 0x2bf449580611221 0x195432e87270c8a 0x7622680e4801b)) (q (w 0x2c92014c17b0db1 0xbe27f80ef0422 0x90c28a819305ad 0xe6118852f048a) (w 0xd201fca430165 0x2c4cf880709ee 0xf8409540358d6a 0x291435b40458016)))) (q (q (q (w 0x1ac431d83e1100e 0x229c359404b8016 0xd400580c50096 0x1435640358d6a) (w 0x14601a86848097 0x84029c0070269 0xc22010c20b0b66 0x30453c4059819a)) (q (w 0x209442d898a80bb 0x55c02b818b131a 0x2672030c37d03e2 0xe5c48284f710b2) (w 0x1b12032c00b07a6 0x15c0f88ae30042 0x17437086cf0082 0x13dc482810300ca))) (q (q (w 0xe5c01a805107a6 0x1082010c00b0d6a 0xd6005882b02fe 0x1ad40108ab50efd) (w 0x88446940218016 0x10600588a709ca 0x84358863b0d65 0x1aaa020c6b50082)) (q (w 0x10440e86b70122 0x8435886b500a2 0x12cc59c40218016 0x1540f7807e8083) (w 0x2c02c405186fe 0xb841bb8aca80ab 0x176431581630a76 0x160c2c5858d0e4e)))))) (q (q (q (q (q (w 0x23a200ec507003a 0x260201fc3d1007e 0x15f43a8815f06ee 0x3f42cc85a10e02) (w 0x2b8c00e87030212 0xaf40ab80570316 0x7c4447401d8016 0xbc418895480b3)) (q (w 0x1a7412487ff08fa 0xbe005820b0d42 0x7a43968a2b0011 0x1584575405d8116) (w 0x172032c00b0d2a 0x17602a86850016 0x1582034c0410d11 0x2bac04581e901e6))) (q (q (w 0x146c299850700d2 0x13dc1cb80550042 0x1a6005807705b2 0x8428d805d00c9) (w 0x1a403b82d909ee 0x24045868480bb 0x1741ce80b31456 0xe8436a86b100aa)) (q (w 0x1aac00e86b280bb 0xaf407b401d8042 0x19449780f480cb 0x146c00e89f90062) (w 0x7600580f90042 0x1acc27b839700c1 0x1b140d5899c80c3 0xf4c1cb80f900c2)))) (q (q (q (w 0x5f2030c00b09ee 0x4e415a86b70aaa 0x3e44fc803109ee 0x1cc28c40318016) (w 0x9437782d50452 0x13dc1e9855502fa 0x2c2c1b3836913f2 0x1b22012c00b0fce)) (q (w 0x3240cb80250062 0xfc05980d51456 0x15400e8061073a 0x8428d83d309ee) (w 0x7602e86b105b2 0x32c35688e104ad 0x9600583d3072e 0x9434b814b1339))) (q (q (w 0x1acc1e984f7072e 0x9458f86ac804b 0x1ac400e805d0016 0x962838040803b) (w 0x25fc41240318042 0x144188818b100e 0xc44313403f8016 0x32c01f8b6c80a3)) (q (w 0x2c00e8051025a 0x46c0218824807f 0xc440c580c5100e 0x109c34140438016) (w 0x14406a803f0086 0x26201fc01d0042 0x1f3a021c00b100e 0x10c3424055828a))))) (q (q (q (q (w 0xc6018803f0d66 0xf8401fcb6d00a1 0x7440e801d0062 0x5419340318d56) (w 0x178c2cc804f033a 0x20740188076802b 0x25b451a401d803a 0x7600e86aa8063)) (q (w 0x74021c0450d09 0x1b5402986b0809f 0x82c41884f90742 0x14a02ec00b0b66) (w 0x2c2d9820b09f2 0x7040b9808280c3 0xa8404687f700cb 0x13e416c801703e2))) (q (q (w 0x7402e85b300ae 0x29f412340698016 0x45401780d50296 0x1b341be8957010e) (w 0x20c402e84f900c2 0x1a400e85b30416 0x52c01840618016 0x255c043802f01aa)) (q (w 0x1a403083d30d9a 0x7427c802100ba 0x32c032402f8016 0x2c2d984f9137a) (w 0xdf413e86970063 0x5c027805703e2 0x2c00e802105b2 0x1d445058696809f)))) (q (q (q (w 0x60c0b9819d0b42 0x251c1c482410fee 0x10c02b86ad12ae 0x8401783b5009e) (w 0x16cc105804509f2 0x14a017c00b003a 0x16cc10584f907a6 0x82c41886b10016)) (q (w 0x10e005801d0b66 0x1a5c06385d500b1 0x1a1402b803103e2 0x7c400b82d90742) (w 0x7401080450086 0x1aca010c6ad0016 0x74017802116b6 0x2e1a010c6af003b))) (q (q (w 0xe9422484450092 0xe34440807f00a2 0xbe1be82af0812 0xc615e818b0265) (w 0xaf40f882e30ba2 0x8e41fc81c28087 0x13dc34a837d0a9e 0x201c4db86b6808b)) (q (w 0x1ac402181f1008a 0x2c01086b5055e 0xbe01786b0808b 0xb8c00881790335) (w 0x18842ed85a30e9a 0x7c41be84790c56 0x11400584091086 0x2f402d40118042))))))) (q (q (q (q (q (q (w 0x2c16c846b03ee 0x8400881f1005e 0x1dc2358011006e 0x168c16388368023) (w 0xbe00584790c56 0x2008c0110d55 0x262c36c80db04fa 0xa8402b83310972)) (q (w 0x62c0f886db06fa 0x600581570086 0x24d42f6862b03a5 0x7c40ab80f700ae) (w 0x1aac00e80110002 0x661be80188003 0x293c3b9850f07d5 0x81a01bc3fb080e))) (q (q (w 0x16ac2c7828b0246 0x24c53885670b9a 0x1d342238b51013e 0x7ac01b823d0376) (w 0x7940d6830f062a 0x62c1be80570e36 0x84096800b0966 0x1ca42238afe806f)) (q (w 0xdf40c488030076 0x141c1f585070966 0x12cc01b84090077 0x1be201bc0210316) (w 0x216434e809b0816 0x1d345b98b50808b 0x1c6c11e830f062a 0xdc259886b01f2)))) (q (q (q (w 0x21ac01d818b0042 0x8401b818b0966 0x18142ca8a98806f 0x8c08280810056) (w 0x2c02b818b009a 0xc5400985968047 0x204c52e802f0c42 0x8da009c05706fa)) (q (w 0x1c0432581bd034a 0x3ec2cc85a3153a 0x165c0098567035e 0x8c538809f0126) (w 0x62c38d830f062a 0x2c1be805703ca 0x13b424882228057 0x1cdc35a835b0a62))) (q (q (w 0xa6c55a83f90812 0x71435b402f8016 0xee0058ab70d6a 0x7fc07d87f3035d) (w 0x29c44b180130b2e 0x15c0c5808d013e 0x12d401140138016 0x4c011c37d0056)) (q (w 0x73c013802f0076 0x843568ab50536 0x35a009c00b006e 0x2c1fc81f90e7e) (w 0xec3fe8022804f 0x740098045004e 0x400880370042 0x2c11240018d56))))) (q (q (q (q (w 0x4e005820a8023 0x1fb2011c00b0a95 0x2c15340278016 0xbe00588548057) (w 0x247201bc00b110d 0x2c4cf403b8016 0x1260058760808b 0x298a026c00b14bd)) (q (w 0x2c048404f8016 0x1660058b1e80a7 0x70202dc00b128d 0x2c3da405d8016) (w 0x196005806680c3 0x92a033c00b0ffd 0x2c2d940698016 0x17e005805e80d7))) (q (q (w 0x21a036c00b100d 0x2c00b406f8016 0x1c60058128802f 0x73a039c00b0841) (w 0x1b43aa400b8016 0x1d600086b280db 0x6a025c04b0d69 0xcf200dc063067e)) (q (w 0x133428681ed162e 0x1042e8863f147e 0xaf401884b3053a 0x1b4345403183e2) (w 0x1d435a80050062 0x4fc07f8b08800b 0x62c25980430082 0x1d40258005057a)))) (q (q (q (w 0x1643564005804a 0xa2002c075000a 0x1435882af0062 0x158a012c01d00ea) (w 0x18b401e80150582 0x62c188805108d2 0x9428380050d62 0x15455640058d6e)) (q (w 0x7c400785a90fc6 0x4e408785d0801f 0x1a0c00f81f105c6 0x6a415a818b001e) (w 0x44c02c868b08be 0x17c1eb85550066 0x3e03a84f7000a 0x1c0c33c8145014d))) (q (q (w 0x1bba00ac0570b76 0x35448483c709d6 0x1c5c15a818b002a 0x142aa803308be) (w 0x1d41eb8059001e 0x17c01f400f89ee 0x1acc358800509ea 0x6355800f0002)) (q (w 0x9b40c380631515 0x287c09f866704f6 0x27b2002c5070e26 0x2ae400685210036) (w 0x113c00282bf0572 0x7c4283835d06ae 0xad4011400580ae 0xdc462805c801b)))))) (q (q (q (q (q (w 0x3e00084ff0026 0x1240348b9514a9 0x5600084ff0026 0x1c400a847f0f71) (w 0x13fc00980490f6e 0x102c02640158002 0xcac01c401b8dc2 0x2401583f10942)) (q (w 0xf6c0388065108e 0xdf402487b7009e 0x7437086950036 0x8427f8017045a) (w 0x1ac00781f1000e 0x2616c800100a6 0x110c00482270d65 0xf6c0228a850ac2))) (q (q (w 0xad40ca868501d2 0x87c0118061005e 0x1ac16c81f109fe 0xa8435940098002) (w 0x1ac007808d0012 0x2252004c2d90002 0x1adc3d782b515ea 0x1dd435a80150d0a)) (q (w 0x243aa89af07ae 0x1c0f8800f011a 0xb6400984ff00d6 0x24e2003c001002e) (w 0x17413480d515aa 0x5c16c80130022 0x1c35840098002 0x1edc00687ae800f)))) (q (q (q (w 0xabc0f886850092 0x400b80070042 0x3400282ae801b 0xe9a002c0070042) (w 0x10241be808d0f26 0x17c3db86b300ba 0xb6434286b70092 0x403584f9002e)) (q (w 0x8400382af071a 0x238c44a4005800a 0xc44004808d1432 0x13e40f880170026) (w 0x141c6800100d6 0x11c002c0070042 0x1435640078d0a 0x1ac401a86b4800b))) (q (q (w 0x62004c001000a 0x1cc0a5802704d2 0x1ac4359869701e2 0x7400580070012) (w 0x1ac12081950392 0x16c01d801309f2 0x1ac2003c001000a 0x4002800707ee)) (q (w 0x744ff86ae800f 0x9040c1806f01aa 0x16c00984f900d6 0x260038001000a) (w 0x400e83e51141 0x1c1da80050006 0xe0048005005a 0x75423d89df0d6d))))) (q (w 0x2400189d90abe 0x19c01d8241032a 0x13e4035800500b6 0x10026) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h28 h44 h58 h59 h64 h79 h114 h116 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u124 := (R (R (R Z3978 u15 15) u60 60) u79 79)
  have u115 := (R u124 (R u116 (R u114 Z2675 114) 116) 124)
  have u120 := (R u124 (R u116 (R u114 Z2684 114) 116) 124)
  have u100 := (R u124 (R u116 (R u114 Z2687 114) 116) 124)
  have u84 := (R u124 (R u116 (R u114 Z2688 114) 116) 124)
  have u122 := (R u124 (R u121 (R u114 Z2974 114) 121) 124)
  have u20 := (R (R (R Z3963 u15 15) u79 79) u84 84)
  have u36 := (R (R (R Z3969 u15 15) u79 79) u100 100)
  have u51 := (R (R (R Z3974 u15 15) u79 79) u115 115)
  have u56 := (R (R (R Z3977 u15 15) u79 79) u120 120)
  have good : Claims4 f s2614025 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u57 Z1239 57),Z2335,Z3712⟩,⟨(R u1 Z421 1),Z1518,Z2478,Z3917⟩,⟨(R Z586 u28 28),(R u36 Z1723 36),(R u124 (R u116 Z3096 116) 124),(R Z586 u28 28)⟩,⟨(R (R Z930 u81 81) u84 84),(R u56 (R u36 Z2030 36) 56),Z3417,(R (R Z930 u81 81) u84 84)⟩⟩,⟨⟨(R u65 Z69 65),Z1326,Z2358,Z3759⟩,⟨Z475,Z1541,Z2753,Z3951⟩,⟨(R (R Z639 u5 5) u15 15),(R u36 Z1822 36),(R (R Z3180 u58 58) u64 64),(R (R Z639 u5 5) u15 15)⟩,⟨(R (R (R u20 Z1015 20) u28 28) u52 52),Z2117,Z3514,(R (R (R u20 Z1015 20) u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z130 65),Z1389,Z2380,Z3827⟩,⟨Z499,Z1566,Z2852,Z4054⟩,⟨Z721,(R u37 Z1911 37),Z3247,Z721⟩,⟨(R u85 Z1107 85),Z2203,Z3577,(R u85 Z1107 85)⟩⟩,⟨⟨Z287,Z1470,Z2416,Z3879⟩,⟨Z528,(R (R Z1629 u28 28) u64 64),(R u121 Z2935 121),Z4140⟩,⟨Z816,(R u101 Z1986 101),(R Z3314 u120 120),Z816⟩,⟨Z1182,(R u124 Z2265 124),Z3635,Z1182⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u57 Z1251 57),Z2341,Z3718⟩,⟨(R u65 Z447 65),Z1524,Z2485,Z3924⟩,⟨(R (R Z591 u28 28) u44 44),(R u114 Z1758 114),(R u57 Z3111 57),(R (R Z591 u28 28) u44 44)⟩,⟨(R u20 Z944 20),(R (R Z2060 u100 100) u120 120),Z3436,(R u20 Z944 20)⟩⟩,⟨⟨(R u1 Z90 1),(R Z1339 u122 122),Z2365,Z3763⟩,⟨Z479,Z1545,(R u114 Z2796 114),(R (R Z3964 u15 15) u79 79)⟩,⟨(R (R Z668 u69 69) u79 79),(R (R (R u36 Z1843 36) u44 44) u52 52),(R Z3205 u122 122),(R (R Z668 u69 69) u79 79)⟩,⟨(R u85 Z1062 85),(R (R Z2141 u44 44) u58 58),Z3522,(R u85 Z1062 85)⟩⟩,⟨⟨(R u36 (R u20 Z151 20) 36),Z1421,Z2387,Z3831⟩,⟨Z503,Z1583,(R u56 Z2863 56),Z4064⟩,⟨Z789,(R u101 Z1934 101),Z3261,Z789⟩,⟨Z1129,Z2219,Z3598,Z1129⟩⟩,⟨⟨(R Z298 u69 69),Z1500,(R Z2434 u79 79),Z3883⟩,⟨Z546,Z1638,(R u121 Z2939 121),Z546⟩,⟨Z820,(R u101 Z1997 101),Z3322,Z820⟩,⟨(R u20 Z1193 20),(R u37 Z2278 37),Z3656,(R u20 Z1193 20)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u121 Z1277 121),Z2345,Z3724⟩,⟨Z462,Z1530,(R u116 (R u114 Z2580 114) 116),Z3931⟩,⟨Z603,(R u51 (R u36 Z1773 36) 51),(R u121 Z3132 121),Z603⟩,⟨(R u51 Z956 51),(R u57 Z2074 57),Z3447,(R u51 Z956 51)⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1363 u28 28) u59 59),Z2369,Z3787⟩,⟨Z488,Z1550,Z2806,(R (R Z3971 u15 15) u79 79)⟩,⟨Z684,(R u101 Z1891 101),(R Z3210 u122 122),Z684⟩,⟨(R u21 Z1078 21),(R Z2167 u122 122),Z3564,(R u21 Z1078 21)⟩⟩,⟨⟨(R u20 Z158 20),(R u124 Z1427 124),Z2399,Z3866⟩,⟨Z507,Z1592,(R (R u56 (R Z2884 u52 52) 56) u64 64),Z4077⟩,⟨Z793,(R u37 Z1959 37),Z3293,Z793⟩,⟨(R u85 Z1157 85),Z2250,Z3614,(R u85 Z1157 85)⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z1510,(R (R Z2456 u44 44) u64 64),Z3895⟩,⟨Z558,Z1647,(R u121 Z2943 121),Z558⟩,⟨(R Z826 u79 79),(R u36 Z2016 36),Z3328,(R Z826 u79 79)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R u101 Z2313 101),Z3665,(R u56 (R u20 Z1200 20) 56)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z1311 u28 28) u58 58),Z2349,Z3752⟩,⟨Z471,Z1537,(R (R (R u51 Z2615 51) u52 52) u59 59),Z3944⟩,⟨Z614,(R u51 Z1785 51),(R u121 Z3144 121),Z614⟩,⟨(R u20 Z990 20),(R u121 Z2096 121),Z3508,(R u20 Z990 20)⟩⟩,⟨⟨(R u65 Z126 65),(R Z1367 u59 59),Z2374,Z3816⟩,⟨Z495,Z1557,(R u56 Z2814 56),Z4034⟩,⟨Z708,(R u37 Z1906 37),(R (R Z3233 u59 59) u64 64),Z708⟩,⟨(R u21 Z1085 21),(R (R Z2191 u44 44) u59 59),Z3570,(R u21 Z1085 21)⟩⟩,⟨⟨Z172,(R u124 Z1436 124),Z2409,Z3875⟩,⟨Z516,Z1606,(R u57 Z2925 57),Z4122⟩,⟨Z797,(R u37 Z1972 37),(R u124 Z3302 124),Z797⟩,⟨(R u85 Z1168 85),Z2256,Z3618,(R u85 Z1168 85)⟩⟩,⟨⟨Z403,Z1514,(R (R Z2461 u44 44) u64 64),Z3903⟩,⟨Z565,Z1655,(R u124 (R u121 Z3029 121) 124),Z565⟩,⟨(R (R Z908 u17 17) u50 50),(R u56 (R u36 Z2023 36) 56),Z3337,(R (R Z908 u17 17) u50 50)⟩,⟨Z1222,Z2329,Z3680,Z1222⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u57 Z1242 57),Z2336,Z3713⟩,⟨(R u65 Z434 65),Z1519,Z2482,Z3918⟩,⟨(R (R Z588 u28 28) u44 44),(R u36 Z1727 36),(R u124 (R Z3101 u122 122) 124),(R (R Z588 u28 28) u44 44)⟩,⟨Z936,(R u56 Z2031 56),Z3432,Z936⟩⟩,⟨⟨(R u65 Z70 65),(R Z1336 u122 122),Z2359,Z3760⟩,⟨Z476,Z1542,(R u56 Z2767 56),Z3952⟩,⟨(R (R Z640 u5 5) u15 15),(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R Z3181 u58 58) u64 64),(R (R Z640 u5 5) u15 15)⟩,⟨(R u21 Z1044 21),Z2135,Z3515,(R u21 Z1044 21)⟩⟩,⟨⟨Z141,Z1390,Z2382,Z3828⟩,⟨Z500,Z1571,(R (R (R Z2853 u115 115) u117 117) u120 120),Z4055⟩,⟨Z723,(R u37 Z1913 37),Z3258,Z723⟩,⟨(R u85 Z1110 85),Z2211,Z3578,(R u85 Z1110 85)⟩⟩,⟨⟨Z288,(R u85 Z1475 85),Z2420,Z3880⟩,⟨Z532,(R (R Z1631 u28 28) u64 64),(R u121 Z2936 121),Z4167⟩,⟨Z817,(R u101 Z1987 101),Z3317,Z817⟩,⟨(R u20 Z1187 20),(R u124 Z2268 124),Z3652,(R u20 Z1187 20)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u121 Z1265 121),Z2342,Z3719⟩,⟨Z455,Z1526,Z2486,Z3925⟩,⟨Z597,Z1765,(R u57 Z3112 57),Z597⟩,⟨(R u51 (R u20 Z945 20) 51),Z2064,Z3437,(R u51 (R u20 Z945 20) 51)⟩⟩,⟨⟨(R u1 Z92 1),(R Z1340 u122 122),Z2366,Z3764⟩,⟨Z481,Z1546,(R u114 Z2797 114),(R (R Z3965 u15 15) u79 79)⟩,⟨(R (R Z670 u69 69) u79 79),(R (R (R u36 Z1844 36) u44 44) u52 52),(R Z3206 u122 122),(R (R Z670 u69 69) u79 79)⟩,⟨(R u85 Z1066 85),(R (R Z2143 u44 44) u58 58),Z3524,(R u85 Z1066 85)⟩⟩,⟨⟨(R u20 Z155 20),Z1423,Z2388,Z3832⟩,⟨Z504,Z1584,(R (R u56 (R Z2880 u52 52) 56) u64 64),Z4068⟩,⟨Z790,(R u101 Z1936 101),Z3262,Z790⟩,⟨(R u21 Z1140 21),Z2220,Z3602,(R u21 Z1140 21)⟩⟩,⟨⟨Z332,Z1501,Z2435,Z3884⟩,⟨Z547,Z1642,(R u121 Z2940 121),Z547⟩,⟨Z821,(R u101 Z1998 101),Z3323,Z821⟩,⟨(R u56 (R u20 Z1195 20) 56),Z2299,Z3658,(R u56 (R u20 Z1195 20) 56)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1288,Z2346,Z3735⟩,⟨Z463,Z1532,(R u116 (R u114 Z2583 114) 116),Z3938⟩,⟨Z604,(R u36 Z1774 36),(R u121 Z3137 121),Z604⟩,⟨Z979,(R u57 Z2076 57),Z3473,Z979⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1364 u28 28) u59 59),Z2370,Z3789⟩,⟨Z489,Z1552,(R u56 (R u51 Z2811 51) 56),(R (R Z3972 u15 15) u79 79)⟩,⟨Z687,(R u101 Z1895 101),Z3211,Z687⟩,⟨(R u21 Z1080 21),(R Z2169 u122 122),Z3566,(R u21 Z1080 21)⟩⟩,⟨⟨(R u36 Z159 36),(R u124 Z1430 124),(R Z2404 u15 15),Z3868⟩,⟨Z510,Z1597,(R (R u56 (R Z2885 u52 52) 56) u64 64),Z4078⟩,⟨Z794,(R u37 Z1960 37),Z3294,Z794⟩,⟨(R u85 Z1159 85),(R u124 Z2252 124),Z3615,(R u85 Z1159 85)⟩⟩,⟨⟨Z400,Z1511,(R (R Z2458 u44 44) u64 64),Z3896⟩,⟨(R Z559 u79 79),Z1648,(R u121 Z2944 121),(R Z559 u79 79)⟩,⟨Z883,(R u56 (R u36 Z2017 36) 56),Z3331,Z883⟩,⟨(R u56 (R u20 Z1201 20) 56),(R u101 Z2316 101),Z3666,(R u56 (R u20 Z1201 20) 56)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z1312 u28 28) u58 58),Z2353,Z3753⟩,⟨Z472,Z1538,(R (R (R u51 Z2616 51) u52 52) u59 59),Z3945⟩,⟨Z615,Z1809,Z3158,Z615⟩,⟨(R (R (R u20 Z1011 20) u28 28) u52 52),(R u121 Z2100 121),Z3509,(R (R (R u20 Z1011 20) u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z127 65),Z1373,Z2375,Z3817⟩,⟨Z496,Z1558,(R u56 Z2815 56),Z4041⟩,⟨Z709,(R u37 Z1907 37),(R (R Z3234 u59 59) u64 64),Z709⟩,⟨(R u85 Z1103 85),(R (R Z2193 u44 44) u59 59),Z3572,(R u85 Z1103 85)⟩⟩,⟨⟨Z178,(R u124 Z1439 124),Z2411,Z3876⟩,⟨Z520,Z1609,(R u57 Z2926 57),Z4123⟩,⟨(R Z799 u15 15),(R u37 Z1974 37),(R u124 Z3303 124),(R Z799 u15 15)⟩,⟨(R u85 Z1170 85),(R u124 Z2259 124),Z3619,(R u85 Z1170 85)⟩⟩,⟨⟨Z404,Z1515,Z2468,Z3907⟩,⟨Z566,Z1657,(R u121 Z3037 121),Z566⟩,⟨Z926,(R u56 Z2025 56),Z3339,Z926⟩,⟨(R (R Z1230 u84 84) u120 120),Z2330,Z3707,(R (R Z1230 u84 84) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z1245 57),Z2339,Z3715⟩,⟨(R u65 Z437 65),Z1520,Z2483,(R (R Z3919 u15 15) u79 79)⟩,⟨(R (R Z589 u28 28) u44 44),(R (R Z1737 u33 33) u50 50),Z3105,(R (R Z589 u28 28) u44 44)⟩,⟨(R u20 Z941 20),Z2046,Z3433,(R u20 Z941 20)⟩⟩,⟨⟨(R u65 Z71 65),(R Z1337 u122 122),Z2361,Z3761⟩,⟨Z477,Z1543,(R u56 Z2768 56),Z3959⟩,⟨(R (R Z665 u69 69) u79 79),(R (R u36 Z1841 36) u52 52),(R (R Z3184 u58 58) u64 64),(R (R Z665 u69 69) u79 79)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R Z2138 u44 44) u58 58),Z3517,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u20 Z149 20),Z1391,Z2383,Z3829⟩,⟨Z501,(R Z1577 u15 15),(R (R (R Z2855 u115 115) u117 117) u120 120),Z4056⟩,⟨Z777,(R u101 Z1932 101),Z3259,Z777⟩,⟨(R u85 Z1111 85),Z2217,Z3579,(R u85 Z1111 85)⟩⟩,⟨⟨Z291,(R u85 Z1481 85),Z2425,Z3881⟩,⟨Z541,(R (R Z1632 u28 28) u64 64),(R u121 Z2937 121),Z541⟩,⟨Z818,(R u101 Z1995 101),Z3318,Z818⟩,⟨(R u56 (R u20 Z1189 20) 56),(R Z2271 u100 100),Z3653,(R u56 (R u20 Z1189 20) 56)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u121 Z1268 121),Z2343,Z3721⟩,⟨Z459,Z1527,Z2487,Z3929⟩,⟨Z598,(R u36 Z1770 36),(R u57 Z3117 57),Z598⟩,⟨(R u51 (R u20 Z946 20) 51),(R u57 Z2067 57),Z3439,(R u51 (R u20 Z946 20) 51)⟩⟩,⟨⟨(R u1 Z102 1),Z1341,Z2367,Z3784⟩,⟨Z484,Z1547,Z2799,(R (R Z3966 u15 15) u79 79)⟩,⟨Z671,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z3207 u122 122),Z671⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z2164 u122 122),Z3525,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u36 Z156 36),(R u124 Z1424 124),Z2390,Z3854⟩,⟨Z505,Z1586,(R (R u56 (R Z2881 u52 52) 56) u64 64),Z4069⟩,⟨Z791,(R u101 Z1939 101),Z3263,Z791⟩,⟨(R u21 Z1144 21),Z2221,Z3603,(R u21 Z1144 21)⟩⟩,⟨⟨Z333,Z1504,Z2437,Z3885⟩,⟨Z548,Z1644,(R u121 Z2941 121),Z548⟩,⟨Z822,(R u101 Z2000 101),Z3325,Z822⟩,⟨(R u56 Z1197 56),(R u101 Z2304 101),Z3660,(R u56 Z1197 56)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1305,Z2347,Z3737⟩,⟨Z465,Z1533,(R (R u114 Z2592 114) u122 122),Z3939⟩,⟨Z612,(R u51 (R u36 Z1775 36) 51),(R u121 Z3138 121),Z612⟩,⟨(R (R (R Z985 u81 81) u84 84) u115 115),(R u57 Z2080 57),Z3488,(R (R (R Z985 u81 81) u84 84) u115 115)⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1365 u28 28) u59 59),Z2371,Z3791⟩,⟨Z491,Z1553,(R u56 (R u51 Z2812 51) 56),(R (R Z3979 u15 15) u79 79)⟩,⟨Z698,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3231,Z698⟩,⟨(R u21 Z1081 21),Z2170,Z3568,(R u21 Z1081 21)⟩⟩,⟨⟨(R u36 (R u20 Z160 20) 36),Z1432,(R Z2406 u15 15),Z3873⟩,⟨Z512,(R Z1600 u79 79),(R u57 Z2923 57),Z4114⟩,⟨Z795,(R u37 Z1969 37),(R u124 Z3296 124),Z795⟩,⟨(R u85 Z1166 85),Z2253,Z3616,(R u85 Z1166 85)⟩⟩,⟨⟨Z401,Z1512,(R Z2459 u64 64),(R (R Z3897 u15 15) u79 79)⟩,⟨(R Z560 u79 79),Z1652,(R u124 (R u121 Z3026 121) 124),(R Z560 u79 79)⟩,⟨(R u20 Z894 20),(R u56 Z2019 56),Z3333,(R u20 Z894 20)⟩,⟨(R u56 Z1202 56),(R u101 Z2317 101),Z3668,(R u56 Z1202 56)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z1314 u28 28) u58 58),Z2354,Z3756⟩,⟨Z473,Z1539,(R (R (R u51 Z2618 51) u52 52) u59 59),Z3946⟩,⟨Z616,(R (R (R Z1814 u97 97) u100 100) u115 115),Z3178,Z616⟩,⟨(R (R (R u20 Z1013 20) u28 28) u52 52),(R u121 Z2102 121),Z3510,(R (R (R u20 Z1013 20) u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z128 65),Z1381,Z2377,Z3823⟩,⟨Z497,Z1560,(R u51 Z2823 51),Z4049⟩,⟨Z718,(R u37 Z1908 37),(R (R Z3236 u59 59) u64 64),Z718⟩,⟨(R u85 Z1104 85),(R (R Z2194 u44 44) u59 59),Z3574,(R u85 Z1104 85)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R Z1441 u84 84),Z2413,Z3877⟩,⟨Z521,(R Z1627 u28 28),(R u57 Z2927 57),Z4132⟩,⟨Z814,Z1983,Z3306,Z814⟩,⟨(R u85 Z1171 85),(R u124 Z2261 124),Z3620,(R u85 Z1171 85)⟩⟩,⟨⟨(R u1 Z408 1),Z1516,Z2469,Z3908⟩,⟨Z567,Z1658,(R u121 Z3038 121),Z567⟩,⟨(R u114 Z927 114),(R u56 (R u36 Z2028 36) 56),Z3341,(R u114 Z927 114)⟩,⟨(R (R Z1231 u84 84) u120 120),Z2332,Z3708,(R (R Z1231 u84 84) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 Z1248 57),Z2340,Z3716⟩,⟨(R u65 Z443 65),Z1521,Z2484,Z3923⟩,⟨(R (R Z590 u28 28) u44 44),(R u114 Z1755 114),(R u57 Z3106 57),(R (R Z590 u28 28) u44 44)⟩,⟨(R u51 (R u20 Z943 20) 51),Z2052,Z3434,(R u51 (R u20 Z943 20) 51)⟩⟩,⟨⟨Z88,(R Z1338 u122 122),Z2362,Z3762⟩,⟨Z478,Z1544,(R (R Z2778 u50 50) u53 53),Z3960⟩,⟨(R (R Z666 u69 69) u79 79),(R (R (R u36 Z1842 36) u44 44) u52 52),Z3200,(R (R Z666 u69 69) u79 79)⟩,⟨(R u85 Z1060 85),(R (R Z2140 u44 44) u58 58),Z3521,(R u85 Z1060 85)⟩⟩,⟨⟨(R u36 Z150 36),Z1392,Z2385,Z3830⟩,⟨Z502,Z1580,(R u56 Z2862 56),Z4063⟩,⟨Z788,(R u101 Z1933 101),Z3260,Z788⟩,⟨Z1128,Z2218,Z3591,Z1128⟩⟩,⟨⟨(R Z295 u69 69),Z1496,(R Z2432 u79 79),Z3882⟩,⟨Z542,Z1634,(R u121 Z2938 121),Z542⟩,⟨Z819,(R u101 Z1996 101),Z3321,Z819⟩,⟨(R u56 Z1191 56),Z2276,Z3654,(R u56 Z1191 56)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u121 Z1271 121),Z2344,Z3722⟩,⟨Z460,Z1529,(R u116 (R u114 Z2579 114) 116),Z3930⟩,⟨Z600,(R u51 (R u36 Z1771 36) 51),(R u57 Z3118 57),Z600⟩,⟨(R u51 Z954 51),(R u57 Z2070 57),Z3445,(R u51 Z954 51)⟩⟩,⟨⟨(R u1 Z103 1),Z1358,Z2368,Z3786⟩,⟨Z486,Z1549,(R (R Z2803 u117 117) u120 120),(R (R Z3970 u15 15) u79 79)⟩,⟨Z677,(R u101 Z1889 101),(R Z3209 u122 122),Z677⟩,⟨(R u21 Z1077 21),(R Z2166 u122 122),Z3563,(R u21 Z1077 21)⟩⟩,⟨⟨(R u36 (R u20 Z157 20) 36),Z1426,Z2394,Z3861⟩,⟨Z506,Z1588,(R u56 (R Z2882 u52 52) 56),Z4070⟩,⟨Z792,Z1958,(R u124 Z3291 124),Z792⟩,⟨(R u85 Z1156 85),Z2222,Z3610,(R u85 Z1156 85)⟩⟩,⟨⟨Z336,Z1507,Z2439,Z3886⟩,⟨Z554,Z1646,(R u121 Z2942 121),Z554⟩,⟨Z823,Z2011,Z3327,Z823⟩,⟨(R u20 Z1199 20),(R u101 Z2311 101),Z3663,(R u20 Z1199 20)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z1310 u28 28) u58 58),Z2348,Z3746⟩,⟨Z469,Z1536,(R u51 Z2613 51),(R (R Z3940 u15 15) u79 79)⟩,⟨Z613,(R u51 Z1782 51),(R u121 Z3143 121),Z613⟩,⟨(R (R (R Z986 u81 81) u84 84) u115 115),(R u121 Z2093 121),Z3495,(R (R (R Z986 u81 81) u84 84) u115 115)⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1366 u28 28) u59 59),Z2372,Z3792⟩,⟨Z492,Z1554,(R u56 (R u51 Z2813 51) 56),(R (R Z3980 u15 15) u79 79)⟩,⟨Z700,Z1905,(R (R Z3232 u59 59) u64 64),Z700⟩,⟨(R u21 Z1083 21),Z2188,Z3569,(R u21 Z1083 21)⟩⟩,⟨⟨(R u36 (R u20 Z161 20) 36),(R u124 Z1433 124),(R Z2408 u15 15),Z3874⟩,⟨Z515,(R Z1603 u79 79),(R u57 Z2924 57),Z4115⟩,⟨Z796,(R u37 Z1971 37),(R u124 Z3297 124),Z796⟩,⟨(R u85 Z1167 85),(R u124 Z2255 124),Z3617,(R u85 Z1167 85)⟩⟩,⟨⟨Z402,Z1513,(R (R Z2460 u44 44) u64 64),Z3902⟩,⟨(R Z564 u79 79),Z1654,(R u124 (R u121 Z3028 121) 124),(R Z564 u79 79)⟩,⟨(R u20 Z897 20),(R u36 Z2022 36),Z3335,(R u20 Z897 20)⟩,⟨Z1216,Z2325,Z3670,Z1216⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1319,Z2356,Z3758⟩,⟨Z474,Z1540,(R (R (R u51 Z2619 51) u52 52) u59 59),Z3950⟩,⟨Z617,(R u36 Z1819 36),(R (R Z3179 u58 58) u64 64),Z617⟩,⟨(R (R (R u20 Z1014 20) u28 28) u52 52),(R u121 Z2106 121),Z3512,(R (R (R u20 Z1014 20) u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z129 65),Z1388,Z2379,Z3826⟩,⟨Z498,Z1562,(R u51 Z2824 51),Z4050⟩,⟨Z719,(R u37 Z1910 37),(R Z3237 u59 59),Z719⟩,⟨(R u85 Z1106 85),(R (R Z2195 u44 44) u59 59),Z3575,(R u85 Z1106 85)⟩⟩,⟨⟨Z284,(R u21 Z1449 21),Z2414,Z3878⟩,⟨Z522,(R (R Z1628 u28 28) u64 64),(R u57 Z2928 57),Z4139⟩,⟨Z815,(R u101 Z1985 101),(R u124 Z3309 124),Z815⟩,⟨Z1180,Z2262,Z3632,Z1180⟩⟩,⟨⟨(R u1 Z411 1),Z1517,Z2471,Z3909⟩,⟨Z570,Z1712,(R u121 Z3041 121),Z570⟩,⟨(R u114 Z929 114),(R u36 Z2029 36),Z3412,(R u114 Z929 114)⟩,⟨Z1235,Z2333,Z3710,Z1235⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
