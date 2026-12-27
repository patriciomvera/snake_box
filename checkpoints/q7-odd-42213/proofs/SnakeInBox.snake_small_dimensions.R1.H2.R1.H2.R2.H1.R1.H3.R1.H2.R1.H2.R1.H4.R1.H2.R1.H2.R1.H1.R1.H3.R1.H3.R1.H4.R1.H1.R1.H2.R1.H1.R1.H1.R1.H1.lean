import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2743052 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375389) (lf 57349) (lf 57349)) (lf 99517413499013) (lf 99135754527527676485877768) (lf 8781695141208057757862)) (node (node (lf 7379454313395251101828) (lf 3178845) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7449600047) (lf 44535388905489) (lf 139104396091565)) (node (node (lf 12147925125) (lf 117657408552976) (lf 12147925125) (lf 12147925125)) (lf 1405158271601672216) (lf 48934106505241) (lf 974947)) (node (node (lf 86441664369572614550798350) (lf 131953475846196) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 106115691421873) (lf 140202833862815) (lf 14020088509751603462204))) (node (node (node (lf 11074117765) (lf 3178801) (lf 11074117765) (lf 11074117765)) (lf 126455515512999) (lf 1794255) (lf 62129454227529)) (node (node (lf 113811198713999) (lf 3539301) (lf 113811198713999) (lf 113811198713999)) (lf 35737416605713) (lf 132505178579145) (lf 13503584177088541343790)) (node (node (lf 963857191877664914) (lf 123155503644696) (lf 963857191877664914) (lf 963857191877664914)) (lf 35738221912093) (lf 53332555816989) (lf 1859795)) (node (node (lf 53328528793629) (lf 123158187999296) (lf 53328528793629) (lf 53328528793629)) (lf 55530505183301) (lf 53332690051105) (lf 141304358887647))) (node (node (node (lf 13355786375) (lf 3522881) (lf 13355786375) (lf 13355786375)) (lf 1044928033423917192) (lf 15906480325) (lf 136904835915977)) (node (node (lf 1543675923) (lf 3391859) (lf 1543675923) (lf 1543675923)) (lf 132503030833321) (lf 5839151123) (lf 1974385)) (node (node (lf 10404369013426366930962) (lf 131951865233436) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 106115557073053) (lf 139103322218701) (lf 7986798679)) (node (node (lf 88521357631641) (lf 125358687682646) (lf 88521357631641) (lf 88521357631641)) (lf 56630687899719) (lf 9445746397716005126304) (lf 141304358904001))) (node (node (node (lf 92918464454791) (lf 3293515) (lf 92918464454791) (lf 92918464454791)) (lf 12685025453) (lf 16040730831) (lf 9150666052579047833768)) (node (node (lf 10182728842672787832836) (lf 3506557) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 93091568025196665124454420) (lf 103367511432038939215151126) (lf 132507057856689)) (node (node (lf 85837127663781805736280084) (lf 1376296) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 11732417495893935505438) (lf 69825498701855) (lf 8389615707)) (node (node (lf 123708011454617) (lf 139653278580836) (lf 123708011454617) (lf 123708011454617)) (lf 127007486173319) (lf 130307497435301) (lf 3195139)))) (node (node (node (node (lf 1204359) (lf 3227941) (lf 1204359) (lf 1204359)) (lf 810742502202318980) (lf 128106595147913) (lf 1908841)) (node (node (lf 95117487743109) (lf 3375457) (lf 95117487743109) (lf 95117487743109)) (lf 11879702671) (lf 62128917192777) (lf 1080994217999302828)) (node (node (lf 47830836387863) (lf 131951059927056) (lf 47830836387863) (lf 47830836387863)) (lf 12819341499) (lf 66526963769369) (lf 1007699)) (node (node (lf 122606352326799) (lf 1572928) (lf 122606352326799) (lf 122606352326799)) (lf 141300197744801) (lf 140202699579599) (lf 1153060609606910172))) (node (node (node (lf 13221798021) (lf 3473717) (lf 13221798021) (lf 13221798021)) (lf 2751782949) (lf 6241787981) (lf 57731139051561)) (node (node (lf 927828394321764486) (lf 3457383) (lf 927828394321764486) (lf 927828394321764486)) (lf 62125695639569) (lf 132506252353737) (lf 132507192058031)) (node (node (lf 84628054144109948558278664) (lf 136349643374616) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 68723570810909) (lf 68725987057693) (lf 8389599349)) (node (node (lf 53328528793617) (lf 136352327729216) (lf 53328528793617) (lf 53328528793617)) (lf 13758963909) (lf 12986944728738600452128) (lf 9445881521099733975230))) (node (node (node (lf 13355901063) (lf 3211591) (lf 13355901063) (lf 13355901063)) (lf 1433773) (lf 15906480269) (lf 132506789388489)) (node (node (lf 12013707411) (lf 3424633) (lf 12013707411) (lf 12013707411)) (lf 106114751733905) (lf 14698602707) (lf 62129856716849)) (node (node (lf 120407060603027) (lf 98966650126366) (lf 120407060603027) (lf 120407060603027)) (lf 139100905971885) (lf 14832738461) (lf 17114783975)) (node (node (lf 106113677910169) (lf 138552827412566) (lf 106113677910169) (lf 106113677910169)) (lf 56630687883271) (lf 15504023779) (lf 141304224751809))) (node (node (node (lf 110512261111943) (lf 3359055) (lf 110512261111943) (lf 110512261111943)) (lf 11611185293) (lf 13893165199) (lf 62129722662957)) (node (node (lf 99516339626131) (lf 3408255) (lf 99516339626131) (lf 99516339626131)) (lf 846776247694688404) (lf 122609976533143) (lf 141303419314353)) (node (node (lf 103914654638229) (lf 123156577386536) (lf 103914654638229) (lf 103914654638229)) (lf 140200686117039) (lf 69825364418639) (lf 17114833147)) (node (node (lf 8265006124671624773776) (lf 139653412798566) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 1035941177416278150) (lf 1062975421309026468) (lf 3326211)))) (node (node (node (node (lf 1409392645) (lf 3309863) (lf 1409392645) (lf 1409392645)) (lf 56628003282983) (lf 936859236700815496) (lf 57731273498665)) (node (node (lf 918828891648401540) (lf 3490145) (lf 918828891648401540) (lf 918828891648401540)) (lf 16040452263) (lf 101553901283135817486237712) (lf 69826572574823)) (node (node (lf 87421443301523) (lf 85772107743256) (lf 87421443301523) (lf 87421443301523)) (lf 16845889723) (lf 16846135515) (lf 111830139851395718072385586)) (node (node (lf 7010483411371519295630) (lf 1867876) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 141300197630113) (lf 9371954918371161194702) (lf 1153060608667254972))) (node (node (node (lf 2617319431) (lf 3178813) (lf 2617319431) (lf 2617319431)) (lf 92919941079177) (lf 7315628109) (lf 66527500509225)) (node (node (lf 26939175837705) (lf 3211631) (lf 26939175837705) (lf 26939175837705)) (lf 106114751783081) (lf 8855446076609906966728) (lf 140203773452495)) (node (node (lf 720660063086346376) (lf 98966515908636) (lf 720660063086346376) (lf 720660063086346376)) (lf 106115557187741) (lf 15101305051) (lf 8389566517)) (node (node (lf 53328528777241) (lf 123158724870216) (lf 53328528777241) (lf 53328528777241)) (lf 125907571875973) (lf 123710025212065) (lf 141304359002361))) (node (node (node (lf 40133852209159) (lf 3408201) (lf 40133852209159) (lf 40133852209159)) (lf 1417261) (lf 7449747535) (lf 128108474212521)) (node (node (lf 14161207443) (lf 3539321) (lf 14161207443) (lf 14161207443)) (lf 8855234388183685070992) (lf 14765670596) (lf 13577312605488510992432)) (node (node (lf 981886983952629915) (lf 117658348077086) (lf 981886983952629915) (lf 981886983952629915)) (lf 9298023808194401632412) (lf 53332690034775) (lf 13872496543863466164312)) (node (node (lf 123708011454623) (lf 131956428636256) (lf 123708011454623) (lf 123708011454623)) (lf 118211393167559) (lf 107598678076773038304280644) (lf 141303956250849))) (node (node (node (lf 110511187370117) (lf 3359063) (lf 110511187370117) (lf 110511187370117)) (lf 15906218125) (lf 8781650092566125265038) (lf 68726792429645)) (node (node (lf 99516339658901) (lf 3539327) (lf 99516339658901) (lf 99516339658901)) (lf 8120705077) (lf 1108007568553951382) (lf 8892402629997261095088)) (node (node (lf 6936696433977169445004) (lf 136350717116456) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 864796144299262110) (lf 123710025195735) (lf 17114816699)) (node (node (lf 55528894341157) (lf 138555109113976) (lf 55528894341157) (lf 55528894341157)) (lf 44535120453701) (lf 108203214782563847118798918) (lf 3547567)))) (node (node (node (node (lf 10000343173) (lf 3244331) (lf 10000343173) (lf 10000343173)) (lf 127005338443943) (lf 1044949476249731208) (lf 66527500755017)) (node (node (lf 87420906365063) (lf 3391845) (lf 87420906365063) (lf 87420906365063)) (lf 8781505959783715618958) (lf 132506252353743) (lf 69826572574767)) (node (node (lf 118207768879239) (lf 1245208) (lf 118207768879239) (lf 118207768879239)) (lf 68723570860085) (lf 14967070875) (lf 2023603)) (node (node (lf 1318945) (lf 2064508) (lf 1318945) (lf 1318945)) (lf 9445602264933595480224) (lf 9371954918370892693662) (lf 14093884496544902398014))) (node (node (node (lf 4764917767) (lf 3375425) (lf 4764917767) (lf 4764917767)) (lf 128104447385737) (lf 14832771277) (lf 128108608659625)) (node (node (lf 7674638247921714299016) (lf 3408241) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132504104607919) (lf 8855446076609906933904) (lf 1144046262788341934)) (node (node (lf 87971199107208) (lf 117658213859356) (lf 87971199107208) (lf 87971199107208)) (lf 139100906021021) (lf 14832853149) (lf 8121147495)) (node (node (lf 35736342700049) (lf 136352864600136) (lf 35736342700049) (lf 35736342700049)) (lf 1026932878649892996) (lf 141302345474209) (lf 141304358969585))) (node (node (node (lf 40133852274697) (lf 3162443) (lf 40133852274697) (lf 40133852274697)) (lf 4094009381) (lf 7449731087) (lf 136904835670185)) (node (node (lf 29138736029715) (lf 3391869) (lf 29138736029715) (lf 29138736029715)) (lf 12550840499) (lf 14765555860) (lf 132507192107241)) (node (node (lf 33537319477275) (lf 131951999451166) (lf 33537319477275) (lf 33537319477275)) (lf 69823350956079) (lf 69825498701911) (lf 16712122600)) (node (node (lf 106113677893777) (lf 126459138850916) (lf 106113677893777) (lf 106113677893777)) (lf 118210990497927) (lf 107598678076773038304034852) (lf 9482770506747171700960))) (node (node (node (lf 110512261177481) (lf 3490135) (lf 110512261177481) (lf 110512261177481)) (lf 4228259887) (lf 62128917192783) (lf 139104396091621)) (node (node (lf 12147957909) (lf 98965710602256) (lf 12147957909) (lf 12147957909)) (lf 4362412057) (lf 53332287348809) (lf 1007733)) (node (node (lf 8117414157133615890572) (lf 109963242962996) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 35738356260913) (lf 140202833862871) (lf 14020088513050675347516)) (node (lf 125905692598437) (lf 99135754527527676485877828) (lf 131407277777095) (lf 3375385))))) (node (node (node (node (node (lf 141838207991812) (lf 3522845) (lf 141838207991812) (lf 141838207991812)) (lf 125906229502117) (lf 99135754527527676485861384) (lf 9076843046387410583718)) (node (node (lf 24740957921293) (lf 3277149) (lf 24740957921293) (lf 24740957921293)) (lf 7449468943) (lf 62128917192781) (lf 139104127590605)) (node (node (lf 6641530511650192507012) (lf 123154966773776) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1531963) (lf 66526426882073) (lf 974931)) (node (node (lf 86441664369572614550765582) (lf 136351522422836) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 106115691421857) (lf 140202699612375) (lf 139105067180221))) (node (node (node (lf 13221601413) (lf 3211569) (lf 13221601413) (lf 13221601413)) (lf 126455515504774) (lf 14631420108) (lf 62129454227497)) (node (node (lf 96217938911367) (lf 3359079) (lf 96217938911367) (lf 96217938911367)) (lf 62126769446957) (lf 132506252353741) (lf 13503584176538181550126)) (node (node (lf 963857191877664902) (lf 125354526933016) (lf 963857191877664902) (lf 963857191877664902)) (lf 68723839311917) (lf 68725718605853) (lf 1859763)) (node (node (lf 35736342749209) (lf 125357211287616) (lf 35736342749209) (lf 35736342749209)) (lf 55530236715013) (lf 12986944728738600517712) (lf 141304358756543))) (node (node (node (lf 10134610055) (lf 3547567) (lf 10134610055) (lf 10134610055)) (lf 1044931881915957384) (lf 13758931085) (lf 136904835915945)) (node (node (lf 1812111379) (lf 3252619) (lf 1812111379) (lf 1812111379)) (lf 106114751766673) (lf 1761491) (lf 62129856946257)) (node (node (lf 87421711769747) (lf 136349911810076) (lf 87421711769747) (lf 87421711769747)) (lf 139101174472877) (lf 123709890863261) (lf 17114800375)) (node (node (lf 88521357631633) (lf 126458199326806) (lf 88521357631633) (lf 88521357631633)) (lf 47833655336967) (lf 1153045214564843680) (lf 141304358772929))) (node (node (node (lf 110510650499207) (lf 3342667) (lf 110510650499207) (lf 110510650499207)) (lf 11879686285) (lf 14027448463) (lf 1941613)) (node (node (lf 86321931657363) (lf 3539325) (lf 86321931657363) (lf 86321931657363)) (lf 103366241173668) (lf 103367511405016791359471638) (lf 141303419347153)) (node (node (lf 85837127663781805736230924) (lf 105564391079976) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 106115691405471) (lf 69825364451415) (lf 8389615675)) (node (node (lf 123708011454609) (lf 131956831289446) (lf 123708011454609) (lf 123708011454609)) (lf 127008023044231) (lf 1062977070778040516) (lf 3227907)))) (node (node (node (node (lf 9798992004) (lf 3326245) (lf 9798992004) (lf 9798992004)) (lf 1026915284316102788) (lf 128107132035269) (lf 62129454243941)) (node (node (lf 95118293082253) (lf 3408225) (lf 95118293082253) (lf 95118293082253)) (lf 16040468655) (lf 53331750363153) (lf 1135039063399170220)) (node (node (lf 47830433718279) (lf 136349106503696) (lf 47830433718279) (lf 47830433718279)) (lf 12685107355) (lf 66526426767385) (lf 1007667)) (node (node (lf 87421577519247) (lf 1638472) (lf 87421577519247) (lf 87421577519247)) (lf 106115557105825) (lf 122609976598687) (lf 1153060609606910140))) (node (node (node (lf 7231862348606289805445) (lf 3506485) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3288670247) (lf 7315529805) (lf 66528037642313)) (node (node (lf 927837191354318991) (lf 3506535) (lf 927837191354318991) (lf 927837191354318991)) (lf 62126769446929) (lf 123709085524113) (lf 140203907735759)) (node (node (lf 88520954929301) (lf 138548666662936) (lf 88520954929301) (lf 88520954929301)) (lf 68723570745373) (lf 68725718491165) (lf 8121131109)) (node (node (lf 53330676293663) (lf 138551351017536) (lf 53330676293663) (lf 53330676293663)) (lf 125907840344261) (lf 12986944728738332016672) (lf 9445881521099197104318))) (node (node (node (lf 13356032135) (lf 3227975) (lf 13356032135) (lf 13356032135)) (lf 1532077) (lf 1695823) (lf 132506789388457)) (node (node (lf 14161191059) (lf 3449251) (lf 14161191059) (lf 14161191059)) (lf 132504104607913) (lf 14430134419) (lf 62129722695729)) (node (node (lf 120407194820755) (lf 1294366) (lf 120407194820755) (lf 120407194820755)) (lf 139100905971869) (lf 16980353181) (lf 17114783959)) (node (node (lf 123705863954585) (lf 139652339056726) (lf 123705863954585) (lf 123705863954585)) (lf 12027664488512367419398) (lf 15436906723) (lf 141304224686305))) (node (node (node (lf 84122371432581) (lf 3490127) (lf 84122371432581) (lf 84122371432581)) (lf 15906218149) (lf 16040845519) (lf 68727060930637)) (node (node (lf 10537312403) (lf 3441023) (lf 10537312403) (lf 10537312403)) (lf 103366241058964) (lf 135804653068439) (lf 141303419117745)) (node (node (lf 121508719763613) (lf 125355600674856) (lf 121508719763613) (lf 121508719763613)) (lf 140200686117023) (lf 52232641437727) (lf 16980599003)) (node (node (lf 1351717) (lf 136355548954736) (lf 1351717) (lf 1351717)) (lf 1035945575462789254) (lf 1062977070777794724) (lf 3350935)))) (node (node (node (node (lf 4630683653) (lf 3326247) (lf 4630683653) (lf 4630683653)) (lf 56627600613383) (lf 8560226109437932765320) (lf 66528037642343)) (node (node (lf 918828892453732493) (lf 3514795) (lf 918828892453732493) (lf 918828892453732493)) (lf 12819226767) (lf 123709085573321) (lf 62129856897103)) (node (node (lf 118207768879251) (lf 86871619387416) (lf 118207768879251) (lf 118207768879251)) (lf 9224227824150620029082) (lf 14832853147) (lf 2056439)) (node (node (lf 8191075032088930599054) (lf 1884262) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 869299194305052832) (lf 8265145767599913156766) (lf 2089087))) (node (node (node (lf 1543626759) (lf 3309887) (lf 1543626759) (lf 1543626759)) (lf 128104447402149) (lf 7315496973) (lf 132506789404901)) (node (node (lf 114910844690577) (lf 3285391) (lf 114910844690577) (lf 114910844690577)) (lf 97318524493969) (lf 8265082710607389065360) (lf 140203773452463)) (node (node (lf 720660063086346376) (lf 1277980) (lf 720660063086346376) (lf 720660063086346376)) (lf 139101174472891) (lf 139103322218715) (lf 7852564533)) (node (node (lf 35736342732817) (lf 125357748158536) (lf 35736342732817) (lf 35736342732817)) (lf 15369609413) (lf 141302345490593) (lf 141304359002353))) (node (node (node (lf 13745036271621) (lf 3424585) (lf 13745036271621) (lf 13745036271621)) (lf 3288703013) (lf 6375989319) (lf 136905372803273)) (node (node (lf 7748434236364146507923) (lf 3187075) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8855301943827497320592) (lf 14765670548) (lf 111225344864161882050265136)) (node (node (lf 981886983818403986) (lf 123155906297886) (lf 981886983818403986) (lf 981886983818403986)) (lf 9298010295745849426076) (lf 69825498701915) (lf 140754200477928)) (node (node (lf 88521223381137) (lf 136354475212896) (lf 88521223381137) (lf 88521223381137)) (lf 127007486189767) (lf 107598678076773038304280612) (lf 141303956250817))) (node (node (node (lf 110512261111941) (lf 3408215) (lf 110512261111941) (lf 110512261111941)) (lf 8707709976289488437388) (lf 1712209) (lf 68726792429613)) (node (node (lf 10537345173) (lf 83572547584016) (lf 10537345173) (lf 10537345173)) (lf 3557105689) (lf 1108003719927611542) (lf 9445818464107209818288)) (node (node (lf 8117288054694580748428) (lf 139649252048936) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1144019321196232862) (lf 140202833862875) (lf 16846119099)) (node (node (lf 10773132750418941878276) (lf 139654620758136) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 48933166964805) (lf 108203214782563847118798886) (lf 3383707)))) (node (node (node (node (lf 11074084997) (lf 3309867) (lf 11074084997) (lf 11074084997)) (lf 127004935774343) (lf 181425459019852) (lf 66527500754985)) (node (node (lf 113809185431687) (lf 3424613) (lf 113809185431687) (lf 113809185431687)) (lf 1450033) (lf 123709085573265) (lf 69826438291535)) (node (node (lf 118208171532435) (lf 105563317338136) (lf 118208171532435) (lf 118208171532435)) (lf 68723570860061) (lf 9224371956933029675162) (lf 2056419)) (node (node (lf 18144022470681) (lf 2080894) (lf 18144022470681) (lf 18144022470681)) (lf 1153027620231053472) (lf 9371950412022486253726) (lf 14093884496544365527102))) (node (node (node (lf 4765048839) (lf 3408193) (lf 4765048839) (lf 4765048839)) (lf 792726454291169416) (lf 15906513101) (lf 136905372803303)) (node (node (lf 7674638256168252850316) (lf 3441009) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132503030849681) (lf 8855446076609772716176) (lf 1080995317645164718)) (node (node (lf 87971199090824) (lf 123155772080156) (lf 87971199090824) (lf 87971199090824)) (lf 106115557138605) (lf 15101305037) (lf 8121147479)) (node (node (lf 53328528744465) (lf 138551887888456) (lf 53328528744465) (lf 53328528744465)) (lf 1630279) (lf 1153045214564942032) (lf 141304358969569))) (node (node (node (lf 40134926016521) (lf 3195211) (lf 40134926016521) (lf 40134926016521)) (lf 7315365933) (lf 100949364644900102929432590) (lf 9150666052579048063176)) (node (node (lf 29139004465171) (lf 3416479) (lf 29139004465171) (lf 29139004465171)) (lf 12148170899) (lf 1761367) (lf 132507192107217)) (node (node (lf 15944730714125) (lf 136350046027806) (lf 15944730714125) (lf 15944730714125)) (lf 69823350956063) (lf 53332690001951) (lf 17181909224)) (node (node (lf 123708011454621) (lf 131956697071716) (lf 123708011454621) (lf 123708011454621)) (lf 127007083520135) (lf 130307766132933) (lf 9482770506746634698944))) (node (node (node (lf 110512261243017) (lf 3359067) (lf 110512261243017) (lf 110512261243017)) (lf 7449485359) (lf 53331750412305) (lf 132507057823949)) (node (node (lf 99516339626117) (lf 1179664) (lf 99516339626117) (lf 99516339626117)) (lf 8120705065) (lf 66526963769431) (lf 958563)) (node (node (lf 1302559) (lf 123157382692916) (lf 1302559) (lf 1302559)) (lf 4362592305) (lf 123710025162911) (lf 14020088513050675216444)) (node (lf 99517145063557) (lf 99135164195684672269221896) (lf 128108608413863) (lf 3473689))))) (node (node (node (node (node (lf 1106053) (lf 3359007) (lf 1106053) (lf 1106053)) (lf 125905692565637) (lf 128107132035271) (lf 9076870068535266164902)) (node (node (lf 42333143965709) (lf 3342685) (lf 42333143965709) (lf 42333143965709)) (lf 11879702695) (lf 53331750395921) (lf 139104127590573)) (node (node (lf 1237015) (lf 125353990062096) (lf 1237015) (lf 1237015)) (lf 4228358203) (lf 66526963769417) (lf 974899)) (node (node (lf 105014166282391) (lf 138550545711156) (lf 105014166282391) (lf 105014166282391)) (lf 141300197744829) (lf 122610245099679) (lf 141304224522429))) (node (node (node (lf 11074183301) (lf 3375413) (lf 11074183301) (lf 11074183301)) (lf 1384489) (lf 1679437) (lf 66527500738633)) (node (node (lf 113810124955783) (lf 3408231) (lf 113810124955783) (lf 113810124955783)) (lf 35737416572945) (lf 123709085556881) (lf 140203907735783)) (node (node (lf 963857191810515078) (lf 126454038577176) (lf 963857191810515078) (lf 963857191810515078)) (lf 68723839311901) (lf 68725987057741) (lf 1728691)) (node (node (lf 53328528793625) (lf 126456722931776) (lf 53328528793625) (lf 53328528793625)) (lf 1459208065542299652) (lf 106389051217826615441096736) (lf 9445881521099734106334))) (node (node (node (lf 13355835527) (lf 3178821) (lf 13355835527) (lf 13355835527)) (lf 1044931881915941000) (lf 15906611405) (lf 128108608430249)) (node (node (lf 10134659219) (lf 3375481) (lf 10134659219) (lf 10134659219)) (lf 132504104607917) (lf 1794259) (lf 62129856946225)) (node (node (lf 102815008792731) (lf 138548935098396) (lf 102815008792731) (lf 102815008792731)) (lf 139101174472861) (lf 139103322218653) (lf 16712130791)) (node (node (lf 106113677910173) (lf 131955757547606) (lf 106113677910173) (lf 106113677910173)) (lf 56629748359175) (lf 1153045214430625952) (lf 141304224751857))) (node (node (node (lf 92919001325703) (lf 3391821) (lf 92919001325703) (lf 92919001325703)) (lf 15906250925) (lf 14966972615) (lf 68727060930661)) (node (node (lf 99516071190675) (lf 3359103) (lf 99516071190675) (lf 99516071190675)) (lf 103366241173652) (lf 103367511432038939215052822) (lf 141303419347121)) (node (node (lf 88521223397525) (lf 109962437656616) (lf 88521223397525) (lf 88521223397525)) (lf 140200686117051) (lf 52232909938719) (lf 8523833435)) (node (node (lf 7084274890716363292816) (lf 136354877866086) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 1035945575865450695) (lf 1062977070778040484) (lf 3252619)))) (node (node (node (node (lf 1089541) (lf 3211559) (lf 1089541) (lf 1089541)) (lf 1026919682631049348) (lf 128106595131529) (lf 66527500755045)) (node (node (lf 112710479126669) (lf 3440993) (lf 112710479126669) (lf 112710479126669)) (lf 12819226791) (lf 62127843385361) (lf 1135037413527748780)) (node (node (lf 47830836371475) (lf 138548129792016) (lf 47830836371475) (lf 47830836371475)) (lf 16845873339) (lf 104576584825608357357961242) (lf 811091)) (node (node (lf 122606218076311) (lf 1753174) (lf 122606218076311) (lf 122606218076311)) (lf 141300197728433) (lf 140202699579551) (lf 1153060609606779068))) (node (node (node (lf 1105927) (lf 3522869) (lf 1105927) (lf 1105927)) (lf 7046832169) (lf 6241755205) (lf 66528037642281)) (node (node (lf 927837191354310790) (lf 3178861) (lf 927837191354310790) (lf 927837191354310790)) (lf 91880723694654925561987088) (lf 132505178546321) (lf 140203907735727)) (node (node (lf 84122774184073) (lf 139648178307096) (lf 84122774184073) (lf 84122774184073)) (lf 95507501207548606221221916) (lf 12839366271999406604316) (lf 8121131061)) (node (node (lf 18143888220177) (lf 139650862661696) (lf 18143888220177) (lf 18143888220177)) (lf 15369576645) (lf 12986944727638820388896) (lf 9445881518900173848766))) (node (node (node (lf 7305658333200028598407) (lf 3293511) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1532079) (lf 5436465223) (lf 136904835899593)) (node (node (lf 10403111059) (lf 3473785) (lf 10403111059) (lf 10403111059)) (lf 132503030800529) (lf 14698569875) (lf 62129722499121)) (node (node (lf 837756402579759250) (lf 105563719991326) (lf 837756402579759250) (lf 837756402579759250)) (lf 139100905906333) (lf 9298167940976811278492) (lf 16577781975)) (node (node (lf 106113677910161) (lf 125359358771296) (lf 106113677910161) (lf 106113677910161)) (lf 12027736546106405347334) (lf 1876069) (lf 141304224686273))) (node (node (node (lf 92918464454789) (lf 3211601) (lf 92918464454789) (lf 92918464454789)) (lf 12684992653) (lf 14966972559) (lf 68727060930605)) (node (node (lf 12147925139) (lf 3473791) (lf 12147925139) (lf 12147925139)) (lf 4362510377) (lf 1108007568553951430) (lf 9445818464107210014928)) (node (node (lf 121506572181645) (lf 126455112319016) (lf 121506572181645) (lf 121506572181645)) (lf 140200551866527) (lf 69825364418591) (lf 16980598971)) (node (node (lf 55528357437477) (lf 138554572243056) (lf 55528357437477) (lf 55528357437477)) (lf 1035945575865442438) (lf 1892455) (lf 3416479)))) (node (node (node (node (lf 4630814725) (lf 3162411) (lf 4630814725) (lf 4630814725)) (lf 1324083581899038726) (lf 1044945627757707400) (lf 62129454243913)) (node (node (lf 918828892453707908) (lf 3539297) (lf 918828892453707908) (lf 918828892453707908)) (lf 16040583343) (lf 132505178595529) (lf 62129856897071)) (node (node (lf 87421443301511) (lf 92369177608216) (lf 87421443301511) (lf 87421443301511)) (lf 1548349) (lf 14967070931) (lf 2023651)) (node (node (lf 8191210140627843104918) (lf 1966192) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1153027620231151792) (lf 9371954918371161194654) (lf 14093884496544902529118))) (node (node (node (lf 2617368583) (lf 3326271) (lf 2617368583) (lf 2617368583)) (lf 97318121808009) (lf 100344827939109294114897932) (lf 136904835916005)) (node (node (lf 6493974569610265067656) (lf 3342703) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132503030849705) (lf 8855378520966094717072) (lf 131407143362735)) (node (node (lf 87971199107220) (lf 105563585773596) (lf 87971199107220) (lf 87971199107220)) (lf 103916399665309) (lf 123709890977949) (lf 2023543)) (node (node (lf 53328528777233) (lf 126457259802696) (lf 53328528777233) (lf 53328528777233)) (lf 13758931077) (lf 141302345474257) (lf 141304359002337))) (node (node (node (lf 40133315338245) (lf 3457353) (lf 40133315338245) (lf 40133315338245)) (lf 4094042157) (lf 7449731143) (lf 136905372803241)) (node (node (lf 1220629) (lf 3219847) (lf 1220629) (lf 1220629)) (lf 3959857203) (lf 14094467220) (lf 13577312605488242360368)) (node (node (lf 981886983952621714) (lf 125354929586206) (lf 981886983952621714) (lf 981886983952621714)) (lf 1564735) (lf 53332690034719) (lf 140754200477928)) (node (node (lf 106113677893785) (lf 138553498501216) (lf 106113677893785) (lf 106113677893785)) (lf 113812943986823) (lf 107598678058756990325784612) (lf 141303956119745))) (node (node (node (lf 92919001391241) (lf 3424599) (lf 92919001391241) (lf 92919001391241)) (lf 1433647) (lf 53331750412361) (lf 13429734148748914294828)) (node (node (lf 99516071190661) (lf 85771570872336) (lf 99516071190661) (lf 99516071190661)) (lf 8120606761) (lf 1108007568553853078) (lf 9445818464106941382832)) (node (node (lf 8117414157133615939732) (lf 1474612) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1581121) (lf 123710025195679) (lf 2072701)) (node (node (lf 99517413531813) (lf 139654889193596) (lf 99517413531813) (lf 99517413531813)) (lf 57729796874311) (lf 108203214755541699262988326) (lf 3326223)))) (node (node (node (node (lf 13221568645) (lf 3326251) (lf 13221568645) (lf 13221568645)) (lf 127005338427527) (lf 1695949) (lf 57731273269289)) (node (node (lf 96217938927759) (lf 3457381) (lf 96217938927759) (lf 96217938927759)) (lf 62126769446959) (lf 132505178595473) (lf 69826438291503)) (node (node (lf 118208171532423) (lf 109961363914776) (lf 118208171532423) (lf 118208171532423)) (lf 35738221977629) (lf 1810525) (lf 2056403)) (node (node (lf 18144022470673) (lf 109964048269376) (lf 18144022470673) (lf 18144022470673)) (lf 1153027620096835744) (lf 1843297) (lf 14093884494345342271550))) (node (node (node (lf 10134560903) (lf 3473729) (lf 10134560903) (lf 10134560903)) (lf 1044931881915957412) (lf 14027432077) (lf 132506789404873)) (node (node (lf 7674638256168252850312) (lf 3457393) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 106114751766697) (lf 1728595) (lf 1144046262788145326)) (node (node (lf 32437673631771) (lf 125354795368476) (lf 32437673631771) (lf 32437673631771)) (lf 106115557138589) (lf 16980386013) (lf 8523800679)) (node (node (lf 53330676293657) (lf 139651399532616) (lf 53330676293657) (lf 53330676293657)) (lf 47834058006599) (lf 1013431976714698912) (lf 141304358969537))) (node (node (node (lf 40134926082057) (lf 3244363) (lf 40134926082057) (lf 40134926082057)) (lf 90673421238059478307602444) (lf 14027448519) (lf 8855486620552901755048)) (node (node (lf 29138736029701) (lf 3441021) (lf 29138736029701) (lf 29138736029701)) (lf 1482805) (lf 103367511432038939215151174) (lf 132507192107185)) (node (node (lf 51129237069845) (lf 138549069316126) (lf 51129237069845) (lf 51129237069845)) (lf 69823216705567) (lf 69825498701903) (lf 2056315)) (node (node (lf 106113677861009) (lf 136354743648356) (lf 106113677861009) (lf 106113677861009)) (lf 127008023109831) (lf 130307766132901) (lf 9482770504547611443392))) (node (node (node (lf 6198790635083801870468) (lf 3391835) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 4228243495) (lf 53331750395977) (lf 132507057823917)) (node (node (lf 10537312389) (lf 105562780467216) (lf 10537312389) (lf 10537312389)) (lf 8120705049) (lf 53332287348761) (lf 958547)) (node (node (lf 34636831121431) (lf 125356405981236) (lf 34636831121431) (lf 34636831121431)) (lf 4362575921) (lf 140202833862863) (lf 14020088513050138345532)) (node (lf 125906229469349) (lf 99135754491495030974873608) (lf 9076870068535266394310) (lf 3522841))))) (node (node (node (node (node (lf 1204357) (lf 3522847) (lf 1204357) (lf 1204357)) (lf 125906229436549) (lf 114912455614601) (lf 9076870067985174806694)) (node (node (lf 86321394720901) (lf 3318163) (lf 86321394720901) (lf 86321394720901)) (lf 12819243183) (lf 62127843418129) (lf 139104127393965)) (node (node (lf 47830433718291) (lf 126453501706256) (lf 47830433718291) (lf 47830433718291)) (lf 8254906427) (lf 53332287234073) (lf 1007715)) (node (node (lf 122606352326807) (lf 139650057355316) (lf 122606352326807) (lf 122606352326807)) (lf 106115691323553) (lf 140202699612319) (lf 139104127525053))) (node (node (node (lf 13221666949) (lf 3391797) (lf 13221666949) (lf 13221666949)) (lf 26940786663461) (lf 5436448837) (lf 66527500738601)) (node (node (lf 113811198828687) (lf 3424615) (lf 113811198828687) (lf 113811198828687)) (lf 62126769446953) (lf 132505178579089) (lf 132507192058063)) (node (node (lf 1253401) (lf 131951596797976) (lf 1253401) (lf 1253401)) (lf 68723570810925) (lf 53332555702301) (lf 1126035161941164210)) (node (node (lf 35736342749201) (lf 131954281152576) (lf 35736342749201) (lf 35736342749201)) (lf 1459221259950268420) (lf 12986944728738600517664) (lf 9445881521099734106302))) (node (node (node (lf 11208417415) (lf 3227973) (lf 11208417415) (lf 11208417415)) (lf 163831125229612) (lf 14832738445) (lf 136905372803301)) (node (node (lf 10403094675) (lf 3408249) (lf 10403094675) (lf 10403094675)) (lf 132503030833297) (lf 1728659) (lf 62129856913457)) (node (node (lf 120407194837147) (lf 139648446742556) (lf 120407194837147) (lf 120407194837147)) (lf 103915996946589) (lf 16980353229) (lf 16712130775)) (node (node (lf 88521357598865) (lf 136353804124246) (lf 88521357598865) (lf 88521357598865)) (lf 56630687948871) (lf 6913040483) (lf 141304224751841))) (node (node (node (lf 110511187370119) (lf 3490125) (lf 110511187370119) (lf 110511187370119)) (lf 12684992677) (lf 16040714439) (lf 62129722662989)) (node (node (lf 10268876947) (lf 3383707) (lf 10268876947) (lf 10268876947)) (lf 99517749035156) (lf 103367511432038389123694614) (lf 132507057660081)) (node (node (lf 103914386186389) (lf 117659019165736) (lf 103914386186389) (lf 103914386186389)) (lf 106115691307167) (lf 69825364451359) (lf 8523833403)) (node (node (lf 8264866511433774596240) (lf 138553901154406) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 963883583378350214) (lf 1044961022799544484) (lf 3293443)))) (node (node (node (node (lf 4630585349) (lf 3227943) (lf 4630585349) (lf 4630585349)) (lf 1368103) (lf 1044949476249747652) (lf 57731273498697)) (node (node (lf 95118293049477) (lf 3473761) (lf 95118293049477) (lf 95118293049477)) (lf 11745419407) (lf 62128917192721) (lf 1957999)) (node (node (lf 47830836371463) (lf 139647641436176) (lf 47830836371463) (lf 47830836371463)) (lf 12819325083) (lf 14967087323) (lf 679987)) (node (node (lf 122606218043535) (lf 1835104) (lf 122606218043535) (lf 122606218043535)) (lf 141300197728417) (lf 140202699514015) (lf 1139548160517701820))) (node (node (node (lf 1543577607) (lf 3326265) (lf 1543577607) (lf 1543577607)) (lf 97318121824421) (lf 7315497029) (lf 62129453998121)) (node (node (lf 26939175854089) (lf 3309933) (lf 26939175854089) (lf 26939175854089)) (lf 91882494582086001678942224) (lf 132506252353681) (lf 132507191861423)) (node (node (lf 88520954912905) (lf 86871887822876) (lf 88520954912905) (lf 88520954912905)) (lf 106115557187765) (lf 12839492372788972978204) (lf 8389566565)) (node (node (lf 35736342732825) (lf 117661166649416) (lf 35736342732825) (lf 35736342732825)) (lf 13490495621) (lf 141302345490653) (lf 9408965512754617893054))) (node (node (node (lf 1122313) (lf 3375433) (lf 1122313) (lf 1122313)) (lf 12483674284) (lf 6376005711) (lf 136904835899561)) (node (node (lf 12013723795) (lf 3506553) (lf 12013723795) (lf 12013723795)) (lf 132504104607889) (lf 14832672917) (lf 13577312605488510992464)) (node (node (lf 981871590655615122) (lf 109961766567966) (lf 981871590655615122) (lf 981871590655615122)) (lf 7084401006900703232156) (lf 1826911) (lf 2039929)) (node (node (lf 123705863954577) (lf 126458870415456) (lf 123705863954577) (lf 123705863954577)) (lf 12027736550504854511622) (lf 59930162274341) (lf 141304224555201))) (node (node (node (lf 92919001325701) (lf 3293521) (lf 92919001325701) (lf 92919001325701)) (lf 15906349229) (lf 16040714383) (lf 62129722466349)) (node (node (lf 86321931657349) (lf 3506559) (lf 86321931657349) (lf 86321931657349)) (lf 4362510361) (lf 999917328870719638) (lf 9445818464107210014896)) (node (node (lf 121508719730837) (lf 131952670539816) (lf 121508719730837) (lf 121508719730837)) (lf 140200551768223) (lf 69825364353055) (lf 17114816731)) (node (node (lf 55528894308389) (lf 139654083887216) (lf 55528894308389) (lf 55528894308389)) (lf 1646665) (lf 61029942616103) (lf 3449251)))) (node (node (node (node (lf 9463472261) (lf 3195179) (lf 9463472261) (lf 9463472261)) (lf 96218610196615) (lf 1044949476249747592) (lf 62129454243881)) (node (node (lf 9961593105863934074886) (lf 3375461) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 16040452239) (lf 114912858284177) (lf 69826572574799)) (node (node (lf 118208171548823) (lf 98966247473176) (lf 118208171548823) (lf 118208171548823)) (lf 68723839311931) (lf 16846151899) (lf 2023635)) (node (node (lf 8191210140627843072142) (lf 2031736) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 1153027620231151776) (lf 9371954918371161129118) (lf 14093884496544902529086))) (node (node (node (lf 2617434119) (lf 3350935) (lf 2617434119) (lf 2617434119)) (lf 128104984289445) (lf 14027432133) (lf 128108608659657)) (node (node (lf 7674566190327676371080) (lf 3375473) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 106114751783057) (lf 8855446076609906966672) (lf 140203773255855)) (node (node (lf 84122707067016) (lf 109961632350236) (lf 84122707067016) (lf 84122707067016)) (lf 139100906021045) (lf 16980353243) (lf 8523817079)) (node (node (lf 53330676293661) (lf 131954818023496) (lf 53330676293661) (lf 53330676293661)) (lf 15369543813) (lf 123709890896033) (lf 141304359002305))) (node (node (node (lf 40133852209157) (lf 3490121) (lf 40133852209157) (lf 40133852209157)) (lf 7315267629) (lf 5302181903) (lf 132506789159081)) (node (node (lf 15944596496403) (lf 3375485) (lf 15944596496403) (lf 15944596496403)) (lf 3557187603) (lf 120960373522580) (lf 13577312604388730732592)) (node (node (lf 1286173) (lf 126454441230366) (lf 1286173) (lf 1286173)) (lf 69823350956091) (lf 53332690001999) (lf 17181909238)) (node (node (lf 123705863938201) (lf 139653010145376) (lf 123705863938201) (lf 123705863938201)) (lf 127008023060679) (lf 107598678076771388835266596) (lf 141303419248833))) (node (node (node (lf 110511187435657) (lf 3473751) (lf 110511187435657) (lf 110511187435657)) (lf 3288719399) (lf 62127843434569) (lf 13429788193594314162220)) (node (node (lf 10268876933) (lf 86871082516496) (lf 10268876933) (lf 10268876933)) (lf 8120606745) (lf 9076798001593970114710) (lf 9445818463007429755056)) (node (node (lf 8117414155484147122316) (lf 105565196386356) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 4362592317) (lf 123710025162959) (lf 14020088513050675347548)) (node (lf 95119098552453) (lf 48933703852101) (lf 108203214782563847118569510) (lf 3178773)))) (node (node (node (node (lf 10000375941) (lf 3391789) (lf 10000375941) (lf 10000375941)) (lf 95668787273862) (lf 1794253) (lf 66528037642341)) (node (node (lf 113810124972175) (lf 3506533) (lf 113810124972175) (lf 113810124972175)) (lf 62125695688721) (lf 123709085556937) (lf 13503521126143398363182)) (node (node (lf 711652314142883974) (lf 117657945423896) (lf 711652314142883974) (lf 711652314142883974)) (lf 68723839311925) (lf 68725987057755) (lf 2056371)) (node (node (lf 35736342749213) (lf 117660629778496) (lf 35736342749213) (lf 35736342749213)) (lf 1613893) (lf 53332690051153) (lf 115457101795695841518534718))) (node (node (node (lf 11208302727) (lf 3506497) (lf 11208302727) (lf 11208302727)) (lf 8560081976655523119240) (lf 14832738501) (lf 132506789404841)) (node (node (lf 7674638256168252833928) (lf 3482023) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 97318390276241) (lf 6107619411) (lf 1144045712428351662)) (node (node (lf 50029859676187) (lf 126454307012636) (lf 50029859676187) (lf 50029859676187)) (lf 139101174472885) (lf 15101304989) (lf 8523800663)) (node (node (lf 53330676293649) (lf 123159664394326) (lf 53330676293649) (lf 53330676293649)) (lf 56630151028807) (lf 1153045214564941984) (lf 141304358904033))) (node (node (node (lf 84122371432583) (lf 3260747) (lf 84122371432583) (lf 84122371432583)) (lf 11879686309) (lf 14966989007) (lf 9150634525732254580904)) (node (node (lf 29139004465157) (lf 3473789) (lf 29139004465157) (lf 29139004465157)) (lf 3557072917) (lf 103366625961301253300994070) (lf 132507192074417)) (node (node (lf 51131384569877) (lf 139648580960286) (lf 51131384569877) (lf 51131384569877)) (lf 69823216607263) (lf 53332689936415) (lf 8523849851)) (node (node (lf 123705863905425) (lf 138553766936676) (lf 123705863905425) (lf 123705863905425)) (lf 118211393151111) (lf 128108474179749) (lf 9482761497348356702400))) (node (node (node (lf 7379382255801213173892) (lf 3440987) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 7449468967) (lf 62127843418185) (lf 139104396091597)) (node (node (lf 12147990677) (lf 109960827043856) (lf 12147990677) (lf 12147990677)) (lf 8120508441) (lf 66526426882121) (lf 1007735)) (node (node (lf 86441664369572614550798358) (lf 126455917625396) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 11806208975238779502624) (lf 123710025097375) (lf 114852565098911132447113276)) (node (lf 125905424130181) (lf 99135754527523827993837576) (lf 9076870068535266394278) (lf 3162395))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13724fbc2fb12c1 0x26824fcc3c109f2 0x263a4fdc99f09f6 0x26524fec98d09f6) (w 0x28064c989ff8c26 0x17c501c06b0015 0x8041a382ea940b 0x7ec175420181f6)) (q (w 0x1d7c3cc4a0781f6 0x99c13481709413 0xd941b4824e9417 0x1c0c384879886cb) (w 0x19c038800a941b 0x28463e185c4941f 0x22e4509c8db1131 0x139438184de942b))) (q (q (w 0x1396221809089bf 0x285e2ad84fd09bd 0x13b250cc33d05c9 0x21c250dc74b0b12) (w 0x137c4278a1d91ce 0xf0430e83ff143f 0x288e46d88d89443 0x289e3bb8a259116)) (q (w 0x19c42928a298b4e 0x28b634887969457 0x108c04a809b0171 0x1c5c38e87a48137) (w 0x28c601383b8945f 0x1e2426884d30cf2 0x532519c4c50ed6 0x108a0b2c165018e)))) (q (q (q (w 0x134a51ac57f0aea 0x1e2251bc7890e3a 0x1d2c2784a398ed2 0x2a51ec1171477) (w 0x239251fc0e501ea 0x290e46b8a4191ce 0x1cfc2b6877b0f32 0x4540054a458ebe)) (q (w 0x1c5c27a4a478222 0x15dc1e884ef89de 0x29261d784d489eb 0x288c45c4a4b8202) (w 0x293e3678777149b 0x28e250bc109142d 0x19e44be4a518f62 0x26824c2c981130a))) (q (q (w 0x1e22529c7c90f8e 0x294c3ab8a558e26 0x29660e5813894af 0xd8e1b18367049d) (w 0x17c252dc1c90271 0x239c4624a5d8b8e 0x1edc3c64a5f91ca 0x3e42694a618ed2)) (q (w 0x299646d883a94c7 0x299e3de87b11355 0x299c4fa87c91359 0x29ae46a885a94d3) (w 0x29b60f081c912a5 0xdac0c84a6f8272 0x29ce3b4878c94e3 0x222253ac33f14c1))))) (q (q (q (q (w 0x29e64728a7791ce 0x1d143ac4a7b8b56 0x16fa320c64114fb 0x1ec43a94a7f8f86) (w 0x29be53789a09503 0x29bc0f081cb1299 0xf640264a6f8272 0x27cc3db89a89507)) (q (w 0x21da542ca6913e2 0x1d6a543c8a9117e 0x265c4c58a898cb2 0x19442f14a8b92c2) (w 0x29de53b8870951b 0xf5c3014a8f89ba 0x224644988909523 0x2a564778a938b52))) (q (q (w 0x1e5254bc3d709e5 0x2a6e26e8a998e12 0x1342538c1c914e1 0x1da43c54a9d8752) (w 0x2a861ec84ee953f 0x29ca551c8e71071 0x7544974aa58f6a 0x2aa647388d6954f)) (q (w 0x24c2555c6530eb5 0xaf41274aad81f2 0x2ac61d484d8955f 0x64a559c2cb0739) (w 0x11243c74ab58382 0x2ae625485c4956f 0x22da55dc0f912f1 0x2afe4518abd91ce)))) (q (q (q (w 0x260a560c0f912e9 0x19e43c84ac381f2 0x2b1e07c8136958b 0x2182564c0f9130d) (w 0x91c20d881b110e 0xd0c356824e9597 0x1d1c3ab4acd8666 0x2b4616d82e4959f)) (q (w 0x3b40054ad381da 0x115c22c8a9a95ab 0x2a6e32c875888af 0x2a56bc2cb0729) (w 0xcfc3c64ad987b2 0x7241b5839a95b7 0x91c3f5881c95bb 0x2b7e26184d2903b))) (q (q (w 0xe52570c04b0481 0x2b8e19f81f506ca 0x27ca572c34b0f19 0x1db41274ae78e7e) (w 0x28f62c68a3c95d3 0x134a556c0f31559 0x10dc20b4aeb8a96 0x97c1274aed882a)) (q (w 0x209e46d882695df 0xea42a480eb09b1 0x249c30f892295e3 0x2a8e55188e495e7) (w 0x25da540c7431501 0x232257ac97b03c2 0x14c42114af79196 0x228a57dc53b15f3)))))) (q (q (q (q (q (w 0x1d943cc4afd91ce 0xf64107804c95ff 0x2c0e33c86ee9603 0x1d5a582c81b048d) (w 0x16042e14b078e86 0x2af44724b098396 0xc241468372957b 0x2c3655e87969617)) (q (w 0x2c3e322821b0485 0x108a2a2c54515c9 0x2c4e2878b11887e 0x2c562e185c508ca) (w 0x52626681490a35 0x2c5e15e81f50489 0x2c6634082c10ded 0x239458dca0d09c1))) (q (q (w 0x16ac44487f310e2 0x44c00547f389f6 0x90a58fc119163b 0x49412780470562) (w 0x33e58b80cf05b2 0x2c5e0ea80f10275 0x90a3f9c5590fe5 0xe72590c6570596)) (q (w 0x2372591c1d5068a 0x40456a4b259196 0x17ee2fd8a7c95ab 0x1c9a53ec5290ef5) (w 0x15245584b278a22 0x2cae0da85a89653 0x1352596c0770271 0x130c2784b2f876e)))) (q (q (q (w 0x135458984d29663 0xa3414283929627 0x299653288d89667 0x164259ac0ef0275) (w 0xeb42f345918a32 0x1dce3b98726966f 0x22c259cc1ab1225 0x29ae34f841b14d6)) (q (w 0x23ac59dc8cb10e9 0x232c4294b3d89ba 0x10045a0c88d167f 0x1e925a2c5ab1687) (w 0x214c2004b478ed2 0x1fbe446805b0fde 0x2d261ae835f048d 0x178c2f3826b0d15))) (q (q (w 0x2d361a4824e9697 0xbac392878509ad 0x147426b4b4f85ce 0x2d3619b8b4c96a3) (w 0x1dea513ca270b45 0x1dea3f6c7ed11b2 0x2d562d68b53944a 0x21725abc8d70ef1)) (q (w 0x1c1c2e94b599186 0x1cfc2ac84dc96b7 0x2d7e34185e296bb 0xce619c834d049d) (w 0x16ac1a6ca790f31 0x1fa25b0c35b0ac2 0xc941bf47e98fd6 0x23bc44885a28fd7))))) (q (q (q (q (w 0x2d961cf85e296c7 0x2b425b3c89310f1 0x1d743cc40e981d2 0x1d7c3bd4b6986aa) (w 0x2db651285ac96d7 0x2dbe0f786290ba9 0x2652547ca8f0b4d 0x16b25b8c9910cca)) (q (w 0x2d4c2d34b738912 0x1bd413286ec96eb 0x2de653b85a696ef 0x2dee3768b770d19) (w 0x215a5bec771049d 0x1fc43fe48579126 0xe6c1a083628ffb 0x16aa5bfc1c5073a))) (q (q (w 0x1d143aa4b81891e 0x1f943f180029707 0xa3414283948fc7 0x1bd421d868c8fcb) (w 0x13243b94b858dde 0x2e1e21787768ee7 0x93a5c4c2db0015 0x18bc2004b8b8432)) (q (w 0x20b25c6c05d0912 0x12241fc47f18fe2 0x206640c8246905b 0x17425c7c7090eed) (w 0x217420d4b918e0e 0x2e4e197824e90bb 0xd1e1a38335049d 0x223c45ec8bf1179)))) (q (q (q (w 0x2e5e2d686d7172b 0x27b25cccb4107f1 0x27ba5cdc7b10f72 0x2e6e5cd89f50f8a) (w 0x1dbc2c381470a35 0x2e765098850828f 0x25d25cfc26705c9 0x21525d0c98905de)) (q (w 0x1fee3fd8855917e 0x2e8e244848f11fd 0x2e964c482f912c1 0x24d25d3c6850bc9) (w 0x1e625d4c1bd0362 0x6c42d34bab8e16 0x2ebe2c387ae975b 0x2ec62ac8b7916b9))) (q (q (w 0x252a5d9c7690f4d 0x1f245d24bb58212 0x2ee600e800a976f 0x2a5ddc3b70bcd) (w 0x50c0ba4bbd8052 0x1ffe46987fe977f 0x2f0626f8a770b55 0x25ca5e1c3b709b1)) (q (w 0x12c24b3c9670ab2 0x74c05a80bd011a 0x2f1e03a80bc978b 0x2dd25e4c7c50de9) (w 0x2f2e39883290342 0x1de25e6c6650eed 0x168a5e7c66d064e 0x1ec09d4bd194ee))))))) (q (q (q (q (q (q (w 0x2f56155837e97a7 0x13725ebc3291269 0xcec5c94bd98e12 0x2f1e1668bc69727) (w 0x2f6e3ca8abd0da1 0x225a5eec4c309a9 0xd6c3cc4bdf91ce 0x10ec3774be18ada)) (q (w 0x2dc43694be38dea 0x104419f84731332 0x94014801b05ca 0x1de25f2c9950416) (w 0x26643af8b710e5e 0x2f9e4c88315067e 0xe741ca81d106e5 0x2fa612f82490496))) (q (q (w 0x22ec5f382e317ca 0x82a5f5c99b11ba 0x2fa6172802517d2 0x99c5f38a4d17c9) (w 0x174a5f2c99b17d2 0xcfc4cc8b710e5e 0x17cc1148be505c6 0x2fac465889b114e)) (q (w 0x26544cd85c70d22 0x1c6439a87431322 0x1d5c304864d0ca6 0x2e944c987d50eb6) (w 0x2f96179822512ea 0x1d5a586cb0d0da1 0x15b426f4beb8faa 0x17c25f6c5010782)))) (q (q (q (w 0x2fc62718bef8e1a 0x265445d86910da9 0x108c42984991196 0x11cc29d85310802) (w 0x153c0e885c30b7e 0x1f545f684df1296 0x2e4a5f9c3c10a02 0x2fd61cd8397056e)) (q (w 0x1e5c47d835503c6 0x2fde3af8691091a 0x26445fcc6470eb5 0x11c25fdc7d50b8e) (w 0x4840218423146a 0x31456a853b0a62 0x1d5c38b84d509a2 0x26545fd85f10d1e))) (q (q (w 0x136c3ea812717ee 0xe7c4c583c10e82 0x1c5c2684bf788e6 0xb8a5fdc53d0eae) (w 0x1c4c38c878b0bba 0x26625fec75b0eae 0x10041cf8bf717f6 0x213c47588ab07fe)) (q (w 0x21e447388cb1126 0x1f545f9887110ea 0x262c1e08501020a 0x21e4583899a90f3) (w 0x97c17148798faa 0x2fce132878b0e3e 0xe5c5f4820306c5 0x12342004bf785c6))))) (q (q (q (q (w 0x54c0768b1297ff 0x65c0c8857f0aea 0x2c4e1b3839b0512 0x13543fc80d50251) (w 0x2884438839f11ce 0x4240cd856d17da 0x2c4a0cdc50100ba 0x24cc0cd894b03a2)) (q (w 0x21c619e8b93065e 0x66c4a581d117ed 0x21c417280ff1266 0x1c5c38c87431336) (w 0x2b3c4c6887917d6 0x262c3ea861d00ba 0x2f944ba8ba51326 0x1e52438c2f3044a))) (q (q (w 0x4fc56548798d22 0x2f7c472413d827a 0x2f7e55e86d49627 0x21c44cb4be58f2a) (w 0x232c475487185fe 0x18ec3e887549803 0x2fac5d24c038e8a 0x301e0458178980b)) (q (w 0x301611287451809 0xb42604c6b3049d 0xe6c1cb828b04c2 0x30363ea8ace9817) (w 0x226a607cba5131a 0x15dc2764c11964a 0x21c460289969827 0x15c4276487185fe)))) (q (q (q (w 0x130c2794c058992 0xe7412f82ea982b 0x3066263800a982f 0xcc61988341049d) (w 0x1de4554caa91145 0x306e2e386650be6 0x306a60ec64d0eb1 0x82c1714c1b8e5e)) (q (w 0x1d5a60fc24b05b2 0x1f545834c218e8a 0x4a2611c9971336 0x308a3fdc4010ff6) (w 0x2fa41714c2385fe 0x264c38b819a97d3 0x1f543ad4c258e8a 0x24cc0cd894a984f))) (q (q (w 0x11742e181db03a2 0x1f541f783e508ca 0x1d144c9871709b6 0x2f9c55485f08337) (w 0x26445f486910b8e 0x262c329864d132a 0x1c643a289930336 0x1cfc3ea83bb044a)) (q (w 0x1d5c3c98c270c12 0x265c4ba8c0f0faa 0x66e17f82f3044a 0x2b2a554c1eb05d5) (w 0x30625f3c69b0d3a 0xeb417384d5040e 0x1c342fa4c2995aa 0x21c40cd8c229857)))))) (q (q (q (q (q (w 0x21c646588ba8337 0x2e9245dc8a70da2 0x139a0cdc2250336 0x308e1e085f10e1a) (w 0x22ee33288bb0be5 0x306a616c03f0271 0x22ea60dc75f0d22 0xb9a45dc5c70d22)) (q (w 0x30be07a813b0036 0x4d2618c1cb148e 0x28543684c3381f2 0xe6a61bc5d3186b) (w 0x1c1c2f84c398572 0xd8c19d8bf69877 0x3e41734bf783a2 0x30fe24f85c4987b))) (q (q (w 0x4fc2864c418a82 0x3116465889a9887 0x7b43bf8c110ba5 0x2fa20f6c72f0ce6) (w 0xb9a623c33f17fa 0x30da624c4d50bbe 0x22ec39786650452 0x1712114c6910b8e)) (q (w 0x22e436984730a7a 0x2654348889911b6 0x2fa2369c1e11336 0x1b4c2e94c37867e) (w 0x30dc4ba81ef0b8e 0x295a369c991044a 0x16741a186890a7a 0x312c331878a9897)))) (q (q (q (w 0x310438986d31897 0x1f5438c874303c2 0x266461b89750e66 0x194c4c889950452) (w 0x26341e0898b0c9a 0x18243ea82251336 0x1c640cd8919184e 0x1b4e3a387430e6a)) (q (w 0x1ccc4cc8c3712e9 0xb9a61bc5cd0e5e 0x2fa419d820b1582 0x1f541128975185e) (w 0x2f9a626c5cd03c2 0x19c438782d51886 0x20a42f8877f05c2 0x22fc45288dd10fe))) (q (q (w 0x226c44e88db1196 0xb563af85c71132 0x58443d88e71001 0x1c3e25f813f1886) (w 0x206c4758b490f3d 0x218445388871196 0x1c3c5f3841b0be2 0xd4c47d8303033a)) (q (w 0x11ac37982c5059e 0x108c22584990b86 0xe7c268853b0a62 0x174c2ea86630ce2) (w 0xb742e381ed05aa 0xc543af877503de 0x28c2400c56d02ae 0x171426884d30946))))) (q (q (q (q (w 0x741dc481b8e2e 0x21ee38b813b09aa 0x14740b788011265 0x12642e18a351296) (w 0x35429d85310846 0x200660088a682df 0x19c45f385f10f3e 0x67416a870f0ba6)) (q (w 0xdcc47d81ed0606 0xd5414382cf0652 0x14fc1cb839d1266 0x252c43d80d502de) (w 0x12642e1854f146a 0x147429d85310846 0x8a44ca86531036 0x1c5c0f086090ebe))) (q (q (w 0x30dc2e385cd1336 0x31340f782250faa 0x1cd43a18747131a 0x14f440d41ed8e32) (w 0x174a114c5cd0ca6 0x228c47388971896 0x19743488c410be2 0x7b44cc8229132a)) (q (w 0x171c61b8c4d03de 0x18243ea82250b9a 0x66c48c81e1184e 0x1b4c39a87190e26) (w 0x7b63a1899b1312 0xb56239854f0b85 0x1c5c4ba8ac11891 0xb543ca43038e32)))) (q (q (q (w 0x1d7c45c88e90daa 0xca429f893285ab 0xb5446d88d90ef6 0x26643af83030e62) (w 0x18243ea851d0a7a 0x2654348873503c2 0xb563a1899b0c8e 0x2fea181c75f17c9)) (q (w 0xc0c4cc8a570bb6 0x16fc2e2854f08e6 0x191c4ca869105aa 0x16744cd81ed1322) (w 0x78461386090faa 0x1d0c39a819b1232 0x1f5462341ed9312 0xd8a16ac7430e32))) (q (q (w 0xc0e1cb839d058a 0x170a369c8bf1151 0x15ec2e1470f8932 0x12642bb85c28f3f) (w 0x15c429a85be90f7 0x22660388b348a6b 0x26243ea81ed0ead 0x226e332877883db)) (q (w 0x181a0f6c1ed1325 0x2faa454c68f0776 0x22fc44e48d98e8a 0x4e400c8134913b) (w 0x28c600e84d4917f 0x1d6252bc0f70276 0xb9231ac7450c6a 0x3945024b4981f2)))))))) (q (q (q (q (q (q (q (w 0x2f960ef8139026a 0x7b60f688d91311 0x100c36b887110a5 0xe6a429c05b091a) (w 0xcec5c98363050a 0xe74161836291b3 0x27414c4c01872e 0x2e4c46c8363056e)) (q (w 0xe7246ccc010676 0xda41b28b930586 0x310e0f18c3797ea 0x2322623c71f05c9) (w 0x1d443bd8b25964a 0x312e394875f1893 0x137c626ca1d1189 0x313e27f83c10ea2))) (q (q (w 0x134c26c80d11779 0x297e52f875098a3 0x31363a88c4d09c1 0x314e3e7853d0f19) (w 0x1e4262ac1450625 0x297c5044c578a7a 0x6c1754c598e6e 0x66c48c4c5b8032)) (q (w 0x30b60238c2c8337 0x3176318861b1369 0x1c9416d8bb909a9 0x25405d808098bf) (w 0x82c29d85b51852 0x317c1738c2f18a2 0x11c10f4c298276 0x19e43c54c61851a)))) (q (q (q (w 0x15163e7854498c7 0x180a577c28715dd 0xcec60b4c658082 0xbac16c8aee982f) (w 0x2662633c39d05ca 0x3e426a4c69867e 0xb4424d80b698d7 0x108c04a80430cf2)) (q (w 0x9940968a3f0416 0xb8c2a08533050e 0x1e2c1ce839718ce 0x1f3c19f85450f1a) (w 0x2f94168454583c2 0x307c2a2878b0cf2 0x2fcc12782d90622 0x319c1ce80f5050e))) (q (q (w 0x7844cc833f072e 0x1f3c4cc4311844a 0x293436b43118622 0x316c5c445458eee) (w 0x177c6354b8985ca 0x2c5c01e8b8898db 0x265a637c33d01e2 0x4ea638c37503da)) (q (w 0x784639c2dd1582 0xb9c617820a98eb 0x4b419d8c7798be 0x4b45c44c79807a) (w 0x13fc4c54c7b807a 0x135462583ad18fb 0x31444c680d10a3a 0x30bc1738b1f0016))))) (q (q (q (q (w 0x31ec18a8c7918be 0x4b639b812d007a 0x4b463ccac10269 0x26544cd862d18ea) (w 0x8943eb87c318e2 0xb8a63dc1e105ba 0x12342014c7f8e46 0x320e39182e69903)) (q (w 0x1a32642c4c318d5 0x1bcc2e28c87888a 0x12bc25480809913 0xae41cd82951912) (w 0x322e14587a69913 0x30ba646c2db05cd 0x12a437a4c8f98be 0x112404a4c918c92))) (q (q (w 0x20425780bb0de6 0xe6c14982951922 0x1fa400144af8572 0x58c041813c8fd3) (w 0x13ba041c19d02c2 0xa5437941618ae2 0x1512649c2b90736 0xf463b45458ebe)) (q (w 0x8945608135182e 0x31de63a81e105ba 0x310c04083ad18d5 0x2654316812d1336) (w 0x2c5c980d1095e 0xf46378c8f1712 0x7841128135182e 0xe5a621cc7718ea)))) (q (q (q (w 0x323e18a8c7786aa 0x310e16e8ac11885 0xc461888c7b18e2 0x31c6316862713b5) (w 0x321263dc8b90d9d 0xf4089800b003a 0x12bc6444c958276 0x2e4c1b18125000e)) (q (w 0xf419d833d067e 0x4ec1ce839b192a 0xaa448544af83c2 0x108c24d80ba9913) (w 0x314429d8531012a 0xa4c61782e71216 0x27ac5c98c5f0552 0xe7419d833d0736))) (q (q (w 0x78409d803d0536 0x32562ef820a98a3 0x1c6426a8c2f05ce 0x31443ad87570e2e) (w 0x7841ce833b044a 0xa6c11284af0536 0x3222257c0f90622 0x30ca628c9eb17ca)) (q (w 0x17da257c1e1095e 0x10fc57c4c338782 0x30a426a84d30142 0x2e24068833b1726) (w 0x31bc09d803d140a 0xaa44858ac303c2 0x1f543eb89eb18a2 0xa6c16e8225095e)))))) (q (q (q (q (q (w 0x2740cb44af8622 0xe746218c68940b 0x2f9447d4ac383c2 0x26544cd812d0552) (w 0x1f5c3e18c751332 0x7841128ac30f9e 0xc4411684af0536 0xc4639f8be0825b)) (q (w 0xd42257c35b1489 0x7ac1734a45849a 0x2e2610382e69587 0x1a441bf8aa30f39) (w 0x30a62e385f29547 0x265c621c2fb1311 0xb9a634c12d18a3 0x21c44644b9f973e))) (q (q (w 0x23262bc8a3a90e3 0x31be00380050249 0xb9c5cf8c6d0415 0x8946188c6f1582) (w 0x1c5c567875b05ba 0x31b663487570e32 0x265263ac12d1311 0x191c2b6835b1546)) (q (w 0x6c18a820b1296 0xb945cf81990396 0x322609a813705ce 0x325e2b6835b1545) (w 0x23ec1528ac11911 0x26344cd899317ca 0x1d0c3a28c6d18ea 0x2b3c3ab87190e6a)))) (q (q (q (w 0xb741128c690eb6 0x2f9634886d0854b 0x1eba554c3151551 0xbec4cb4c698d1e) (w 0x1dc611898a98db 0x4ec47d86910c2e 0x18d40cc81a71326 0x2e7c18a820b06fe)) (q (w 0xa9c11282e705ca 0x2b041ad856d0e7e 0x232c41c8875114e 0xc4447288eb11ce) (w 0xb74618894b18de 0x26643af87d1132a 0x1eec63a899b0f8e 0x414152812d18a2))) (q (q (w 0x317c09d487589b6 0x136c0028c6f0396 0x24cc41c87ea9847 0x23940cc81d711ce) (w 0xf41ad83110276 0x308c523800b1296 0x266c3e389990ebe 0x1f444ca82a70f76)) (q (w 0x31d4152812d18a2 0xb74560887505b6 0x1de4532837e8fd7 0x2dc40cc83150e5e) (w 0x2e2461782e51322 0x23962dc813a90eb 0x21d43928c5f14c6 0x2c7c51f894b06b6))))) (q (q (q (q (w 0x1fac4c68119022e 0x266c3e389990ebe 0x1f444ca82a70f76 0x31d4152812d18a2) (w 0x210642188408fd7 0xc9443ac8f106fe 0x252c499835b0622 0x1d7c0cc81cb03ae)) (q (w 0x2cc251fc2dd18f2 0x26343a38c790b66 0x265415387eb147e 0x1f4463a899b1332) (w 0xa9462887bb0f8e 0x1b5a096c12d05ba 0x171c2fa42a5891a 0x1e3a51fc3c10fd7))) (q (q (w 0x28fa532c6630eba 0xbfc48c4a3f8e82 0x2df43d34b89825a 0x30c61d6820a9847) (w 0x26e262fc2e709aa 0xaa447f4c758a02 0x19944ac4c89936e 0x326e5d2891a9933)) (q (w 0x48609180090241 0x48e0e883630735 0x194c4c88c1b1329 0x252c612898b0c9a) (w 0xcf419d89330246 0x266c39a87d5062a 0xb544cc87451326 0xb561128743184e)))) (q (q (q (w 0x252c4998c251911 0x76c0f186470c9a 0xe541ce8be917ee 0x1d0c4cd8c2705aa) (w 0x24646078beb0e32 0x2e2464d89970faa 0x66c14d822d0456 0x1e720cdc12d044a)) (q (w 0xf0434885f71002 0x232c45342d58e7e 0x2fa617c89189713 0x134a096c12d0336) (w 0xa2c5be419b8a7a 0xd0c199824e97d7 0x303e3948c5897ef 0x3096124824d06a5))) (q (q (w 0x295a62cc5c90bf9 0xf0426e4a578e2e 0x201e42188069913 0x25d464ec2f5132d) (w 0x2f42368afa993f 0x1dc25585c50b86 0x328609689748957 0x266c4cc816f09a9)) (q (w 0x1d0c114881b073e 0x225c3ab8b6f0e2e 0xf0451f88a311ce 0x171c329898b0e82) (w 0x26443998c031326 0x26243ea875b0c8e 0x5be0968c9f05da 0x5bc114cacf1319))))))) (q (q (q (q (q (q (w 0xa6c1ce822b045a 0x26243ea81e103da 0x5be0968c9f05da 0x14f45fd85db0f11) (w 0x26643af87969037 0x229c46588eb1036 0x197434883c10bee 0x1d0c3a2899b1326)) (q (w 0x1d5c4c587130e6a 0x8ac11682250956 0xa6c1cd83550eb6 0x23ec4c487d503c2) (w 0x7b40b789950552 0x32840968c9f05da 0xbb44c487d50452 0x4b60968c9f1942))) (q (q (w 0x5be48b82ff1305 0x5bc17a82f31251 0x7b6179891882df 0x2b9a096c12d1942) (w 0x1d7c5f0422b8e76 0x26641928932845b 0x1ea43568b7c8957 0xc9449f481b8f5a)) (q (w 0x2d6442348a393ce 0x18b44db48a78836 0xb141ce48cb8c62 0xdb43d44ae78676) (w 0xe5a5accb7d049e 0x1eb25b7c33f18ce 0x4923d5c7ab0e26 0x15b450447ad85b6)))) (q (q (q (w 0x84134820a97c3 0x139601184e497f7 0x1d62601c7470ea5 0x3c450c4c678e8e) (w 0x328638c82e49433 0x28fa587c069161d 0x1d044fc4a3f8c1e 0x328e39e8a2c93f3)) (q (w 0x2fb25c6c5071719 0x1cfc1164bed8212 0x2fce1a48bf2845b 0x2f82625c7371895) (w 0x7346004be18e7e 0x22ee30588ba9803 0x28aa60dc60b1835 0x15a422b4a2b8e5e))) (q (q (w 0x1fce39d87f288af 0x313a5e5c5291795 0xaa44294c4f8e82 0x325e3a08c9690a7) (w 0xb52551c73d1545 0x73446c42d58c2a 0x1f9e3f3800291b3 0x91a001c7e10005)) (q (w 0x205c12347e1902a 0x97640f825c848f 0x106a40ac8590835 0x217c20d481790b6) (w 0x2166430841a903f 0x10d220dc8630835 0x219c21a485b90ca 0x217e434845a886b))))) (q (q (q (q (w 0x143222dc86b08b5 0x21fc286486190fa 0x1c4646087108a1b 0x217a402c8e71009) (w 0x236c12e485f91ce 0x216e46d885a84bb 0x1c42430c8db10c1 0x224c21a471191b6)) (q (w 0x116e449845a886b 0x1f82401c8431005 0x234c40a47e191a6 0xe46a8002902b) (w 0x205a123c8d5048d 0x230c404481791aa 0x203e461880e9013 0x212a421c8c3108d))) (q (q (w 0x22cc40f48479186 0x212e443884c903f 0x1f9a426c88710dd 0x221c42c47e7910e) (w 0x20d641b883490b3 0x202a3fac8370fe9 0x20dc409480b906e 0x20be41b882e9027)) (q (w 0x306a41bc73d1175 0x107c51948638e7a 0x115e39f845690cb 0x313a433c1ab16c1) (w 0x18bc42948698c32 0x26e002809a90a7 0x21ae51786ab0845 0x21ac437c57d0845)))) (q (q (q (w 0x134c51b84c50cfe 0xebc005486b8a7a 0x14f426984d9098e 0x18c431389b290fb) (w 0x19241d6841890ff 0x6c10548878952 0x226a449c2e7173e 0x31bc09b489b8e5e)) (q (w 0x19ec25186ec9167 0x21be2b9886e9177 0x1a24460c26f0f19 0x1364220871d1187) (w 0x234e29e8a3709a6 0x1dc45cf835105c9 0x7f464648d58e3e 0x239e07b800a91b7))) (q (q (w 0x19941524a3381ce 0x195c20b42a58556 0x10bc5654b618952 0x306e2e985d504ae) (w 0xdc2627c2f112e9 0x1da45a387a9052a 0x13041e187e2991b 0x216a1e1c4e109be)) (q (w 0x14ac1d080850902 0x1a444bf44818ce2 0xd6c4cd485b9302 0x329e0fd82e6994b) (w 0x32a64c8861f1329 0x32ae30f862b1365 0x32b64c886251315 0x32be306861f13c5)))))) (q (q (q (q (q (w 0x277a461c8c30f11 0x16ea658c7290e56 0x32d62be8cb38932 0x25f265bcc1914c5) (w 0x230a65cc72b0e5a 0x1da465dc4d10882 0x1b5a65ec53d1472 0x18ac246875110e2)) (q (w 0x2fae1308bea997f 0x135a660c3690735 0x141c5b94cc3873e 0x331601282e296e7) (w 0x93c60fcc1f05b2 0xe741cb8bf3050e 0x2fec0bc4cc796de 0x1c1c3bb4cc985d6))) (q (q (w 0x1cbc5098a230ba6 0x333613586889997 0x1e341718ccf888a 0x334638987190f16) (w 0x1e443c6826515d1 0x334e3b487a895d3 0x82a663c33f198d 0xb8c172802504d6)) (q (w 0x33563c8878d0e3e 0x307e16c8c1f05c9 0x335e16182b7049d 0x2bfa66cc3550725) (w 0x120c20d4aff8aa6 0x1c742794cdb88f2 0x15562aa85a699bb 0x1e9262ac2d918a9)))) (q (q (q (w 0x34a66fc68f0a9e 0x23ea670c4cb0236 0x7644994ce399ae 0x29e42d34ce591f6) (w 0x18b431189dc99cf 0x33ae2a985a699d3 0x252a676c74b19a5 0x1a22677c99b06d6)) (q (w 0x160c2114cf1888a 0x33d63b6878c99e7 0x252675c52119d5 0xa41dc44438886) (w 0x33e61ea841099ef 0x286a67dc0ff09a5 0x14dc2114cfd87a2 0x2a7c3c6844519ff))) (q (q (w 0x151c54e4d018ed2 0x341608084d29a07 0x29963678a650f29 0x1b3a683c7b719a5) (w 0x1a442f84d098cc6 0x22c05a4d0b8b8e 0x120c2d64d0d8132 0x34461ae87989a1f)) (q (w 0x1742550c11d1541 0x1d7c44d4d138cca 0xcb6418832c9a2b 0x1dea418c58b09dd) (w 0x346618d8d178ec6 0x1eba68dc3af0831 0x9ec3cb4d1d8e96 0x1edc54f4d1f84f2))))) (q (q (q (q (w 0x348e34786f29a43 0x95c40a88ad0ced 0x1d341eb84ec8cef 0x34963d98b46915b) (w 0x19cc693c2550f01 0x109c5c887769a53 0x16344d64d2b8ce2 0xe42fa4d2d929a)) (q (w 0x9ec13b8c289a5f 0x34be01b8d2e9a63 0x1bd2699c4270749 0x171c2e84d358d4a) (w 0x26243e689949a6f 0x35c2974d399332 0x217440f87e31106 0x207e340836281af))) (q (q (w 0x220e174871f0f19 0x10c433b4d3b867e 0x34f621885d08cef 0x252a69fc4c309ad) (w 0x1ce43f54d418b1a 0x350e02e84008fd7 0x15742d584510f29 0x19cc12a87789a8b)) (q (w 0x35262618cfa9a8f 0x266a6a5cb910ef1 0x11d42004d419a82 0x19cc5ad8d469a9b) (w 0x353e340820a9a8f 0x1f7a693c2571a4d 0x35463d487af0d4a 0x2a5a69fc39f1a7d)))) (q (q (q (w 0x1ce46144d538986 0x355e0e281549aab 0x356626180ff09ad 0x23ea6adc1eb0bb1) (w 0x1e5a6aec995059e 0x10fc2a64d5f8ece 0x1a0454f4d6189aa 0x1ecc5394d638692)) (q (w 0x216445786749acb 0x22be45a869e8ceb 0x358a6b3c473082d 0x2d042014d698f66) (w 0x317a6b5c5ab1683 0x292c16d80ed173e 0x2d0e5a185ac98bf 0x1e6e3ce86ff0f35))) (q (q (w 0xd9440d479d9002 0x1c1c3bf481b8f82 0x95c12982550ba6 0x1dfe5118a130e5e) (w 0xb1415c83651845 0x1c742684c238f82 0xffe1d183fe9adb 0x17426b7c5470845)) (q (w 0x109c3bb8d719822 0x22b26b9c72f0ce2 0x1fd404b48ad8986 0xc541aa8394812f) (w 0x35d61eb84168feb 0x35de24a84a10845 0x134c26a843f0771 0x35ee00380ed1af3))))))))) (q (q (q (q (q (q (q (q (w 0x28226bec76d0f15 0x1a043c54ce799ce 0x47a6bfc24f169a 0x360627884ed0092) (w 0x15846c1c75f16e9 0x134c58884d49b0b 0x15742a988589623 0x15742a9885c9b0f)) (q (w 0x362e33286d69b13 0x2e4a6c6c45d0961 0x300446c8bf5052a 0xae412748d9839a) (w 0x358c1b242c5858a 0x363e38f82e69ac7 0x13ca6c8c7d3159d 0x2d042d14d9387c6))) (q (q (w 0x365619e82ea9683 0xe726cbca130ba1 0xf442114d99859e 0x36765ca85a89b37) (w 0x130c5254d9f8dae 0x368e3b087769b43 0x180c2fe8291043d 0x18c2568416843f)) (q (w 0x105c57684b69b4b 0x36a607684d49b4f 0x1aea662ccc505c9 0x33b45a38dab852a) (w 0x36b601e841099db 0x174c61482270da1 0x132c0054daf917a 0x169c53c87949b63)))) (q (q (q (w 0x36ce3af879494f3 0x28e26dac6ab16f5 0x2ea6dbc67f0a8e 0xd1c1724db9813a) (w 0x1ee43a94dbb81fe 0x353c1714dbd8e86 0x1c4c38c878b198a 0xe8433885d0998b)) (q (w 0x11041dc46718e5e 0xf2e01d83ca9b7f 0x3706228844d0be1 0x2ea6e1c8b10d41) (w 0x1bc26e2c0bd002e 0x157c2d54dc78d4a 0x37262c184ec8abf 0x1c0e38187091891))) (q (q (w 0x1bfc624caf70ea1 0x372e2d38b75111a 0x233a6e6c46707d1 0x37462d38dcf9122) (w 0x28a26e9c3ad09a9 0x375e0d88dd58a52 0x194c6ecc7d30eb5 0x377624585aa9bb7)) (q (w 0x2ec05e80170129 0x4e40338a32802f 0x3dc09d4ddf826a 0x44408a800b00e2) (w 0x124c2e14ddf9bbe 0x293a6f1c57f1bc3 0x2f6a6f2c6910ebe 0x2f6e39e86910ebe))))) (q (q (q (q (w 0xfb26f3c7c70ead 0x1eec5834de988d2 0x111c0b680949bd7 0x2dc05e8263003e) (w 0x5b623283ec803f 0x2c326f6c4cf0821 0x2a586c6650ebe 0x3d409d4def80ce)) (q (w 0x305c1b24df180e2 0x1f2c3c44c178f86 0x37d629e84d89be7 0x230a6fbc6790f11) (w 0x1c946354df98bb6 0x1d243528c229bf7 0x37fe02083e89bfb 0x108a632c03f18c9))) (q (q (w 0x1ef45834e018a76 0x381651285a89c07 0xc7c3328d710f01 0x29dc2704d718e66) (w 0xca46e54a778b4e 0x16aa703c72d0a52 0x123c704c7511b9e 0x25ac30f896e9c17)) (q (w 0xe5436e8d209c1b 0x1b765d986ad17ee 0x2f2e2b0875f1795 0x28243af87ed11d1) (w 0x1d42707c5290652 0x1edc5d94e119b9e 0x385631587509c27 0x385e31584891c11)))) (q (q (q (w 0x1d5a70cc06b0275 0x18ec3ac4e1b8f92 0x387e3e287569c3b 0xfa2710c48f0dad) (w 0x388e27984f108ca 0x280a712c7470996 0x4d409d8111022a 0x45409c4e27838e)) (q (w 0x38ae02f81c71c53 0x38b634983bf0be1 0x1584717c6910f35 0xa2c1684e3186b6) (w 0x2b9c1b283969c67 0x1ddc37f87509c6b 0x222c4468a2315ee 0x38e608c81389c6f))) (q (q (w 0x3252662ccc519a1 0x30443c04c958052 0x4d401e813a9c77 0x4ec1c782ea9c7b) (w 0x29da71fc01d0052 0x30c2720cb750e12 0x1f0456e4c31875e 0x2db65b687809c87)) (q (w 0xb9c722cb9f0415 0x3926342878e9c8f 0x115434c87671595 0x290426e879b0f32) (w 0x30ac4fc4e4b943a 0x19f410185e49857 0x393e315896e9c9b 0x16aa728c63b0ea9)))))) (q (q (q (q (q (w 0x1792729c1ab0ab6 0x28742704e558b92 0x396632387549caf 0x1cfc5044e5b8f72) (w 0x2b3c3c28ade9cbb 0x30c661884d89cbf 0x395a730c7c51cb1 0x16ac43388890e12)) (q (w 0x358c36e48678e7e 0x395e23986f28dbb 0x1d52731c7bd0ead 0x38da732c7430f7a) (w 0x399e332872f0c3e 0x2982731c74b1cc5 0x386a734c3450a96 0xd342d34e6b8e86))) (q (q (w 0x39b63e48ace869b 0x3352737c6e10729 0x42c3f44e71867e 0x115c42f4e73820e) (w 0x290450e8697077a 0x217e54385f088af 0x398243cc73d10f1 0x344a52ac67914aa)) (q (w 0x1b3a689c5c70e5e 0x2af63488879157a 0xcc2730c4c309a1 0xdac1cb87ab0516) (w 0x325273acb7f038a 0x335c1c94e77973e 0x1ef43d44e79839a 0x39f61d684d09cf7)))) (q (q (q (w 0xb9a640c0591901 0x2bf45f84c319862 0x11cc36a4bf1943a 0x213c2004e7f8b7a) (w 0x3a0e25486f69d03 0x174a5ffc05917fd 0x29da742c5c70c16 0x3a1e28f8551097e)) (q (w 0x134a744c5c90e4d 0x2cd2745c4d1004e 0x6c42d64b3580de 0xb9416d8bbc9d1b) (w 0x3a4626b8e8f85d6 0x1eaa749c0ff067a 0xa5c0cb4e958d5a 0x6a45c04e978f56))) (q (q (w 0x3a6e25485ba9d33 0x3a7607e83af09b1 0x17f274fc20705d1 0x3a863a486b107a6) (w 0x1e92751c1fd05d5 0x28f2752c7490d4a 0x11cc2de4a3d8986 0x15dc24985bc9d4f)) (q (w 0x3aae2be87aa9d53 0x4d2756c32516d5 0x1d342794eaf8392 0x3ace13582089d63) (w 0x2a5a75ac3450f21 0xd143c64a978e9a 0x1aac2c787aa9d6f 0x3aee2a5878e9d73))))) (q (q (q (q (w 0x1a143b483430f15 0x3afe1d685ea9d7b 0x13ca760c49b0b85 0x13c2761c4f108ca) (w 0x194c6de4ec58e8e 0x71c03a81309d8f 0x134c21f84d49d93 0x35866b084d29d97)) (q (w 0x3b12766c3dd1435 0x14fc2df4ecf8b12 0x3b4e40085f09da3 0x136276ac7d10eb5) (w 0x130c2764ed78a76 0x13b402484f09db3 0x3b7622086889db7 0x47476fc3df09dd))) (q (q (w 0x1d1c2618eda9dc3 0x3b9608e84f69dc7 0x1b3a773c04709e5 0xee250ac5d1142a) (w 0x1ea2774c6790cfe 0x1d0c6d5c7a51b56 0x3bb603282429dd7 0x1364392878505c9)) (q (w 0x340a777c0f918d6 0x6ec5c04ef18986 0x3bd60798aea9de7 0xd8c1c94ef78986) (w 0x3bee24a84189df3 0x3bf628e81990b4d 0x105277fc1a50b4d 0x1c7476d4f0187b6)))) (q (q (q (w 0x7842df4f038e26 0x15ec5504f058f9e 0x3c2616586f69e0f 0x3e4785c3ad09b1) (w 0xb6c26580d29e1b 0x134a069c11301ca 0xa341cd4f0f898e 0x19e46be428d847a)) (q (w 0x3b7e08c8ede9afb 0x179a788c4c71ba5 0x1f3c56d4f138b92 0x3c5e164839c9e2b) (w 0x3c662b9876f0a35 0x3c6e22f84610f55 0x10ec268871d0f11 0x7842e14f1d886e))) (q (q (w 0x3c860e5859a9e3f 0x3c8e155848d0da9 0x3b6a792c26f0d15 0x190c3ac4f278992) (w 0x3c7621c8f1c9e53 0x2a5a795c7430eb1 0x29ec3cd4a978996 0x224e03d88929e5b)) (q (w 0x2b7a797c7c51555 0x23405f4f3181e6 0x125437a44a7894e 0x3cd635786ee9e67) (w 0x105a79bc2250cbd 0x117c2084f3987a6 0x46427780671e77 0x2cbe07b8b2e9e7b))))))) (q (q (q (q (q (q (w 0x68479fc55b0b4d 0x3d0e1f484ec9e83 0x3b2c2a684210a1e 0xb9c3928a629e8b) (w 0x3d2607c8ade9e8f 0x13c27a5c3ad1cc1 0x3dc09b4f4d8992 0x1c842f14f4f80e2)) (q (w 0x3d4e07288da9ea3 0x1c842f38eb30bc5 0x3d5625484189d67 0x4e2788c0e71e21) (w 0x9fc3504f5780ce 0x3d6e3d887569eb3 0x10627aec7c50ea9 0x14f42684f5f80f6))) (q (q (w 0x14f43da8a389ec3 0x3e456185d49ec7 0x7401381369587 0x3d9e20f85969ecb) (w 0x4da31dc63b1eb9 0x12646da48939126 0x31526dac7bf083a 0xf8c6d84c5586da)) (q (w 0x36c63a684ef09e2 0xb8a35ec28b0d79 0x2aba7b4c1fd05b2 0xad41214aaf8562) (w 0x1041f64f6b8432 0x3db6207841908ce 0x354a7b7c7490bf9 0xa41044d538e9a)))) (q (q (q (w 0x3dc62f285e304ce 0x8527b9c34b1269 0x3dd62f885f504fe 0x2462716c6151c59) (w 0x6f459c4f7785de 0x3de618781529673 0x3dee249849f0845 0x3df630c862b13c5)) (q (w 0x9bc7bfc309049d 0x169a7c0c78d0f12 0x13246e44f8389f6 0x3de40c94dc98e96) (w 0x1c5c07384d48327 0x1d7c1948a7c9ef3 0x122c0d485aa94fb 0x2a7629d8a9c9f0b))) (q (q (w 0x3e1e14b846f0d75 0xf0451f8a8709bd 0x14a41928b749f13 0x3e362448b429f17) (w 0x1382653c101194d 0x14f47a44a999532 0x3e4639282e69f1f 0x1e2a7c9c1fd0336)) (q (w 0x1d6a7cac5410d12 0x7241cb4f978c9e 0x3e6e2618dd29f33 0x3ca27cec42f07f1) (w 0x1e742f94f298e8a 0x1a3c2a787aa8f3b 0x3e863278c669f3f 0x30f27d1c1e10735))))) (q (q (q (q (w 0x1e527d2c7590e32 0x2b1a7d3c75f0ab2 0x2f4a563c07b020a 0x131c62f4fa981f2) (w 0x1f043528b8498bf 0x3eb60e48ef89f57 0x30e27d7c32f1ed1 0x38d45738b9306ca)) (q (w 0x38d60d28f3e9873 0x180a799c6ab1e65 0x178a79fc21b07b6 0x1d1470e4fb18876) (w 0x112413886889c3b 0x3ed63e3875a9f67 0x14ba7dbc45f0b89 0x9943444fb98852))) (q (q (w 0x39463dc8e509f77 0x4ea7dec1dd0739 0x44c54b4fbf80de 0x3f06261819a952f) (w 0x3b127e1c80110f1 0x1edc75e4ec58986 0x3d6e3a18f5a9d7b 0x32d2728c7491ca1)) (q (w 0x18343f54cb58f7e 0x35563068d548fd7 0x39ea767c4c31d9d 0x1f1452a4e7b8e86) (w 0x3dae31f8f6a94ab 0x342a432c53710c9 0x18841524d0b8c16 0x23563b488d4854b)))) (q (q (q (w 0x3892694c72f1a51 0x1cc453e4e258012 0x2b8e3db8ae294fb 0x32f2435c7bf10d5) (w 0x10a46b94cbd8f6a 0x38de3948e369ae7 0x33b2381c6fd0e05 0x9c71f4ced8e96)) (q (w 0x30e63e08c389c7f 0xa326b1c7c11ac5 0x1d045f8428d8562 0x352e3978d4a97e3) (w 0x351a695c72f1a55 0x141470b4d4784a6 0x115e2b484569c2f 0x354254cc73f1531))) (q (q (w 0x1ca46e54d518e92 0x219e2ac88669b97 0x30c236ec7c10db9 0x107425c4c31973e) (w 0x10842cc44b98976 0x1c5430244bb8b2a 0x1d0c72d45958c02 0x180639e8d0a8b33)) (q (w 0x3e9a302c4c71af5 0x10a46954d0b8e7e 0x351e3978d469a57 0x115a6bdc7311c1d) (w 0x189c4ec445788ee 0x18344834e0f8c36 0x1cf43ce4e5b920a 0x7bc39985d48f3b)))))) (q (q (q (q (q (w 0x311c5724fa78b8e 0x2b962a580ff0696 0xe927d9cfb302f1 0x2d1a7e2c85d1086) (w 0x19547ae4fc78f6a 0x3f2e22087909f93 0x30f264dc6551935 0x1c5c38c8c6b1cee)) (q (w 0x326c73bc0f90eae 0x1f143ad87c50caa 0x130408384e29937 0x41e3a083c10a02) (w 0x3f3601485df0771 0x3f3e07c8c6b1d96 0x3f46244866516d9 0x27927e9c0650015))) (q (q (w 0x17c27eac73b0e82 0x3f662e38fd78782 0x13741fc84bd1985 0x233c42b88c5143a) (w 0x1a041a487909fb7 0xc601882149fbb 0x19945b98ccb1115 0x2c847e78eec9fbf)) (q (w 0x3f86105800b00ca 0x7247f0801b1165 0xbac0148c849167 0x97c1b983949fc3) (w 0x82c124824b1fc7 0x2b440054fe580ca 0x2c7c09b8ad19fca 0x3f8617581c91fc2)))) (q (q (q (w 0x2b427f1c2491fc5 0x27ba568c2eb0392 0x33c30488b31c16 0x13ec7f1820b155e) (w 0x11c4f9822b0e56 0xb643d6875718de 0x6644f087190e4a 0x156c17581dd121e)) (q (w 0x7844eb8fe11396 0xb6c09b81c912be 0x316c56848b385ca 0x373c2d648b39166) (w 0xf042714ad18ea2 0x2b542694dcf8e82 0x386607a8e189c17 0x391607c8e451879))) (q (q (w 0x3d127f0c1e10275 0x31bc11d8b930432 0x3a2c09b81c90716 0x1c6403780050276) (w 0x7ec175833d067e 0x329c3928a4b01f2 0x3f8e2458ad09e8b 0x272a7f2c1a11c2d)) (q (w 0x257a7f3c5610ab6 0x25467f389510ab2 0x32ac4ed8625136d 0x3fa62948dca9fcf) (w 0xf940264feb8342 0x3f421f2c2970d5e 0x1cec4c64fd18e5e 0x23d4294890c9fdb))))) (q (q (q (q (w 0x3fbe35987ae921b 0x1d447f8c72b1321 0x3fd64468af71fe7 0x3fb44cb4ff78b4e) (w 0x3fee10b823a9ff3 0x3f3a5adcb5b1135 0x8ec3ab8a890e2e 0x3ff61c5838f0486)) (q (w 0x13541dc8a9b132d 0xb9438c87251d96 0x3a127ffc0f91d46 0x3ff44cb4e3b9c76) (w 0x3e411982390276 0x2a7fecf451ffe 0x4ea800cf451dda 0x1812801c38b046a))) (q (q (w 0x7f4121900100f6 0x369a800c0f92006 0x35845c2842107da 0x181408982910432) (w 0x369e005824f098e 0x4dc0ee838f008e 0x400c80082310276 0xcec07c81fd1ffa)) (q (w 0x3ffc19e832f067e 0x3fec1274ffd9e8a 0xb6c0058065155e 0xcbc7fe82e71ff7) (w 0x3d1407c8fff0676 0xcec1978ffa9ffb 0x3d1407c82eb05ce 0xcbc1c78da69ff7)))) (q (q (q (w 0x7d40fe8f45067e 0x77458b8233045e 0x8c409b80470276 0x1eb2119c0f91ff6) (w 0x8cc1728e8f190a 0x4ec09b81c9008e 0x8ce7fd80f90462 0x240424786651bc9)) (q (w 0x27044e289c91386 0x25444598ff709f6 0x7740cc839506ca 0x32c43a78ff90392) (w 0x19946658c7a9167 0x24064e28901091e 0x231c2ad8c991995 0x240427d87511fee))) (q (q (w 0x3fda480c74f1ff2 0x272463dc55b09f6 0x32663a78ff912ba 0x24044e08c7b12a9) (w 0xe2414c868f1932 0x33c58786091166 0x263c6588aaf049e 0x147416c81f503d6)) (q (w 0x7f41dc8b2114c6 0x7740cc82331d96 0x3fe40218e3d0392 0x2c03281370232) (w 0xb9416d872509aa 0x1d3c07c8ffb1e8a 0x27f47fb40cf9ffa 0x25441c88eed0c12)))))))) (q (q (q (q (q (q (q (w 0x3fe40678d210f16 0x72409b86890232 0x38f40328b210332 0x298c00583b90a3a) (w 0x1c9416d8ecb09aa 0x3d1407c82e50e3e 0x7f47fe874f131e 0x33e1198ffb03ea)) (q (w 0x93c480868f0531 0x22ce65889c11392 0x156c47b848f12b1 0x1d3c7fc8ff715a2) (w 0x22ce65888b309f6 0x1c5c2a787a912a1 0x13ec62649018e3a 0x24e429489c8989b))) (q (q (w 0x298c25e8901189a 0x3fe465888b30a3a 0x14146e54c7b8e9e 0x24e44e489af0a52) (w 0x3f3c25e8901189a 0x10c7fc8c7b1642 0x7ac3a7898f0232 0xcf4197831503ea)) (q (w 0x3ff419f8cb12006 0x7740cc860903fa 0x4ec1c783830392 0x400411c8137020a) (w 0x3e47fd8233019e 0x108405488b29203 0x18140898d611642 0x32dc005851d098e)))) (q (q (q (w 0x7740e483831202 0x8e409d81370332 0xcf480190010c12 0x8cc067833f065e) (w 0x3fec0f581fd03ea 0x3e47a2898f1ffa 0x23dc0da892e8153 0x6840d488f4819f)) (q (w 0x302430340cf819e 0x122c4db42338e92 0x3edc2df48b3891e 0x30263d88b469203) (w 0x31ee13b827f0da9 0x3dfa64cca7b10f1 0x5cc0ba829304da 0x18120cac195156a))) (q (q (w 0x13ba46dc0ed11b6 0x13ba55ac0470096 0x1e6a6d3c03d0082 0x19a45654bdf97be) (w 0x3d162ea85d3085e 0x30163a683d71809 0x3dfe3b285630f29 0x3ede084856d1531)) (q (w 0x3f3e2d584290b4d 0x164a7fdc7471eb9 0x1c145d54ffd8a1e 0x265c3a38e1e8e0b) (w 0x271c52a89c09757 0xe7c2eb89951756 0x295638386f909a2 0x130c4e38e1f1389))))) (q (q (q (q (w 0x14744cc8a550e2e 0x94c248869f13f2 0x2b2c43688b10542 0x1b2422888170cee) (w 0x9ec2d385ab1f9e 0x190c32789d88543 0x1a7e3a289928cef 0x295633b886d8eb2)) (q (w 0x16a4565842d0ba2 0x38c436486970d8a 0x2bfc0d582a30d8e 0x1e643b387070df2) (w 0x15841ad879b04f6 0x26643e289948d8f 0x149c2d44bab8eb6 0x3ffe77b847d1282))) (q (q (w 0x13e412989c517ce 0x276c4db869b1836 0x196449389ed13c6 0x182432a86430c9e) (w 0xa844cb86c71756 0x224441d837f04f6 0x20ac4138a1d113a 0x28340d588251052)) (q (w 0x1be457f8a090f36 0x15843cc87670e0e 0x3bdc4a042a186b6 0x13e42d489c50a4e) (w 0x278c4db88b317ce 0x91c41182af124e 0x3bdc49f424784f6 0x2b2c27c85271386)))) (q (q (q (w 0x1a5c49289b50b52 0x6ac1238e310d92 0x9ec3cc876715fe 0x91e2b0835b0f36) (w 0xabe4f68e3113cd 0x26d456583a10ba1 0x38c434b86c50cee 0x1d9c38386f915fe)) (q (w 0xd6c3cd827b0f32 0x196432186090ac2 0x10cc0b189408d8b 0x27142e88ef70862) (w 0x26dc5f384f90742 0x1b1449389e313b6 0x225444588031426 0x193c32c82af048e))) (q (q (w 0x6ac30486550c86 0x1be457f8a090f36 0x15843cc87670e0e 0x1a445d5443386b6) (w 0x28243cd843310da 0x23ea219c35b0ac2 0x25841558f7700ea 0x28241228bab05da)) (q (w 0x158414d82ed12c2 0x1a6c4f1482386b6 0x1b144ca48258d2e 0x2b2c7e7888b1426) (w 0x208c32a8643104a 0x1e6c13d82530866 0xb840f5876715fe 0xbbc17689610542)))))) (q (q (q (q (q (w 0x1be438281ab05e2 0x10ce1ad85610f32 0x7c44e28fff1595 0x278c4ed869d13f2) (w 0x20e450e8927136e 0x1a76412883f1122 0x122456586670dad 0x1a6433b89b503e2)) (q (w 0xabc412869d1546 0x1954321864f0cb2 0x28243cd8a0d0c12 0xa84170876715fe) (w 0xbc417782ed12c2 0x15843cc86f90e0a 0x10cc1bf883d117a 0x21b2150c1ab06b6))) (q (q (w 0x28241508bab1546 0x10cc1ad81ab0ac2 0x264a150c2f1132e 0xa82219c9910c1a) (w 0xcc3f442df85be 0x57406d817f0302 0xcc0c040db81be 0x36c7dc403382fe)) (q (w 0x114420d88151102 0x20142d385ab1f9e 0x19de41f88911072 0x258234ec2f1132d) (w 0x143c2cb470585da 0x209632789da9047 0x209e3f388110429 0x209a414c0c11a5e)))) (q (q (q (w 0x5fc0c180c3006a 0x5fa01ac5ef1052 0x1fda060c0c10186 0x30e07081410ffe) (w 0x106c070c4590301 0x36e293815d01b6 0x2eac2eb86551049 0x576241842b084e)) (q (w 0x195432785d513b5 0x2c120c0cbab0c12 0x1a6436486c304ba 0x6041fb8d3284bb) (w 0x205442c884504ba 0x56c2d4845102ba 0x401980c301b6 0x224441d85610182))) (q (q (w 0x57442e4001907e 0x36c3f185a908a2 0x602019c0c101be 0x1fa4008801304ba) (w 0x11440ae841b10b2 0x20540a080e08023 0x30e29788810ffe 0x6042eb8e3114a9)) (q (w 0x16a4061842d0862 0x6ac060879b0022 0x4019835b0ac2 0x1e6c41d883f1122) (w 0x1d9c3838aff1412 0xb7c38282ef0d3a 0x6ac15087990df2 0x276a000c35b0ac2))))) (q (q (q (q (w 0x182432a864f0ba6 0x4612b82a31756 0xce71886c510d9 0x1f9c1e280350be9) (w 0x196400989e3136e 0x60430486550c86 0x4458280331756 0x1e6c000837f04f6)) (q (w 0x1a743b387071412 0x1be416f870505da 0x20140608afd0f32 0xd6c2b081ab0542) (w 0x2eac32a89948003 0x196412382ae8023 0x38c4151886d0c86 0xd6c2b08a090d82))) (q (q (w 0x2104448837f0022 0x28240d588a1113e 0x42009c35b0ac2 0x20e4444837f0d8e) (w 0xbb438280130002 0x158450481ab05de 0xca000c69d06b6 0xa8c2d5888b1426)) (q (w 0xd6c3cd81ab0d92 0x19dc1bf80110ac2 0x28243cd81ab0e0a 0xa841ad856115fe) (w 0x264a000c0010d3a 0x1c144cb87590c86 0x439b873d0e6a 0x196403d82448003)))) (q (q (q (w 0x83c03a823a8023 0x1a441558c2911f6 0x195432789951322 0x13e44c68c670c12) (w 0x262c79489930e7a 0x912009c29b0022 0x122403a89950caa 0x4c7c285ab11f6)) (q (w 0x6ac2b080111316 0x3cc49940138536 0x1c5c39a8d7b09a6 0x265432a87591756) (w 0x14742b084890067 0x9241d6820c806b 0xa42fd804b0446 0x106420b82430183))) (q (q (w 0xd44c5865900f6 0xb742d385ab08e6 0x30420b40358ac2 0x30a2060c07b0832) (w 0x13441d689910c16 0x21b438b87350d22 0x16a428e87590066 0x90c10780c108e6)) (q (w 0x2632019c2dd00f6 0xcc4c584f918ce 0x18041f985d48067 0x26444c587330b8e) (w 0x193c32c89951326 0xcc30486550c86 0x3ddc00981eb006a 0x2e244748a130ac2))))))) (q (q (q (q (q (q (w 0xa6c477889111d6 0x23c4420870506fe 0x265c0d5835b0002 0x97c378400185e2) (w 0x182c3ce401384d6 0x852019c5c70d22 0x302201ac819101e 0x3064cd89990e86)) (q (w 0x27a2061c4890da9 0x2d7206dc7430e8a 0x1bf462440df89f6 0x10fc7e540e1911a) (w 0x90c00d823c8283 0x5760b7896082b7 0x5be39b873913d1 0x16520c0c1e10b89))) (q (q (w 0x22405a42479716 0x1b3a12ec06b19ae 0x290434b8795089e 0xa8646688bd118a) (w 0xabe124824d069d 0x217216fc3e30c05 0x13621bfc5570aa2 0x13821e2c3af01ee)) (q (w 0xfde39f856d0212 0x17fa218c04107cd 0x3a3c6fd44598c66 0x14be07c8e3d05ca) (w 0x175e2ff804b0bf9 0xf3642e88470799 0x4ea2f7c3e31dc9 0x28b22fdc139018a)))) (q (q (q (w 0x1a4458645fd8ebe 0x1a763a38c1c8cef 0x1d1c77184c31e85 0x1b1e3368aca8d8b) (w 0x1b2607381130269 0x1d6a3cec3bb0c01 0x292c72247f79cee 0x201607b8fe08fff)) (q (w 0x1e9a412c3c107f1 0x1d7c3bb48278e92 0x1c4626087109053 0x384a415c3b70bd1) (w 0x4b44b048398e92 0x20fe073800a907b 0x28b608980e7026d 0x9e01380c70015))) (q (q (w 0x3a2a063c4c31ec1 0x174a52ac53d0986 0x19da12cc25904b6 0xf0461546778c16) (w 0x7cc4048818961b 0x2d7638c82e29013 0x2eae111804b1dcd 0x2c3650e8afd1619)) (q (w 0xfa2604c81d1169 0x1a545654c1b8096 0x34ce3af87789857 0x22243838afd1fad) (w 0x122430a85ab1932 0x39de2ac86910e7a 0x1f9e7ba87e71021 0x2e32772c51f17cd))))) (q (q (q (q (w 0x31146d74ee78776 0x235c46e88df15fa 0x1c347eb4daf8b8e 0x23ac59d8b8913f2) (w 0x3ee639e85591a16 0x13e47e5c5590b45 0xde46514fff8912 0x22dc476889b0da2)) (q (w 0x229457e86d31446 0xde63af86910cca 0x22962e88b9d07f1 0x4d25cec4f91ced) (w 0x199c5654e7781e6 0x2cf443c50018cd2 0x22fc6d84b3d8e7a 0x1b5a801c1cb022e))) (q (q (w 0x2e247eb500588fe 0x21e459e88eb0e1a 0x401e1e086910e7a 0xfa2804c05f0271) (w 0x1a6c3ca500b808a 0x34f42d6500d8aba 0x100a69ec47d0742 0x147c66d500f80ba)) (q (w 0x1de2808c5a70b56 0x21e2809c7630632 0x14a45d650158ebe 0xd641ab8b04975b) (w 0x40663488c32a02f 0x17ca5e1c0fd1785 0x1a4443c901b8e0e 0x407e28e8174a03b)))) (q (q (q (w 0x408613e82810be5 0x39da811c4890b45 0x10427b502583aa 0x1fa41e484e2a04f) (w 0x19cc3bc50299ce6 0x3dce19f8f72a057 0x40b63c7875d0f29 0x40aa817c7630ef1)) (q (w 0x89c614502b8646 0x3c419e8cc8844f 0x40c618b902e9993 0x40ce19f87cf0739) (w 0xe5a664c1d51991 0x356a81ac78d16d2 0x220e3c888830cc6 0x356e0e581df11ed))) (q (q (w 0x1b3a502c36f1409 0x2dba81bc44d08aa 0x24644c781e10f9e 0x34463b38d10a073) (w 0x1e6281dc6a90c0d 0x3dba81ec767060a 0x40fe31986a50b92 0x410649983451311)) (q (w 0x410e33c86490bd5 0x41163e587cd1341 0x2682823c7cf13ad 0x26b2824c7b70f6a) (w 0x209a823d049208e 0x1a9422c48278d4a 0x178a22cc7490b92 0x18cc2f150498e36)))))) (q (q (q (q (q (w 0x26b40f08b6ea097 0x4136823892d13ae 0x305e0f08c17072d 0x412a826d04d130d) (w 0x444005504b8b92 0x24840e88912a09f 0x78449d4a6d94da 0xa9c36b505183aa)) (q (w 0x332c5548780a0a7 0xcb63f0832c9553 0x41563e187c113a1 0x1d444638a231551) (w 0x2b9c0914aa98cca 0x3d5282bc7d70596 0xd9282cc07b0cae 0x416e1cb839d057a))) (q (q (w 0x192c0fc867d0bd5 0xd8c5578392a0bb 0x2b8c16c8aaea0bf 0x2b8e19f82eb05ca) (w 0x2b7482d8333155d 0x41863db89490392 0xe6a831cd6315ad 0xccc1b29065955e)) (q (w 0x416e3db905b0686 0x418e19f87b720c5 0x912553c1c9154d 0x3e52833cfad03f2) (w 0x2abc5748faf0eda 0x40cc55982b117e6 0xdbc74a4bf3867e 0x174a819cb4d1f2b)))) (q (q (q (w 0xdbc12750698b8e 0x1c6416c8c8ca0d7 0x2940c98196a0db 0x34bc7ba40a5822a) (w 0x3dd618f87808327 0x3c4a837c1bf121d 0x1ec5b04f138c72 0x17562e385d4a0e3)) (q (w 0x65a839c36f19a5 0x1d241b687ab1f0e 0x3a5a83acb59049e 0x2343444e9786de) (w 0x2360bc878f0116 0x3fbe3a4836f1fdd 0x50c127808f0015 0x23e0bc8175028a))) (q (q (w 0x23d274bce9720e9 0x23da47ac1c1038e 0x23d647a892f03a6 0x2462741c6571d05) (w 0x40cc6b2507585fa 0x195c1214d658f66 0x19942ec5033859a 0x3c4e0fe8f128bb3)) (q (w 0x62c19c82b30169 0x62e043817302f2 0x41de15a82c1049d 0x93a047c339011d) (w 0x5e40ba808b028a 0x7444a550798672 0x262482d8998a0f7 0x1c7c0fe808ca0fb))))) (q (q (q (q (w 0x2361a582e505d6 0x164a83fc4670f49 0x42066698bb308d6 0x420e2c3858f0845) (w 0x652842c1eb0ba5 0x1d8443041958286 0x24147a9800a90c3 0x2416032807500de)) (q (w 0x421e25486570de9 0x7d4048871f156d 0xbac0bc82e5011a 0x51482f408d940e) (w 0x2a55bc175140f 0xb24048505f818a 0x2adc0b88393088e 0x263a223ca0706c6))) (q (q (w 0x1f3c5f94ab7a0f6 0x195c7b6908697e7 0x311c56d4f6d8596 0x2abc1224c47867e) (w 0x41ee0fe8faf0ca2 0x422603281150261 0xd8a0cac1110329 0x3e667cc839d057a)) (q (w 0xd0c1998aaf0245 0x8ea845c7cf1f32 0x2abc846c21700ca 0x90c325820ca11f) (w 0x1c1c65150918476 0x42562bf8422a127 0x1702845d08b1311 0x422a2e0c7cb0932)))) (q (q (q (w 0x1a64368508b8396 0x192c33c9048a12f 0x249c49190499bee 0x203c42e50999256) (w 0x10a41fc509b842a 0x427616283988853 0x361284fcb950da9 0x96c19650a18342)) (q (w 0x31a2851c281065b 0x1ec45394c698a9e 0x2e0e3218b8294e7 0x226a852c1f9174d) (w 0x1e48194a4d949a 0x429e35485fea067 0x31561278b7d18a9 0x42a632b82b50489))) (q (q (w 0x373a855c6af0de5 0x18468650ad90e6 0x115c1de8e809a1b 0x42be3e58df69d03) (w 0x1792858c6911875 0x93a859c6790c96 0x195c5704ba7974e 0x2fca570c07b20e2)) (q (w 0x107c2cd50b583c2 0x3da463f8ba6a16f 0x9041228285169a 0x2d3438c9072974f) (w 0xe4a7b4c2eb05ce 0x195476a507383b2 0x2e465c88bcca173 0xbaa85dc06f1fa5)))))))))) (q (q (q (q (q (q (w 0x88a078c0f1068e 0xe7c20c50bd8096 0xcfc7b48c8ca17f 0xb9c38c82eb066e) (w 0x171479085ba991b 0x1e2420e841f0876 0x7f45d34f219186 0x2a1e5438fd8974f)) (q (w 0x3da624486651149 0x1d6a84bcd1f212d 0x430e32a90c18f8a 0xbac16c81f5049d) (w 0xafc68650c585ca 0x11e41e38bc09a1b 0x1ef44f450c78aae 0x69453b50c9934a))) (q (q (w 0x1b1e33586c694ef 0x39ea865c7c71511 0x156c53b50cd86d6 0x24c41a2897694ef) (w 0x434635b87aea19f 0x3d4c32590bb174d 0x43566378f64a1a7 0x2d7286bc5c92165)) (q (w 0x150421150d983fa 0x11741f645418a66 0x180286dc4150832 0x1ac41f350dd8782) (w 0x438638a85e6a1bf 0x2dd2248c1bf0921 0x19644da50e38dfe 0x2a1c4fc46438c86)))) (q (q (q (w 0x43961428222950f 0x1d62873c29b0da9 0x2f444fc50e98c9e 0x1a3c6854bd18912) (w 0x217e383885ea1d7 0x43b60dd848f0b59 0x264a877c4a30b89 0x39444cd50f18e82)) (q (w 0xcc41ce4e519326 0x203c1bf50f383aa 0x43de4008e2ea1eb 0x2f287cc48f0da9) (w 0x15644e950fb813e 0x1dd44d48a850f9e 0x43fe1f38606a1fb 0x4192710c2ab1c41))) (q (q (w 0x3e641a1833306c6 0xd6c7174f998392 0x2a8e1558aa2a0cb 0x2c8c1a282b115d1) (w 0x440e3428a9ea203 0x62a882c1bf1701 0x3be03a8a4701de 0x123c155909f2209)) (q (w 0x2cf442f84dc8317 0x217e39f86910782 0xd5c1ac82a30069 0x441619c878c967b) (w 0x2e563678b950b55 0x3ef2883c28715d1 0x26527dec8fb19c6 0x2642884c9910c8e))))) (q (q (q (q (w 0xd92885c98b0c9a 0x44363d48ebd9d7a 0x334a36fc6df1845 0x308e3b487a708d6) (w 0x3312887c2f312c1 0x2d62888c7c9067e 0x334c1b78b4d2206 0x3f5e3a08fd696b3)) (q (w 0xe52881c6a70b29 0x25da40fc78b103e 0x1a9c37a4c9b9936 0x277431089eaa227) (w 0xec410385e6a22b 0x44660238602a22f 0x1bda88dc48b0b49 0xb141d58423092a))) (q (q (w 0x258288ec5e30ed6 0x31c4706511f85ea 0x3836465896498e3 0x4472890caaf0485) (w 0x19e46318d7d0e36 0x20e63598838a23b 0x448e4e8861f1399 0x8f286bc1fd21ad)) (q (w 0x7f48528aaf1716 0xf9a7d7c5c91f5e 0x19e422e89231dda 0x1aa437a86ef048e) (w 0xd0c5c582cb17ee 0x18b44f14eed8666 0x290480e512592da 0x4474491501d95fa)))) (q (q (q (w 0x20a893c91d124e 0x20e2042c163010a 0x58e5fb834306ca 0x427241cc6492239) (w 0x42455b509d86c6 0x276c30989d8a23b 0x35f66be82c4a253 0x2d7a881c3d32205)) (q (w 0x12548894b5f8756 0x44ae340824ea227 0x41a2896c36d049d 0x1abc37650698c22) (w 0x1c547b88c62a25f 0x191c3e286790e26 0x6be0d7893a9ee3 0x39521b6c36d20d5))) (q (q (w 0x1aec5d9506b8c66 0x30d661a8e84a263 0x15fe249857f0b75 0x28d2899c859202d) (w 0x378c2a085bf1882 0x28d621d88c28a83 0x32226f1cc232261 0xc241a74c898e82)) (q (w 0x28d651a8788a263 0x552615c6931855 0xf8430145198a32 0x28c14b90fea26b) (w 0x8c2214297814e 0x379e3a38de68887 0x3e9a31ec63d2205 0x1cfc7bf4fa78c22)))))) (q (q (q (q (w 0x43fe39b8db29eff 0x38d2414c7291051 0x1d047ec4e3589fa 0x2f963098be49fb3) (w 0x19da70ac7291c29 0x182c1bc46778e7a 0x17f639e85fc86f3 0x40325e7c731179d)) (q (w 0x1cbc2ec500d8e7a 0x31561a38c548bb3 0x2f327bac7311ee9 0x6ac4334bcd8e5e) (w 0x2c363a08b0c90cf 0x305a2bdc57b2005 0x422c4b04c178f86 0x29600480a4a007))) (q (q (w 0x40727d7c6391f5d 0xa3c14b501d8e7a 0xa5e39d8c4c851f 0x401a1f2c6a907c9) (w 0x7145034c4d8c2a 0x2361a5808c940f 0x217a5e8c4f917a1 0x11dc740485f8c2a)) (q (w 0x29de27e8a769d03 0x3f7a61ac60b1869 0x185c6d74fdf8c42 0x401e3a090289b5f) (w 0x3ba223c1c5088d 0x1cac55440ef8386 0x3fb67f68ff69553 0x134a725c73f1c95)))) (w 0x3fc2a582e50e4a 0x34b8696 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,4685909879624235917343),(1,216055242866692),(8,9187383869000824160409),(9,8892402627796626940069),(11,515044718053547161499015979150),(15,66800826099900788803485832),(19,108312298430598),(24,1324083581899038729),(25,38387564200851427920691238),(26,2140029502325107515398),(65,47189460025189667374672626098035130385),(66,47189460025184831154822283122685673489),(70,626470203544961933733667250324),(71,626464157218668824716580651142),(75,15089787958355189424134),(77,4422080338314117699579800034803847),(82,549711271537550549223010934919),(84,1008912431551160473),(96,1121527163998158972),(97,111225344864159682557190192),(99,139103322169540),(103,711654512695975969),(105,968373436022988947),(107,2515249074903823188992562502352900),(109,136905774579814),(111,103367843595034403728408646),(112,13023946316472021352531),(116,103366241001619),(119,626464157034196879280077725841),(120,815247201072816281),(131,12618036865012607426579),(144,117658348617879),(145,9445746381770133438623),(150,1843241),(158,23576857594774246954082331),(160,1153060606586691772),(163,9408830389920510238877),(164,9224371956933029240979),(173,1044931881915957381),(174,136351522816152),(176,1013430327111630998),(177,1148557008704118973),(178,837758051981418645),(182,1035950524204638342),(183,139653412757623),(192,9445746396615688069273),(197,279807698175895012607900786705),(201,7261830582517546880698291272876055),(202,549711874266461908909560070291),(205,139103322128532),(215,8264843959344669401113),(246,10200981545),(256,99517413433477),(271,74357498236005667501834374),(275,7261394825205866787613916289900581),(276,17181909078),(277,139654620700759),(278,14093884498192089227295),(281,77077544414117043620905126),(291,71939646596761015184359593),(300,107598678058756990325727277),(302,477901076598062975933941399685),(326,77379812613877415105822880),(327,609136323133382041685091147919),(331,299616552193190518949981863958),(336,933445177517486532621052477519),(338,111225787599526599590420497),(343,864795044384989340),(354,132504104681649),(362,314470925933343368481358725158),(367,74357498236005668642668679),(385,9445818439364976574623),(392,14093884496542821785631),(406,32945590042491546430193692),(408,106115557081245),(412,139100905914525),(419,103915996954781),(421,16980025501),(422,2576168112700238546999185020272672),(433,106115691282591),(434,140200686117036),(438,140200551743647),(444,108505778346419773397311553),(447,1783478785128718412),(481,8052963399303364421297108674592772),(482,120959769190533),(485,12027664488512367419431),(486,30830929165428868883472390),(498,4888652514503741819176038331121799),(507,103367843446410118131081241),(511,812120101569158100485777981445),(525,224306412503116),(532,812120101274010197505650245700),(536,963883583378350217),(537,126459139006569),(538,129661279064764051601522700),(545,108313439338637),(547,477901681024119830797096222852),(555,124826276857160326758129737),(556,1148550411634647206),(557,129661352860747545828704270),(576,126035128835749417312296977),(584,6815166954715201037145109479039009),(595,72845344589573134576918664),(597,138548934615101),(599,314474553190408551085539557407),(604,1080987069898621072),(605,1144037465621446814),(623,12617996333166656798742),(626,108313439240333),(631,122060220711062),(634,1013428127551529110),(646,126941712488478997090025498),(652,1004404982089474194),(663,103366241026201),(666,9445746396066401747101),(672,9445872500153563480223),(674,2576175539736601708340870654853168),(682,106389051208818866430148639),(687,106389051190798420002734111),(701,1040455223410417817),(703,9445746396615621025951),(712,9371954918370892693659),(714,1071984270166769830),(716,140204444623077),(736,76473450434700800018735264),(746,107598678058758090038738980),(747,9076870068535266394247),(748,107599010140684363212816420),(759,74357461301979076927676551),(765,87971199082632),(766,14093884498193834369086),(768,13208440776058035019846),(770,125357748822163),(794,16711999717),(797,1139547611433148647),(798,1085494517682479270),(800,16711999689),(801,1121524411662123080),(824,107599010100150317097787465),(826,33853944789827131569438764),(827,38388006967746293205024816),(846,136904567349449),(847,16712130662),(862,1144046262788145329),(866,9187514498681872695496),(867,37783101318059662709833774),(868,118208238657683),(873,3481959),(878,9408979023553701093557),(879,9408947495606993559729),(897,37783396443447944108728380),(898,11274821685),(903,9445818456959444705440),(904,1032478869355459468289835941907),(953,9076816018191838306482),(959,126035128849273411609174061),(973,1720444884026638398),(974,13208765042928458195045),(975,9445746393866908729503),(981,1153061708313116862),(982,7896021713497137275014),(1008,213858904293420),(1009,218254266122244),(1010,1153027620096827559),(1011,59485346393230877836646678015892307972),(1012,224851335888900),(1013,13208413748962578186278),(1014,15385147574505182036028),(1015,874017103053775739517267157009),(1016,3547445),(1017,314473343563590139808772784150),(1018,1153027619290603581),(1019,1153058405952585881),(1021,17281748995341499459303909360840900616),(1022,3547417),(1023,68916520255867863820468377),(1024,3137895),(1025,3547421),(1026,1013416029299212421),(1027,3547423),(1028,17531343052985563626119172),(1029,3350821),(1031,3252519),(1033,3350823),(1034,213861052039244),(1035,216060075294796),(1036,217707194990636),(1037,9408947495606255362220),(1038,224854020571180),(1039,633901773896662836524113854623),(1041,9371954918371362455710),(1042,812120101642945084477869203524),(1043,9445881521099398504638),(1044,14020097521899533074524),(1045,1062975421308764293),(1046,812122821762973238486863757380),(1047,3350841),(1048,968387732626989206),(1050,3350847),(1051,38388006967746293204910118),(1052,77380587593330981982445756),(1054,1843368),(1055,84122639843460),(1056,3547457),(1057,3252549),(1059,3252551),(1061,3318087),(1062,3318097),(1065,34156139297190099395354641),(1066,3481929),(1067,3514697),(1068,222657145061452),(1069,8855473082259450224692),(1070,217709342736460),(1071,314470925933343369032054227017),(1072,126035128804232467466305562),(1073,38388006967746293205008422),(1074,1153060609002791112),(1075,314466089676631058707153936406),(1076,36574286151890077655572502),(1077,1148557009375469716),(1078,16712007782),(1079,140202833862860),(1080,3088753),(1082,14130498728526183006240),(1084,14093884496544566927454),(1085,9445818456958974943392),(1086,1139534414272954502),(1087,1026930674324283433),(1089,484604630923275869447128457227154668429380),(1091,1085493419378811016),(1096,3514721),(1097,68916188124400893555818644),(1100,905311496569036933),(1101,14020088513050473963580),(1102,3481957),(1105,9298194926832661831741),(1106,19275996696640531701773554442528407620),(1107,178676679950412),(1108,9076838540034976899143),(1110,127008492937417),(1111,15053047628335000698926),(1113,1080973868241920017),(1117,77380144857964065217847501),(1118,3481969),(1119,87971199107205),(1120,9445872513899875238061),(1121,77380587633869427754893516),(1124,1148541614467727510),(1125,1080973869852729385),(1129,9445872508401713160340),(1130,9408969986663605567636),(1132,1153027619626934417),(1133,109963310866579),(1138,9482639885309171630216),(1139,84122639941766),(1146,725163654659670032),(1152,1153045214430617760),(1154,6678482547141717557264),(1158,9297861653862831333392),(1192,1144031963700273247),(1203,9371909852130196578344),(1218,8744567407048492089396),(1275,11275280449),(1276,103366958043230825345597513),(1277,8265105220903373578304),(1278,123159664599129),(1279,131949516365927),(1280,131956831363177),(1281,689131017068421254),(1282,77077212143019243320033425),(1283,58337607546889627782848667),(1284,14093884498194169839678),(1285,6383316631413488566420),(1286,1720444882952806462),(1287,110511187443849),(1288,9408852908468268966048),(1289,3416421),(1290,2353039321721917269672125079879748),(1291,12618009843414641926169),(1292,869294245831483545),(1293,1148536116574019782),(1294,3383639),(1295,12138380987250208456726),(1296,2089320948503085798949074168365064),(1297,3416445),(1298,3121505),(1299,2535603292888878138225496202870864),(1300,2535603292888878138225496202870816),(1301,309521885785522518650746675232),(1302,118207768846472),(1303,1153061708313116883),(1304,115458654150789),(1305,10268876934),(1306,77380587633869427754893521),(1307,1153060608667254932),(1308,1153061709319864540),(1309,1148539965200285846),(1310,140202162249881),(1311,13208332683068834390054),(1312,3383679),(1313,3137917),(1314,9298023808193663434908),(1315,87421443301508),(1316,115462211010693),(1317,115462211281029),(1318,13614260143428863828028),(1319,2535603292889062664220725840937040),(1320,1148557009912430812),(1321,1157564209166024768),(1322,139103322169477),(1323,135800424702085),(1324,1013397337601654920),(1325,869282149525799048),(1326,108203214782563847118823494),(1327,14130750960895399886936),(1328,1148557007965921468),(1329,120960373399705),(1330,4259943270604754603766150645590459758932639824),(1331,1157565308677881920),(1332,1157562001888608320),(1333,33854018585810625662386222),(1334,869283245211238424),(1335,5645379301272462032926),(1336,77076142159802075190575246),(1337,1148557009912299708),(1338,1148557007965921461),(1339,292183169117068167445875990550),(1340,2576168112700718175857000131002400),(1341,14130642861308324216864),(1342,14020097521897922011165),(1343,9408852909568585900192),(1344,140204713124072),(1345,64987179143083960426365063),(1346,1157494381789249600),(1347,19608344260406572546971165953113079881),(1348,140754200109225),(1349,140745542008872),(1350,8707894651363880632489),(1351,2393564522011669832017055712854048),(1352,74357498236005668642955430),(1353,15827743316089871400992),(1354,14130642861308592652320),(1355,1040449724912705683),(1356,945889557857576023181557948438),(1357,136905708085417),(1358,123709152665801),(1359,1153061709319864508),(1360,999917328266420359),(1361,2576145825245948775514051426123793),(1362,1148557008301686972),(1363,869283249036443676),(1364,30076785510776646253000355524079485016),(1365,140754200436937),(1366,84122639171612),(1367,106115355779241),(1368,120960038019220),(1369,9445818439364976648352),(1370,122060220457095),(1371,106113677393950),(1372,9445818456959310438560),(1373,900804048113434676),(1374,314473646385435442613838397520),(1375,3023207),(1376,10268876852),(1377,7220986006997060177597026496430148),(1378,9445872508951536042172),(1379,905323042246434839),(1380,1143998427991883828),(1381,3320765255823988736044),(1382,9408979020804787806397),(1383,17181909207),(1384,2454463750953809599533818548191264),(1385,12617949331),(1386,12147925126),(1387,9445818439365111021737),(1388,968384434159108228),(1389,9445872513898734166197),(1390,9445881489758954447001),(1391,14765711508),(1392,72846082571931021915398279),(1393,9408978994412616229012),(1394,140754468380829),(1395,9445818439364506919072),(1396,9445872497403912134830),(1397,139102315061396),(1398,1044947826982305928),(1399,105015844151461),(1400,112713432014995),(1401,8855464059666629992472),(1402,6641553030194527731764),(1403,3449209),(1404,123709890871500),(1405,15101305038),(1406,3383655),(1407,14093884494344469831742),(1408,64987179071021967939264551),(1409,77380587593335931865440432),(1410,222105241501740),(1411,17181958393),(1412,9445881507353287975065),(1413,1144019321397502110),(1414,1022569908321500267456127115302),(1415,1040442026653720711),(1416,119860861976724),(1417,3137893),(1418,9445746390018014355616),(1419,869294244422164616),(1420,77380587593332631719485609),(1421,7748727257969557929808502066757654),(1422,968358042658717828),(1423,118207768879236),(1424,8892235973167320187016),(1425,9445872482559699689625),(1426,3121529),(1427,9076816019291618558130),(1428,112713432014996),(1429,106389051217826614903808017),(1430,905311496300576913),(1431,125908175495301),(1432,135254830145686),(1433,869298093920936096),(1434,761196308493181061),(1435,1044961022799585444),(1436,711652310518341665),(1437,3449175),(1438,314470924531251186398048608262),(1439,3449161),(1440,2109610787560546446077945300156424),(1441,2109610786955935926285395525107720),(1442,2109610787560398836092710112460808),(1443,9445881522749001547998),(1444,103366241173657),(1445,76171182117838041390874820),(1446,139100905971886),(1447,9482765972356721836180),(1448,115461875466333),(1449,13023964333070359429180),(1450,2535603292888472287334577115463712),(1451,15200680133768086650940),(1452,633902378470275646072586412191),(1453,63145550647122476797166260155119534116),(1454,135802303979684),(1455,9335097462319832735945),(1456,8892344063958369771656),(1457,14130642861308592717904),(1458,1062977070778040389),(1459,3514711),(1460,14094442980832451674206),(1461,14020097521899197399100),(1462,2535588435190149223542019976560672),(1463,9445872482560035258516),(1464,131956697178221),(1465,106389641527147772021833753),(1466,2535603292888472296343975930331168),(1467,9445818464106941382829),(1468,12654903335411828588576),(1469,633901471333153050184327495884),(1470,140204578291884),(1471,1153027619291390109),(1472,106389641527148872540094481),(1473,140754200354985),(1474,633901471333153050184327233708),(1475,114852565098911131373248581),(1476,3449191),(1477,1040433780048076967),(1478,99136086609449551411879961),(1479,14020088509751603462227),(1480,63145550647122476797166260155119796292),(1481,106115557138606),(1482,2292184664666116030829683314130976),(1483,2292179711696774792755625400336416),(1484,106691540900119108827791428),(1485,1157562001888608368),(1486,38387564200849228427763744),(1487,99517749108884),(1488,12886376473),(1489,900799097895395409),(1490,12886278169),(1491,9335097462316812542088),(1492,864776896871931929),(1493,9076834030390988882087),(1494,106390084249006641569308697),(1495,77078245480485829578571935),(1496,314466089824209518745889587232),(1497,9445881522749001547966),(1498,86867257270295),(1499,1157564209166614553),(1500,108311694352518),(1501,1044961022799282309),(1502,108312969494662),(1503,66497856775239681491239059),(1504,240188780625143531241661005846),(1505,125908846616709),(1506,39881383643390443131807643919503704200),(1507,72845455238512379174199438),(1508,76473745654672370307825840),(1509,38388006895680449608409117),(1510,14020088513050473963612),(1511,14020088513050473570349),(1512,279805582297442758076450619465),(1513,905316444572688532),(1514,96718234826099057001496593),(1515,7084252354570109820981),(1516,103367696007569365969592390),(1517,314474553079800153585719427120),(1518,14430011540),(1519,314470926191642825358326612016),(1520,14093884498192089202719),(1521,9445818464106941358256),(1522,111225861422538290866479152),(1523,38387490413869084560539692),(1524,10201079849),(1525,1148555909729329329),(1526,103367843513964111937658905),(1527,108203214782563847118676038),(1528,1022571721747150195846537592854),(1529,9335065917328211648672),(1530,9445602264933125587089),(1531,139101174472878),(1532,140754200436965),(1533,125355601207437),(1534,9445872513349582291125),(1535,812122821762932697843678519313),(1536,1153027620096696465),(1537,140754200363223),(1538,1040455223679312073),(1539,66497856833787026402869393),(1540,201764276387884),(1541,633897844481704544924962390160),(1542,136904298913985),(1543,38388007003775639510253630),(1544,3121509),(1545,9076811512392852299974),(1546,135254360244374),(1547,77077322904563873509220500),(1548,14161068164),(1549,1035941177416278183),(1550,136905708314825),(1551,1026924081684324520),(1552,17181909223),(1553,9445881522749001294014),(1554,1135011022027219100),(1555,136904768757953),(1556,108203214782563847118823462),(1557,34156250045217882449068076),(1558,91819959591047),(1559,815249399827603589),(1560,8117472715475053248660),(1561,886400735498763035596462563366),(1562,287236245327382478658266857508),(1563,9445881489759289999505),(1564,1148550409084117152),(1565,108203399286036679835312198),(1566,99517749035161),(1567,9445746396615486808224),(1568,9445872500153832251552),(1569,12885893161),(1570,3449189),(1571,9445872497404247711892),(1572,15532703510497325809752),(1573,38388007003775639376035900),(1574,314473646385412919117136715849),(1575,12080586817),(1576,16644571177),(1577,1139548159779283132),(1578,9408654724793481027741),(1579,1153060608667295932),(1580,9076870068535266418886),(1581,103366240837765),(1582,1035937873579024425),(1583,110513066672275),(1584,105014636109975),(1585,9445872513900143747260),(1586,9076843046387410083975),(1587,16712007895),(1588,9408965512751395758175),(1589,115461875736729),(1590,16643530793),(1591,117658348609669),(1592,1080989266169765993),(1593,99516540985480),(1594,9150485846462082768921),(1595,1153027620096704575),(1596,87971199107124),(1597,13577312602188096593959),(1598,109959283679319),(1599,124807187701924),(1600,812122821762932697843544301585),(1601,124806717800596),(1602,118210654806169),(1603,1135037413527888044),(1604,103366958029716727928602697),(1605,77380661420849018577494191),(1606,77380661434346622715986068),(1607,1153027618216861757),(1608,77380144857962415681773744),(1609,77380144848943669407244448),(1610,1049447026616762533),(1611,2576145825245690521095919175467039),(1612,2576168111189302646921681460396064),(1613,9335174030108284944436),(1614,16643432489),(1615,16644472873),(1616,135802303979668),(1617,14093884496544566927422),(1618,139642339319839),(1619,99517749076101),(1620,131956697145449),(1621,1026930674324349033),(1622,125357748330601),(1623,1080990362527146085),(1624,138553766912117),(1625,9445818456959444811983),(1626,1148550411231920335),(1627,990891434092576900),(1628,125356406153333),(1629,633901773896658357116427010258),(1630,9408979020254294057170),(1631,2454463750954141690464541191045137),(1632,9445881489758954578080),(1633,120960373129285),(1634,77380587620352029118341288),(1635,77380587534764394274947232),(1636,68916889154720540321357977),(1637,126035128867289459990429732),(1638,1080994217999302821),(1639,1080994217999442085),(1640,77380587620358628872519861),(1641,9445881522749001416894),(1642,77380587534779238151790760),(1643,106115355779217),(1644,869298093987987519),(1645,1837530776884428881),(1646,1130538760830238870),(1647,9445881521099733065823),(1648,7932901679850289528979),(1649,106115355779088),(1650,106113676836880),(1651,2576175540340474259280834415018016),(1652,1117018059497611305),(1653,106390158035981287140098077),(1654,633902378470248625024578281678),(1655,106115690905630),(1656,1080994217999442092),(1657,1148540514956067020),(1658,1153060607593251003),(1659,1026932878649893029),(1660,7674777890300112208007),(1661,120960373399709),(1662,1148536116574019785),(1663,139103053660364),(1664,1153061709319618748),(1665,139102315454665),(1666,120960373399685),(1667,9408979023552426025150),(1668,13577871053491706593360),(1669,14093884498193632993367),(1670,52292277418492987725455495),(1671,106389641527147773028835360),(1672,14093884494344268242975),(1673,107599010140684363347304516),(1674,14020097521898996146236),(1675,14020088509750529458235),(1676,14020088509750529450013),(1677,1044949476249239685),(1678,9408965508355497582782),(1679,14093884496544902029359),(1680,1148557009039663292),(1681,9445818463005818880111),(1682,9408979023553701462238),(1683,14020088509750529368109),(1684,14020088501504192159789),(1685,114861087508177387602452557),(1686,8228216236355917185054),(1687,108203214755541699262603271),(1688,108203214755541699464142895),(1689,14020097521899197530172),(1690,77380661380308928101482672),(1691,107598678076773038438522948),(1692,141295566585920),(1693,77380587498735597255950484),(1694,484620578880247944351011280773931703279648),(1695,120960708673605),(1696,122609975935006),(1697,812120101089506725772310945817),(1698,7748752016770491319457928652120096),(1699,114861087508177387602190381),(1700,120960708944029),(1701,940942028867007175288410374204),(1702,812120101421584151194838286344),(1703,76473450488747290592059524),(1704,5172638446277990141194655717916862),(1705,127008023060630),(1706,13208413752811003355174),(1707,65893578449967793822720146),(1708,990910128676315293),(1709,1013398437112299536),(1710,106114751266832),(1711,14093884494345342009403),(1712,9298167939327006572692),(1713,9408979020801700782261),(1714,77078356138423477673042079),(1715,1044945627757215825),(1716,1148557009375109293),(1717,2109610787560398836092709978243080),(1718,16846127300),(1719,139103053758670),(1720,2535581006341135292622127065735221),(1721,37783433336941040001228877),(1722,8560329699926614810760),(1723,132505782591689),(1724,1026936177184374916),(1725,314474553264218049226603929629),(1726,77380587593330981445533873),(1727,77380587633869974691815598),(1728,74357129229057800495366290),(1729,2576175539736011349473519827648544),(1730,2576175539736011340464119670374431),(1731,1824027674583752780),(1732,1783495277937418316),(1733,111225787599528250737033264),(1734,8855446076609772716231),(1735,138000857333908),(1736,136905372655809),(1737,9076838533990616055943),(1738,869294244891959444),(1739,126034796825896133218549828),(1740,9445818439364976574609),(1741,981902929958609095),(1742,13614134027244725207072),(1743,2292179711696774801765023678332960),(1744,118210990350469),(1745,14020088509751603462235),(1746,8892375589155761168519),(1747,122060220211335),(1748,115461875736723),(1749,633902378359595187678180262094),(1750,7674750867053080666247),(1751,7727890247903576009709022910128169),(1752,1040453574142902404),(1753,14093884498194169970782),(1754,77078319244940828349309135),(1755,1153061709319905485),(1756,62870636662092569238446220),(1757,99517749117085),(1758,140204444623080),(1759,1067478469435760772),(1760,108203214755541699263078479),(1761,14462814868921438027822),(1762,7674638256168252850309),(1763,77077913394053208803508400),(1764,140202431144134),(1765,2535600813381616266739538607964192),(1766,1076486768202145926),(1767,103366958002694580072947734),(1768,13909281932424078098464),(1769,125908175888532),(1770,2535603292888878138225495933976605),(1771,2535603292888878138225495933952025),(1772,136905372795073),(1773,136905372541121),(1774,106389051217824415410814993),(1775,110511657312409),(1776,9445746397715132653728),(1777,633902378470275652120437309614),(1778,2576175539736601708340871393149008),(1779,139104932864215),(1780,1035945575395221638),(1781,17114800353),(1782,8154397739816322244744),(1783,905307647540011140),(1784,905323041642455173),(1785,9335178533710866424028),(1786,139103322013844),(1787,9445872513900143747292),(1788,5192923331761425261500518847054021),(1789,107764287692953),(1790,1148550411634352305),(1791,1035941177416278153),(1792,123709890969806),(1793,17114800321),(1794,14056855885013754445856),(1795,2535600813381616266737337235669021),(1796,2454463750953809599534918059819040),(1797,120960373399686),(1798,8855337967673156640840),(1799,1035953266741813289),(1800,13023946316472826789976),(1801,9408979023553499766974),(1802,113643639274794003492175945),(1803,299617157098894243277373513760),(1804,815239503753126021),(1805,139104933036225),(1806,16712081639),(1807,139104933036273),(1808,111225344855152483302383633),(1809,74357424376962982666748038),(1810,9187514494832574906515),(1811,87421443276945),(1812,720663361822457991),(1813,87421443252359),(1814,108203214796074095909396553),(1815,14093884491596093440062),(1816,115457101755155197662339103),(1817,8855513613009849483408),(1818,12986944727638752878617),(1819,106692315812004387575529560),(1820,968361891083649159),(1821,2535588436701712375976671587041316),(1822,87971199090823),(1823,9482513769128321556613),(1824,170160791926406762045179126039182974386198),(1825,9408924951216752156825),(1826,8412530547011920011396),(1827,8412530547011919970436),(1828,9335178527112722612397),(1829,562167573939968472325079568956465437196332),(1830,8892375604550803300525),(1831,8855193826645483528232),(1832,136905371926630),(1833,106389051190802268360810527),(1834,1062977070912282788),(1835,9445818464107209556049),(1836,1153058410315260133),(1837,8486529173794392449040),(1838,14093884498192559169598),(1839,1139547609352347796),(1840,14765711556),(1841,140204444410049),(1842,140204444549313),(1843,106692315812007136153272408),(1844,140204712665245),(1845,140204713124033),(1846,139104932782273),(1847,77380144853461012930085052),(1848,77380587534779238487335080),(1849,1842020078028251140),(1850,9445881505703013900445),(1851,87971467567254),(1852,7121298999747663880337),(1853,9408965514402811355326),(1854,125908847050953),(1855,7464483874264993413778714647134256),(1856,314470925970209835031416348680),(1857,77380144848953015792959657),(1858,107598678099293235598630948),(1859,309520676712101926535528972310),(1860,9224480049372071608498),(1861,14765670533),(1862,106389051208817216625811481),(1863,887312492832915590),(1864,8117513251720191443078),(1865,8117513254468970586246),(1866,9445881516150320775343),(1867,633902377990552182424838856854),(1868,106389641527148872540086289),(1869,9445818456959444811977),(1870,120959769223301),(1871,8449455562006669197445),(1872,9408884439714182586569),(1873,1031427680908943508),(1874,9445881521099398504670),(1875,1013431976714305617),(1876,8302025743298712903840),(1877,9445881514501254799550),(1878,114852638899398225093468189),(1879,869282149525799060),(1880,1040449725517054102),(1881,70126147096801536703266948),(1882,9445872506202152771741),(1883,9445872513898734166173),(1884,9445881516149314142367),(1885,1139548160517439645),(1886,1148557008569901247),(1887,1062977070777835684),(1888,9445746397715132317841),(1889,1108003719927685270),(1890,136904097587350),(1891,140204444623049),(1892,6235715653377287422097),(1893,14094540948),(1894,1148544913002610895),(1895,1148554808607236246),(1896,1153045214564450461),(1897,115759001155155279460712518),(1898,136905372795105),(1899,123708817047700),(1900,135254830145734),(1901,1108007568553951367),(1902,1080994217999245484),(1903,999917328669024391),(1904,999917328669073543),(1905,136904097587335),(1906,2576175538225075449395465706487852),(1907,99139259521501017833545753),(1908,9335137999112780685444),(1909,633902378359608698477062373582),(1910,2854839791214943215883217793529252466775588888),(1911,1157564205609951385),(1912,139102650998985),(1913,106389641527148872540037137),(1914,139102315061401),(1915,139102650605721),(1916,7121289985950399856799),(1917,8892375592454497796232),(1918,12987503211926369583192),(1919,106389051217826615440695321),(1920,8560329692229227577479),(1921,138003609215111),(1922,9335065933273747693721),(1923,1013428127148531847),(1924,77380144848956864553558185),(1925,125908846977172),(1926,1031445274437263513),(1927,14765162643),(1928,125907571515539),(1929,1040457421158785193),(1930,9335178524913699397813),(1931,9445602263832808652945),(1932,9408852908469007302810),(1933,1153061706366836926),(1934,140754468610253),(1935,9445746397715199697049),(1936,42540448223629862054801941758622744729),(1937,111225344864159680946511889),(1938,1135039063399170237),(1939,1108007568822427783),(1940,16711999657),(1941,17114800360),(1942,314470019017617729175188652064),(1943,139104932995273),(1944,120960708747417),(1945,77380661380308926490812592),(1946,77380144848956864486310063),(1947,9150634525732254580777),(1948,8560329696078257004680),(1949,8228180212511533465736),(1950,64987400661665223802036359),(1951,74357498236005667703169159),(1952,106389051208817217095589917),(1953,609136020754357694537387278470),(1954,484581366593525060521805575663115454234660),(1955,990891434830930068),(1956,120960708944025),(1957,125908847091913),(1958,1108007568822427798),(1959,110511187476613),(1960,1062977070777917636),(1961,1031423831812808851),(1962,8892375602350102446216),(1963,905311496300576903),(1964,13503584177088541343783),(1965,17114833145),(1966,1139547611433148648),(1967,8560226109437798326425),(1968,139103322128580),(1969,140204713017569),(1970,108312164221061),(1971,9371954918370355814558),(1972,170160459558577920281647469926857583411268),(1973,1085494515534733448),(1974,42540184495352216030265569345459986601),(1975,9408911461862038323398),(1976,76473745681695617137934504),(1977,1139514621720789020),(1978,14020088505352482988085),(1979,10201079861),(1980,135802840621203),(1981,123709689569481),(1982,1080990362527146057),(1983,1720444884026613847),(1984,9445872513898734149806),(1985,106389936675054052161806368),(1986,106389051217824415410806801),(1987,131957436235919),(1988,255046176938117856474140295190),(1989,2535603292888472296341775363342365),(1990,2292169806060655839924442538180616),(1991,1139534415212748953),(1992,116010624778388),(1993,9335083949318907175060),(1994,9445881516150320652447),(1995,140754200338601),(1996,9445872482559229943961),(1997,125908511432852),(1998,812121612837113087063264665670),(1999,1153061705090981983),(2000,136904567349417),(2001,9445746381771072995481),(2002,1121523862712123545),(2003,13134545706772720951337),(2004,905323042246492313),(2005,5172638443557316751253578446143660),(2006,7121289985950399848601),(2007,9335092958717990576297),(2008,8560320698774741164228),(2009,594282856124500891624589729940),(2010,139104932921569),(2011,945889557857576019882955497497),(2012,314474552969101674194794111049),(2013,1080994217999302833),(2014,9445602263833949446160),(2015,761196308224704645),(2016,139103322169492),(2017,13245334269153927553118),(2018,3320765255824928448516),(2019,9408979023553500029150),(2020,1139547611433148585),(2021,106390158035981836896362576),(2022,1049450876786745509),(2023,12986944728738331992096),(2024,2535581005434293326934769056317472),(2025,761192459464155268),(2026,136354877857879),(2027,108202919607636519910301769),(2028,108202919607636520111628361),(2029,513182366088748094714532029421150827782214),(2030,9445872508950931742893),(2031,2535581005434293326926520235851801),(2032,1013416029299310728),(2033,20106967047813608239381041546313072657),(2034,2454463750954141640928243824713757),(2035,1080989268317249641),(2036,2535600813381616266737337705431069),(2037,2535600813381616266737337705422877),(2038,4624919264543238402428341316157472),(2039,9408965504507206557855),(2040,15301812341),(2041,13872978430672996466776),(2042,13024428203282357092440),(2044,16644751479),(2045,1139547611097530583),(2046,8265145769249180598430),(2047,106390158108042179981795401),(2048,34156176249234388490338350),(2049,9335065898634634068008),(2050,111225344855152481960271920),(2051,8296352310013491277394380142559236),(2052,720660063086321799),(2053,1035941177416278159),(2054,14093884496543895789647),(2055,812120101089506725772176728089),(2056,1010265462141191370202963181600),(2057,14020088509751603191861),(2058,14093884498193834369118),(2059,1819524072808636460),(2060,7261417110544757609586151284875302),(2061,108203399286036679835312166),(2062,124826276857169123925016614),(2063,6936696433977169444957),(2064,108203214755541699262930991),(2065,106389641527148872808988745),(2066,106113409425558),(2067,74357129229057799958372487),(2069,114852565098911131977130029),(2070,7748506937589557275769059312255070),(2071,14020088509751603200059),(2072,14020088509751603241019),(2073,1085478022457639057),(2074,63475829722052425678556518479567962206),(2075,13577312604388730724423),(2076,9334921795540850835480),(2077,74357830277398994273820838),(2078,14093884494344268259387),(2079,1148550411634647238),(2080,139100905013276),(2081,9335137994714801275044),(2082,1157564208629153856),(2083,1157564200911634496),(2084,77380587593330983257538729),(2085,1085497268072390852),(2086,628950009975867557095984758808),(2087,716156463525970052),(2088,869283249036984348),(2089,111225344855152482161532969),(2090,1157565304919687264),(2091,72846082535908822301802655),(2092,8892344063958235553945),(2093,1148557006153785504),(2094,1085493417432424617),(2095,83023128215684),(2096,631425891714888518797667762206),(2097,9408979020801700700329),(2098,115457101755155197461012511),(2099,4706086062922787807425692389548168),(2100,107598678076772488547999780),(2101,1085497268072390820),(2102,633902378470167539337812926622),(2103,9371594577066536214561),(2104,8892344063958369771673),(2105,7121298999746992775313),(2106,10201538625),(2107,132503634845865),(2108,626464157218668824716580651153),(2109,8449514115399096279176),(2110,1148510824450457664),(2111,77380661420849020725223623),(2112,5192928284428498070106432943407262),(2113,140202699489439),(2114,107600485893723258083909730),(2115,77380144857960215047700649),(2116,6235720160275651002503),(2118,6494042136800291659911),(2119,58337533773424132162265223),(2120,596741507091464576815783280772),(2121,14093884491596093481022),(2122,1013432526336262303),(2123,7748791630851748451635522859499567),(2124,5192841611395714041080515931176984),(2125,27203708975703518253211654),(2126,633898145016036473604085645471),(2127,13023910283276955811888),(2128,2576175539736011340464119670366237),(2129,274855634311405921422960656412),(2130,9335097462319832473769),(2131,74357830281905344559308966),(2132,8892235963271715520648),(2133,77380144848943670346776751),(2134,125732085665565219805011990),(2135,9335178533710396661980),(2136,886403456061535570322036416582),(2137,9335137994716478775460),(2138,9335065917328211648665),(2139,9371950409822926119070),(2140,136905372737705),(2141,92919001399433),(2142,126457193283751),(2143,1044949476249239621),(2144,139104932995304),(2145,139104932995241),(2146,846776247426293908),(2147,279805582297415733729370046486),(2148,9482747976646218530880),(2149,1139547610023534761),(2150,9408965514402811355295),(2151,9334903780586948034588),(2152,77078245480477032680243375),(2153,9335137994713458876569),(2154,963878632757076101),(2155,9335137995816191828137),(2156,1112515014659842217),(2157,70126184003803232857030790),(2158,108203546837467422882717769),(2159,77077839584549018143350918),(2160,1112516666678870180),(2161,2535595865248236584062326535585824),(2162,126455716831366),(2163,13577600837514064363600),(2164,136905708314793),(2165,14094388902452416749655),(2166,106389641527147773028409361),(2167,9445818456959310471328),(2168,15436013655),(2169,9445602257236074406041),(2170,1328615222764298316),(2171,13245334264205454065726),(2172,111225344864159682556985361),(2173,62871780364728738858016904),(2174,77682819079699906169593920),(2175,14093884498194371297374),(2176,77380587498735596450586777),(2178,9445872513898734010525),(2179,9445872497404113551537),(2180,136904834941028),(2181,136904834842696),(2182,633902378470293669817414828225),(2183,11274723353),(2184,76473745681688467896443048),(2185,77380144830941916221218992),(2186,9150666049822886010953),(2187,8560320698774204096645),(2188,74357498236005667501695111),(2189,871539107576435633692994699281),(2190,7121168344774290382871),(2191,11275280437),(2192,8560158547195238596744),(2193,8855464099249048592480),(2194,8855473075661977755750),(2195,42540427889209547641412318431933956120),(2196,8855473108647326589028),(2197,1139543212782207150),(2198,1148522920018280607),(2199,77380144848956864553672879),(2200,7084410015749225414812),(2201,38386715538020300755558444),(2202,74357498236005668105797767)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743052,get4 s2743052 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743052 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e341378aab0d11 0x1d6c2ed8e8b0772 0x1e2438b84d10882 0x1f1c3ab87130a7a) (w 0x3f663078fd88bb7 0x972686c1c31a19 0x1084052425d83ba 0x3fde0e89056814b)) (q (w 0xf920cac0e30329 0x42453b43e58522 0x2aa630f8aa894ef 0x3d7231dc7450c75) (w 0xeec2074f5d8ca6 0x18bc30e89e2a053 0x1e443b6912aa0af 0x1abc37a508b8f1a))) (q (q (w 0x291c09c5103892a 0x7f4859512b8382 0x44de2b69064a167 0x3c863b585331e41) (w 0x39ae4c48e6b1335 0x3eee3c58fbb0739 0x359289cc067082d 0x302435145818b02)) (q (w 0x30266f6813a8d47 0x37b60db81bd1221 0x43462c7836f21a1 0xdc289dca470269) (w 0x44f61578de30612 0x44fe151829d1039 0x2592862cb4d2189 0x18344b6514190fe)))) (q (q (q (w 0x24928a1ce0f12d6 0x25ba48ac9150c36 0x25aa30dc6130c36 0x21fe43f91410c4a) (w 0x232e4658e4f1c19 0x25fa4b5c3db0015 0x24924bec97d0c1a 0x4312706c9230c1a)) (q (w 0x93a727c07b1ed6 0x26d267acb4d19ea 0x27628a0c6250c1a 0x45068a089b30c32) (w 0x1aa47b58431048d 0x32bc8944247849a 0x44a638d878c995f 0x45164c0861312fd))) (q (q (w 0x451e4db86131369 0x35ba8a4c76b1185 0x427c2d5514b8a6e 0x3ac2638aeaa13f) (w 0x4536179897495d7 0x25828a7c7c90ea9 0x152c75a514da29a 0x58e0b18a609d6b)) (q (w 0x1bd28a8d14d1231 0x9426c51538d52 0x455e1db8bbb22ab 0x45661cc82b715d1) (w 0x23063b488c11471 0x11346a2870901bd 0x198c361902c81bf 0x21c07e8178a05b))))) (q (q (q (q (w 0x172431b8b36810f 0x65c22f80bca2b7 0x441c1ce515d813e 0x9ac1065107872e) (w 0x93a8afc23d02b6 0xbbc4d04287850e 0x458e17789a8a2c3 0x2e844cb87c91705)) (q (w 0x7fc5dd4b83a2a2 0x11fc21a51518b92 0x143221ac6670742 0x14362b184bf0eca) (w 0x420a8b2c4370771 0x1d240b18d070a8e 0x37ca8b3c99b19de 0x45a633f8d030e3a))) (q (q (w 0x25d28b3d1671295 0x2e0e48c8b8305ee 0x44125dfc0eb177d 0x107485b51058a96) (w 0x31d62818c74a16f 0x458a8b5c3b30845 0x21141d3516385ee 0x2c6e39f8b1a908b)) (q (w 0x45b620e841f0b25 0x2da1a7c30b069d 0x8e1dc8023003a 0x45be2b184bf09c1) (w 0x43e3f1810f0785 0x22a63ca88a909b9 0xf84303846f0099 0x26b42b6894c809b)))) (q (q (q (w 0x441a237c54f1e0a 0x7844c451718f9e 0x18e42f0828ca2e7 0x131479087891ec2) (w 0x24045fb859b0ed6 0x7843e78f0522e2 0x258462789892006 0x263c64f89970a7a)) (q (w 0x108a146cb8309b6 0x240443291718946 0x1f2c29e8ab90b8a 0x45de1788988a2eb) (w 0x2e0c4cb917503c2 0x20744575179851a 0x1db4340909c915f 0x263a84ec78d0f22))) (q (q (w 0x313c57a517ba2f2 0x45ec4bd898322ea 0x3d82146cb83051a 0x3ca438249838772) (w 0x386c2ed897b1342 0x42aa146c28d0e8a 0x2bd65fb87870716 0x1ffe38b87190ffd)) (q (w 0xeb43248f511ba5 0x13142684f518cf2 0x2b343d550ab8a6e 0x108c8a5858714c2) (w 0x2b361b58eb91b6e 0x16928bdc2f71231 0x169628e87871cae 0x2c0e3048b030865)))))) (q (q (q (q (q (w 0x427272bc07b1641 0x65a84ec54b038a 0x2748ae81910b22 0x164619f8974832f) (w 0x318c4ba90631989 0xd94840515d8ed2 0x348429b868122ba 0x167426d859114c2)) (q (w 0x33d4389903a8d03 0xcfc56d8fdd2252 0x2b365668994a077 0x1c7c840c1f505c5) (w 0xb2c56b881f06c6 0x10404d481f867e 0x9241258372a2bb 0x262418e8932a2fb))) (q (q (w 0x9241258370a2ff 0x460e6df84d0a303 0x1e2a8c2c7891d16 0x11cc3f74e6f9cde) (w 0x77457a85a511f6 0x6841e0839b0d5e 0x25844c582c517ee 0x252c21190411326)) (q (w 0x1c4c1ba8e6f0666 0x1fbe26d89510c12 0x225406a88030109 0x12742d284d511f6) (w 0x324c13a82950772 0xe0c1c08bf714ae 0x112c28e83150f0e 0x46142a388650846)))) (q (q (q (w 0x24cc0d08aab0e26 0x21670d87171dea 0x774448911b11f5 0x1b84834839d113e) (w 0x684042878b0cc6 0x25844c5873303de 0x252c4c889931266 0x18ec26d89510fde)) (q (w 0x147477a88650eb6 0x1c4c38b91850a8e 0xe72042caab1c36 0x6421c0c78b0dc2) (w 0x2c1b18bf70146 0xd0c1998153148e 0x295c1dc8f790702 0x46142a380850392))) (q (q (w 0x1c5c7b888651dea 0x386c555875b0e26 0x28e8878918810b 0x28a1c0c6530ea5) (w 0x21546a14085810a 0x16962a58eb68147 0x37dc824876b22d5 0x230c22084d88c77)) (q (w 0x4442370c7691472 0x1fbe19f875717fa 0x26c257ac1e122e9 0x15cc7524c9389fe) (w 0x108c6628c229cdf 0xcfc53a8d630a6e 0xbec4d04cc59b6e 0x33164e98969198a))))) (q (q (q (q (w 0x24846b1c0f92071 0x3dc62c78f949d6f 0x1c7419f8cc31105 0x33dc173488395b6) (w 0x37d4392867f1862 0x30c629e819b146e 0x2482661cbf72115 0x3cd4127503985ee)) (q (w 0x1c6c3b690a520ee 0x2fda824c64b0cf2 0x3aaa79ac2cb1e6a 0x1b648af4eab86d2) (w 0xa4429e876b1be6 0x13fc48e46d98b36 0x19fc21150698a06 0x422e6db8422a0ef))) (q (q (w 0x108c2cd84a30b75 0x45d40e588652116 0x21bc4cd508b8a7a 0x422c74d90590752) (w 0x416629e84db1232 0x422e17b82fd12ed 0x36dc887c5730845 0x446e17e892ca223)) (q (w 0x134c0738ae10015 0xf142cd820d098a 0xbc44c34ae18396 0x457e29e8cb5135a) (w 0x37d43928ca70771 0x461629e8a6301f2 0xfae238915d07d5 0x1eac2e081e50526)))) (q (q (q (w 0x108420e857d0b02 0x3f7467a86af0932 0x160488d89ac8b03 0xad435786f50c7e) (w 0x3f7424c84db19ea 0x14f48af8ae5230a 0xce40f24581883a 0x41c415a82cd15d2)) (q (w 0x15fc2358465210e 0x14f42c08ab91d36 0x14f474589828673 0x107405083ea88cb) (w 0x412431d43eb8842 0x160619f90d88aff 0x1b822e0c1e11421 0x3c124c1c53d01f2))) (q (q (w 0x3d8c341853d221e 0x298c77a834e9423 0x14f455284c51e32 0x3c8478e8422869f) (w 0x3c1629e81e10b8a 0x3aaa78cc1e11201 0x298c8984eab8d6e 0x75c2308f1b145e)) (q (w 0x3c862be89010b76 0x1ad410e83e10c0d 0x17045088a3487c3 0x25d22e0c7690a7a) (w 0x1ad629e8a7522f6 0x1ad2508cf7d228d 0x1c7c17150d98b82 0x443e19f8adb03fa))))))) (q (q (q (q (q (q (w 0x14f45528eab17ed 0x86c169823aa237 0x77c157820d227a 0x39c09787170016) (w 0x32f42e280f301ee 0x23045528b090dc2 0x260c29e8769146a 0xb4e24985ba825f)) (q (w 0x3c12584c0c50205 0x315a782c53d1e32 0x1c7c19f90810d12 0x5da461c53d1186) (w 0x1c7423241779aae 0x355e25e8c8888cb 0x415c4db86171369 0x267430a89a48c2f))) (q (q (w 0xabc6f15057934e 0x2a9446081692262 0x3f7467a41698a7a 0x3316662897aa103) (w 0x3314340cacd0d01 0x2b36360874f223e 0x331675c8f712259 0x2622649c4fb1925)) (q (w 0x4272566c9f7159a 0x2da42d24eb9868a 0x77482089330732 0x331a1cccd5d11f6) (w 0x3e44418b699dfa 0x1c7408091829ee3 0xcfc56d88830f22 0x24fc0d889249107)))) (q (q (q (w 0x44b67b88988a13b 0x169c71a81a11221 0x451e0d88932a27b 0x45762d38199198d) (w 0x246a441cb691105 0x25d4896888305fe 0x233c44888c71426 0x15644b086270ea2)) (q (w 0x2b3488f872b1336 0x220e4c7873b1926 0x2b3623e85270b59 0x220e4c889f71105) (w 0x134c09984c71bdd 0xb3c03b90faa25b 0x266c3408976a1f7 0x1a028afc6c1223e))) (q (q (w 0xb744cd89890d82 0xf148964681a2be 0xe640d0894aa25b 0x6c449743998d82) (w 0x460e8a58cc2a2bf 0x461e4a48f711225 0x44b61e28a472259 0x330c15c83670735)) (q (w 0x2b948af43678392 0x23e28afc949230e 0x108c23981b521f6 0x14dc2a385a31262) (w 0x3dc41b3851d0a96 0x3dc44ba43678332 0x457c0d483989ee3 0xe668af81a51232))))) (q (q (q (q (w 0x14747b88e7102b9 0xd9c48b415d8b4e 0x5740cc8399198e 0x156488f82ff1312) (w 0x284c52088910d02 0x1d4446388c5119e 0x1d3c39589610c4e 0x263c4c888830e76)) (q (w 0xd9e0e0912c82bb 0x44b206fc73b01bd 0x24f41ccc0f30a96 0x6ac0db892312aa) (w 0x572340c199037a 0x358c4bd415d93ee 0x13ec2818921223e 0x27dc4d0488382ba))) (q (q (w 0x57427d8883122f 0x2ec136801682bb 0x220e19f8c9e8177 0x2582663c9610e9e) (w 0x2d2448c4d63993e 0x331c631871f1ac6 0x331e3a7896105fe 0x1cec2d380e1151d)) (q (w 0x331c62840e189f6 0x5760ae874f12c2 0x314215dc2bb049d 0x331e4b08c9f067e) (w 0x25846b1c74f193d 0x331e3a78cc69ce3 0x261a7b8c1dd22b1 0x2986530911f19aa)))) (q (q (q (w 0x33446778d071335 0x22445b4854f0ab6 0x29847388ff3119e 0x262463884fb0e76) (w 0x2e0c7b888f894c3 0x447c4c0885b1702 0xd543ca88cf1122 0x1d444628a410f32)) (q (w 0x1cec63884fb1972 0x1e563c6875d0ab2 0x29043ca81992069 0x1cec65c8751118a) (w 0x33542ac8c7109f6 0x1e560ae8cc714c2 0x7bc2138e4b1301 0x290450685d30ba2))) (q (q (w 0x276c2418e4a884f 0x198c3448251084e 0x28343ae87070f16 0x1564520879915fe) (w 0x169c2d1819918ee 0x23144678a131122 0x1cec65c8751118e 0x23ca213c55909f6)) (q (w 0x45724edc911036a 0x109c7f988cf1122 0x1cec3ca851d0a8e 0x15644b08c7109f6) (w 0x109e0ae8cc714c2 0x1e5688f8cd512ed 0x1a2426a871d0f15 0x2f400f82630886)))))) (q (q (q (q (q (w 0x253403b809f016e 0x11cc4ce891b11fa 0x6645d481b50342 0x168c7ff89350846) (w 0x152c29b85470b4e 0x233c44887950a3a 0x268c4d3872b0ea2 0x331c5308559084e)) (q (w 0x57463884fb0e76 0x3dcc867401f93ee 0x1d3c4418988884f 0x5744ca479592c2) (w 0x9342478ce29107 0x77414d82d1172e 0x246475e8397072a 0x1a1433184fb05fe))) (q (q (w 0x1da43c6851d153e 0x1e544b088830c5a 0x1d3c628815d003e 0x3af41cb488392c2) (w 0x220c0cc801f0f2a 0x1c6474f8a4694c3 0x3e48418b591d2e 0x2ea40d08919129a)) (q (w 0x6645308977126a 0x1a0c2a5911f1106 0x1da454f878d0d0a 0x266c3ca801f02ba) (w 0x21e41838360803f 0x68482043079c5e 0x3134384885e8f2b 0x220e6fd8b4890bf)))) (q (q (q (w 0x198c24782a91b3d 0xb6428e878b1f7a 0x3e45a48c470e3e 0x265431685591ac6) (w 0x5744b082ff1232 0x1e3200fccc7003e 0xf84211415d9ada 0x327c5608b6e87c3)) (q (w 0x258417f89190332 0x7e3a7801f223e 0x1d3c00f8c5112c5 0x258e107901c803f) (w 0x135a00fc9f7003d 0x3adc4d04a6181f2 0x447c17d82ff12f6 0x3bd200fc01f12d2))) (q (q (w 0x7547d98ebb0e3a 0x25ee1a2854b01e6 0x4361e1810d021d 0x43e24185270b45) (w 0x2a7e34983c714b9 0x287427d80df0b55 0x233c44888c51482 0x24c41b3897881bf)) (q (w 0x9f418343679292 0x9f6520901d1c5e 0xf32183c68f0de1 0xe626e84e10072) (w 0xf04386819309bd 0x7041cc43cd9912 0x32221ccc9591282 0x1b0469c4aff941a))))) (q (q (q (q (w 0x27dc2ce801f0eea 0x2da63db8c5096b3 0x3bf25b7c9610e9e 0x233c531852f1122) (w 0xcfc5a48ff30e4a 0x1d3c5b787dd1ce2 0x167400f84fb0e76 0x258417f891916b2)) (q (w 0x266c3db89888fbb 0x29044544b6f8ab2 0x1be437e8889143a 0x13ec39d8e170b56) (w 0x3eb44a548a98912 0x22a40da81a119c6 0x93c4c9800b043a 0xb6c42f8203040e))) (q (q (w 0xbac650872305b2 0xcfc5a489331336 0x2d6427d87b7132a 0x167400f89f716de) (w 0x262a454c34b01f2 0x2d2445487251ba6 0x39c407c8c51067e 0x25845b787dd0e9e)) (q (w 0x24642ce801f13ee 0x265200fc96105fe 0x25845ac801f0c5a 0x1bd43548cc2803f) (w 0x16ac2d384730a3a 0x6844af47dd8f9a 0x148466d48a9928e 0x416a4fbc5ab0b4e)))) (q (q (q (w 0x2d664cd88fb03ba 0x2fda5b7cbf70725 0x2f41ce839b0526 0x311e164807503ba) (w 0x233c4488b8111f5 0x1e547cc894a989b 0x3c5c067479586ea 0x1e560cc8f990f2a)) (q (w 0x17ec09c80430015 0x2dba63bc98b078a 0x65e1648075032e 0x252c09c80f7148d) (w 0x262c0d0807b17a6 0x264a5b7c1991266 0x3bc76443cd879a 0x33563e68f08998f))) (q (q (w 0x419c121821917ed 0x26042a5808c99c7 0x1f343ca408d9282 0x1e563e682cb1646) (w 0x4c410d80cd0249 0x264c03a86390b2a 0x6640bd81a911f6 0x252c66388fa9647)) (q (w 0x26741d68f5e9a0f 0x358e325867919aa 0xeb403d86510831 0x26043e68f989adb) (w 0x268a6cfc0a91292 0x32e43958dfb8152 0x1f3462388fa9ce3 0x26244ca848b08e6)))))))) (q (q (q (q (q (q (q (w 0x385c46788910b56 0x167439d8e710ea2 0xf32623c01f09f6 0x1d486288131ed6) (w 0x23ec4ba8ac10836 0xf3657e8a1d044a 0x311c178801f0e76 0x16ac24584751f9e)) (q (w 0xc443504e9789f6 0x2d9c36988ef1fae 0x22c44ec89f910ee 0x241413a88171ed6) (w 0x32e439580f9218a 0x1d4437c86fb0dfa 0x7c39d8e97118a 0x11d42448fcf188e))) (q (q (w 0x1a8627d85ab0916 0x14844ba834b1265 0x169c62382f10d42 0x341c49946a189f6) (w 0x14741e68521155a 0x22c64628ff2879b 0x122c4ca86a1079a 0x169c7e7848908ea)) (q (w 0x7c27d873b0b56 0x1cec7fa8c4705e2 0x25ec49843cd89f6 0xd2c49a46a18152) (w 0x2622350c6a112ee 0xf3400f89058f2a 0x25ee4bd8932988f 0xf3462389890342)))) (q (q (q (w 0x291c00683c29a0f 0x944725400d820a 0x65c1aa8363141a 0x2d6422b885d001a) (w 0x1dd483e88fb1296 0x365208a1d09b6 0x1d444628199132a 0x13ec2ce801f1ce2)) (q (w 0x6d46238d070e76 0x408c29083cd0a4e 0x233c4488989132a 0x167400f8e710ea2) (w 0x65e623873b09f6 0x311c0cb897b1311 0x252466388f8832f 0x2ab4499854b0696))) (q (q (w 0x9460db81bf05e2 0x7c1e681970356 0x434c6cf8976832f 0x452c31d43c38d82) (w 0xb2c66a86ef08c2 0x262433c864b0f9a 0x25d21e6c197003e 0x2a44ca8e170e5a)) (q (w 0x262400f859d0e76 0x290457f43cd879a 0x434c6274527943a 0x18e410c860292f7) (w 0xb9c64189930e32 0x313c0fe80f9218a 0x287464484dd0776 0x122437e85ab1112))))) (q (q (q (q (w 0xf344bd89951c2e 0x65c00f84fb0e76 0x10c2108bc4879b 0x334187800b02aa) (w 0xb243e681310726 0x44040ba808700ea 0x25dc49888f90a96 0x6a455684271d46)) (q (w 0x6642ce817b0342 0x25ee6cf89a6861f 0x18e403a82c919c5 0x109c223893095ff) (w 0x2bfc47c81b5155a 0x172431c9151214a 0x41844c3885f12fe 0xf0c4bd894912ee))) (q (q (w 0xf0e2ce83ef061e 0x7c1e681ab1209 0x1a3c5914427932a 0xd144cd8a6502ea) (w 0xeec1e089891cd2 0x24cc2a580f31fb6 0x290445e84270912 0x1cb43a888c5119a)) (q (w 0x136c0d581a1061e 0xfbc00f84fb0e76 0xc3e0cb83cd0332 0x32213c7951329) (w 0x16740da810f0a42 0x3624485a30332 0x281c8448249011d 0x3cc1a281751296)))) (q (q (q (w 0x168c28e800d1266 0x22444c484270912 0x1cb43a888c5119e 0x66400f84fb0e76) (w 0x2622006c30f079a 0x167400683c30152 0x65c1e6801f09f6 0x7c1e6830f04a2)) (q (w 0x25e4054899c801b 0xf1410690a8811f 0x330c124898b00f6 0x31dc05e410f8f9a) (w 0x1ec47d81dd0592 0x43c4ca848f1316 0x11cc16e800d003e 0x22442d3851d0b56))) (q (q (w 0x1cec3968751119e 0x262a0cbc98909f6 0x16ac23981971ada 0x1cb43a888cf1122) (w 0x26544fb86a0832f 0x14742ce80a9021e 0x233c44889890b4e 0x167439d8e710ea2)) (q (w 0xc04417800d09f6 0x43e093801f044a 0x43c3288ba712e9 0x7c2ce808f00f6) (w 0x13ec39d8197001a 0x26ca087c00d003e 0x1cac65c84e1158e 0x262a0cbc73b0dfa)))))) (q (q (q (q (q (w 0x41414b4251801a 0x3e45318137097a 0x65c128807b189e 0x3400f84fb143a) (w 0x13ec39d88b1021e 0x2bdc0cb875084a3 0x3e0c444888d143a 0x13ec39d82510a3a)) (q (w 0x313a0cbc00d003e 0x262c03d8651174e 0x3400f810f032e 0x2f4c0798b6e821f) (w 0x34087898b0332 0x9fc6e1400d803e 0x43e7ec8a3f102e 0x10041fc800f074d))) (q (q (w 0x26243db8f98832f 0x7c4cd894b04a3 0x9fe006855b0ab2 0x100469e90f50061) (w 0x3f6451f85c70d2a 0x41e214bc4890782 0x23ec0e3893301e6 0xc3e178827e8603)) (q (w 0x3e544ba8ac12189 0xa5a1d3c7b31296 0x233c5098afd10ae 0x264c3a888c7118a) (w 0x43144c88fef0e56 0x13ec39d897501f2 0xe9c4ca82250ed2 0x153c2ad830f1296)))) (q (q (q (w 0x1cec7fa801f001a 0x342ac899b09f6 0xc3e2ad894a852f 0xbc412843a7801a) (w 0x2a128c01f074e 0x1ebc1db828b211a 0x32341b78719169e 0x7f47a990c505ce)) (q (w 0x9443b489751582 0x342a7801f074e 0x342ac899b052e 0xc040778a04852f) (w 0x24cc2a5894b11f6 0x7c13f81b7037e 0x664006855b0a9e 0x342ac899b052e))) (q (q (w 0x9fe3908b5e81df 0xa5e4bc834b126d 0x25d46358725194d 0x2b0409b8a47075e) (w 0x9444a5898b00f6 0x3bc006855b003e 0x3600685591336 0x36606e80d90fd1)) (q (w 0x246206ec7cd103d 0xeb420940ef801a 0x1cac3a842518ca2 0x25d417b80ee8603) (w 0xf0e10a8d54874f 0xf364c490631329 0x1a4395907b1321 0xf0457b898b0ea2))))) (q (q (q (q (w 0x2c2d380e1111a 0x29d408080ed0a3a 0x7c27d873b15c6 0xbf44c440e1874e) (w 0x38607780e1084f 0x19fc211903307d5 0x1e443b587e5052a 0xb2c56d8cc31fba)) (q (w 0x318a1f5c33f15ae 0x151c7f684232092 0x11cc1f5851d0a6e 0x2ed40f383550fe6) (w 0x2acc5728ad70976 0x265469c833f01ba 0x136c3ba899b1312 0x3400f84fb0b3a))) (q (q (w 0x362f683a701de 0x28745208fb704f9 0x26443958751118a 0x20d447d807920f6) (w 0x13ec39d89f71702 0x2e744c586911312 0x21e437c875084fb 0x22244468a4115ee)) (q (w 0x266c1a5893304fa 0x3bc00f84fb0e76 0xbf4070800d074e 0x1604668400d81de) (w 0x1edc19f8cef19a6 0x266c1e686c11312 0x194459b40e18a9e 0x156c17e80e084fb)))) (q (q (q (w 0x7c1d3800d0ab2 0x14747f6400d81de 0x13ec26d8a751f5e 0x344c983a7003e) (w 0x1f72070c0ef084e 0x9121f5c2cb0c7e 0x1e4164870d210a 0x262c62680390c8a)) (q (w 0xfac4ca8489205a 0x169c7e78ceb0a3a 0x287452088910b56 0x231446780df1426) (w 0x24cc3958751118e 0xcfc7d7834b1322 0xe9c00f84fb0e76 0x266c213800d1326))) (q (q (w 0x109a01cc0ef01c2 0xe42ac855b22ce 0x3600680ef1326 0xb240058d0d1df1) (w 0x23ec2a58087177e 0x262449990411296 0x6c40de8199003e 0x3bc00681bb034a)) (q (w 0x105414890bc801b 0x2c0c1d6807b1642 0x17b430484331316 0xe616587cd0c32) (w 0x33fa043c00d003e 0x335479a90990942 0x24748938679075a 0x1dd43e680871c1a))))))) (q (q (q (q (q (q (w 0x182430686130bda 0x21e00f800d0c32 0x125425090ab0845 0x268c4ce8d63075a) (w 0x7c4ff80871236 0x21e00686190c1a 0x35ba06fcb831249 0x318c56288652092)) (q (w 0xfbc3128cad1dda 0x460a070c7cd0c12 0x262c03d91131ed6 0xb2c3e6899301c2) (w 0x37c006860909b6 0x21c4ca80e1803e 0xeb44b5841481df 0xe9e8a8807b1e22))) (q (q (w 0x18ac4c98ca91316 0x34304801f01de 0x262404380e101be 0x37e17b9144810f) (w 0x3cd42508cff0c75 0x26144bc883919aa 0x184c304877512fa 0xbdc3e686190c1a)) (q (w 0x340938b83003e 0x49c5c1800d01be 0x49c5c18993010e 0x21e043908b010e) (w 0x37e4ca862b1315 0x38621d84370bc5 0x7a043cc4f010d 0x248a077c6c1079a)))) (q (q (q (w 0xcfc63f43eb9bf6 0x434c0fe90b31236 0xeb482143eb87d6 0x264486981fd123a) (w 0x3430c860d003e 0x262c19f8838886f 0x1dd44c484331a72 0x3430c85ed0d82)) (q (w 0x111c17e8436888f 0x2a44d24447810e 0x23c48e44bb924a 0x138607c8e4e811f) (w 0x189425d808f1232 0x3400f859d07d6 0x23e223808705ba 0x222450e8a411635))) (q (q (w 0x2ed43ee83eb86aa 0x3741658ad70ab2 0x34e44cd8993067e 0x1dd4077808f1312) (w 0x34304801f09f6 0x3be22386c1010e 0x264c86984e11959 0x21c006801f1232)) (q (w 0x3be07782fd088e 0x7f419f8c7f04f9 0x32bc50889a7088f 0x284225dc5ed0c26) (w 0x12ec4d28caf088e 0x12ee7d789a6888f 0x12ec3158faf1339 0x32a422381fd22b6))))) (q (q (q (q (w 0x111e043800d003e 0x12ee4928613124d 0x16067a98fd3174d 0x160448e4613924e) (w 0x160630486130c56 0x3c4c31583ad1315 0x3bc50089951952 0x21e006801f010e)) (q (w 0x3be4d2860d1345 0x19e448c8eb5228d 0x34e44c984330072 0x3400f87751312) (w 0x252a01cc6c1010e 0x2e0c0d2898901ba 0x7c01c808f024e 0x1146f44039810e))) (q (q (w 0x1ec2568bc7082e 0x18248a08e0d1cb6 0x3766278038811f 0x37421b90d31249) (w 0x3400f84db011e 0xe40df81bd0332 0x189449e408f810e 0xb74270834b052e)) (q (w 0x23c06e891921ae 0x7c01c81bd036e 0x340a01cc087001a 0x105422e842304fe) (w 0xeb403d8d6d2156 0x24dc3158940811f 0x9fe01c844681bb 0x32bc508808f0975)))) (q (q (q (w 0x187c1cc42978c12 0x6ac0db8fe70d02 0x23431583668733 0x3742a580f305e2) (w 0xe648a883a70b02 0x6ac0db81990c12 0x21c13f81bd052e 0x23600f800d0072)) (q (w 0x7f48a8915b0b01 0xa5c0468b8315e6 0x21c01c827f037a 0x360068609003e) (w 0x7e84082b522a5 0xe649286191239 0x21e4d3861f1345 0x7443b591030b35))) (q (q (w 0x23656d8a750572 0x131489c83d50b35 0x298c0e5887d10d6 0x3a6c55c84a901f2) (w 0x322206ec7cb0a7a 0x2874188856d0e12 0x14f48b4427f9482 0xe66006898e86cf)) (q (w 0x32241cf84bd1ec1 0x16fc239854f07f2 0xf0429e81e10b8a 0x3c841a78422874f) (w 0x2a944608683069f 0x234a21bc53d1ec6 0x3cc269444781f2 0x138641e83988977)))))) (q (q (q (q (q (w 0x28d438b81690b89 0x1ed465e86e11306 0x51a0b4c53d0ed2 0x7442a04147898a) (w 0x261c42d8fb71292 0x104207454192ee 0x10dc48d45818832 0x166e564892c886f)) (q (w 0x2464309caf51311 0x1704782463b8732 0x170629e87cf1e32 0x18ec1cc84db1312) (w 0xcfc1d4815c8c77 0x18ec48c46819186 0x1b041e689748c77 0x1a862b68868879b))) (q (q (w 0x3fdc5da894b1316 0x1cac1e6899b12ea 0xe64270863b05ee 0x444436c43cd9322) (w 0xb2c29e84db1986 0x1b6623581d109c2 0x421c36c808d2101 0xf3432b8e9b1572)) (q (w 0x411427084db0596 0x26241cc853d001a 0x262c86e8994811b 0x1d444628afd1336) (w 0x1ad4281873b0e56 0xf364c881270732 0x1a063e7853d0d01 0x287452082f70a81)))) (q (q (q (w 0x1a0465c8751118a 0xf341cc87cf0d6a 0x140c09384e10e76 0x2360468caf0c76) (w 0x1b3c63d86672135 0x2360468988879b 0x41622a0c1cb1f51 0x41c219cc7cb0672)) (q (w 0x252a31dce9b02da 0x46144bc466786b6 0x37cc1dd867f20e2 0x2834178875d09ba) (w 0x1cec2b6827f0622 0x23145208a1d0a7a 0x72c04684e11296 0x1cec3338ff322ea))) (q (q (w 0x9fe8ba81cb011a 0x2c641ea80dd15c1 0x12a474d90710c76 0x45d43e5853d0cae) (w 0x9fc27f898b01bb 0x24643c984e109b6 0x2341ba84e10672 0x5a44cd427f8732)) (q (w 0x9fc1cc808d06ea 0x94c5f241699232 0xf248008f45006a 0x180454f8c291efe) (w 0x1cac39d89950d22 0x2bf44638a130b8e 0x233445e88c51482 0xc46112835706b2))))) (q (q (q (q (w 0x18ee52091371329 0xf242a78ea70799 0x2a7c0e58c291efe 0x252c34886011c5e) (w 0xc4431d873b132a 0x233457e8a41117a 0x89439d8751118a 0x150462743118e56)) (q (w 0x2b0a1e6c94b1316 0x298c7778725073e 0x1cac29e8c4f088e 0x265489b88e91426) (w 0xc4427f83cd0b8e 0x5a448c89910a7a 0xe6404684e104fe 0x3a6c43780dc82d3))) (q (q (w 0x450470687cb06ce 0xe6429e8169195e 0xffa06ec4e109b6 0x41c3f3416980ae) (w 0xf245f8427f8782 0xbf406e410b8216 0x15fc857408d811a 0x446c86c40dd8a7a)) (q (w 0x23a1b3c4370623 0x1ed41a743cd8ca2 0x1a14341853d154a 0x1f3c1d3434f9ec6) (w 0x215c4c58a1d1312 0x1cec3a888c5119e 0x138404683cd18fa 0xe9e1cc872d1232)))) (q (q (q (w 0x2f9206ec7cb01b9 0x203415188170cde 0x17dc01b8215006a 0x1cec1e0845717e2) (w 0x29043488f7f15fa 0xe9a01bc35906ae 0x23c49043a785e2 0xa5c30c80dd1362)) (q (w 0x424c7eb42978c12 0xd9c2cd904c87ff 0xd9e06e800d208e 0x10de4c090b5134d) (w 0x2672223c8011fad 0x11ba2a0c979216a 0x150427f885f2006 0x8941b38793086e))) (q (q (w 0x14f40068297074e 0x2341e6839901ba 0x3e4c4c3436789c2 0x7f47a344378b36) (w 0xda237c9791576 0x3f5c37d875110e2 0x1a4427f873b15fa 0x356c1bd8e7e806f)) (q (w 0x1a4401b88b71e46 0x13fc42f856d0a9e 0x2bf452083fe806f 0x111c65143ff8d22) (w 0x23143a886f90df6 0x2654348803707fe 0xd3c21b846f09fe 0x1cec1e6836706ea))))))))) (q (q (q (q (q (q (q (q (w 0x3414b83a7044a 0x2341cc80dd0a7a 0x1f3c887403789c2 0xde01b8918852f) (w 0x14f44c4829712e9 0x23401b82f70732 0x264c01b82fd09c2 0x2363da812e806f)) (q (w 0x184c2e0897722f2 0x2e0c006874f09b6 0x4be2708399006e 0x49c3c983390119) (w 0x34146808d8732 0xdd427080371706 0x191479f412f825e 0xba219cc7210e2e))) (q (q (w 0x2d321b3c78f199a 0x135a1d3c87d07c2 0x9ac38e86890282 0xcfc69d8f150f22) (w 0xd9a1e6c53d0f9e 0x1c8426283a9074e 0x37d438b871d0e4a 0x30c21b3c53d0336)) (q (w 0x45cc71e43a78f96 0x18146fa83b50016 0x4bc1cc80f9230a 0x42021f0c91909c2) (w 0x10403f43ff849a 0x448481d81e302b6 0x2e2c4c48bf30596 0x18fc3e58fdd07fe)))) (q (q (q (w 0x4bc1cc853d006e 0x56e1f0812709c2 0x4bc1cc83cd1311 0x12343fd43cd82b6) (w 0x262c4ca88fb00b2 0xe5414a86070776 0x1a1c5c58aaf19ea 0x6640f1911d0eda)) (q (w 0x230c3c8912919a2 0x1f3c19f8bf31e2a 0xe6429e8037001a 0x262428184e1025e) (w 0xf840ad83cd01aa 0x1f2c254801e82b7 0x1af458743cd8c8a 0x165420b8cbd0926))) (q (q (w 0xf6c10d80690672 0xd9c07681010016 0x56c3228339879a 0x4bc1cc853d006e) (w 0x1264123415b89c2 0x3f7431f9081003e 0xdc26d87cb0a7a 0x138400fc12f0732)) (q (w 0x2464046899a848f 0x2360ad837509c2 0xaac246868f17bd 0x23ec303835b0ada) (w 0x262c4ca80491296 0x38f409b81cb03be 0xed4005821900ca 0x37d486287170e42))))) (q (q (q (q (w 0x14f453191850c0a 0x4bc1cc80371232 0x234123815b09c2 0x23407c8918811b) (w 0x2360ad82fd025e 0x56e322853d0671 0xdc09784e1011a 0x7c7f3408d8732)) (q (w 0x2b5200fc08d10fe 0x1bd4142859507b6 0x12a484086a9074e 0x182429e8c710f96) (w 0x7c046812f02b6 0xa3200fc0370732 0xdc0068b83069e 0x81c415408d803e))) (q (q (w 0x2343db8310825f 0x37401b800d051a 0x361cc801f09c2 0x2c8b5821b2269) (w 0x37d438b84c7098a 0x18e48a885c90336 0xa5c4c4408d81f2 0xe64270800d0a7a)) (q (w 0x23483a40dd803e 0x1384006839901ba 0x26a2006c037003e 0x269a00fc7c50f9a) (w 0x43f442f403790be 0x2a144dc89e513d6 0x2672046c01f0eea 0x1f242ac89a5006e)))) (q (q (q (w 0x1dd4542808d14a6 0x13e44dc4037803e 0x13e44ce408d93a6 0xdc0468a530f92) (w 0x25843ad8c9e806f 0x25ca06ec00d006e 0x25b44b3896f10be 0x25d20adc4db12d2)) (q (w 0x37606e82478e0a 0x39ac27c87930109 0x26244c789751316 0x37432f865d0f8a) (w 0x156442f4085848e 0x287457e827e81bb 0x14402b8889048f 0x1d0427c8b450b56))) (q (q (w 0x374493427f8782 0x1ec43e284f9125a 0x20f4042428d9252 0xa5e0068996810b) (w 0x2e9404287f71231 0xc4604282970fde 0x3418887c5132d 0x25a427c815a8673)) (q (w 0x32843c284d282b7 0xd3e07c87590e2e 0xd3c17c828d1241 0x197414b87b102b6) (w 0x3418880370672 0x1fbc5d2415b810a 0x2143fb8925051b 0xc460ad800d13ca)))))) (q (q (q (q (q (w 0x19741a782f91249 0x25b418880370f8a 0x214006815b13ca 0x1fdc146891c82b7) (w 0x56c00689b9010a 0xd3c17c891c851b 0xa3401b87c50cba 0x340ad89b912ca)) (q (w 0x258201bc83d010a 0x308414b408597d2 0x3b2c67b415b806e 0xbac172872518d6) (w 0x325461e428d81f2 0x1e1453184d90e4a 0x25d407c828d0692 0xdc3a287050eb2))) (q (q (w 0x1ac8274085810a 0x4ec71e8bb8851b 0xa5c042815a8623 0xa5c3e48988810b) (w 0xa5c3a28757010a 0x15e45984037806e 0x56e3538c58810b 0x14a419cc32916e9)) (q (w 0x1c3426e43498362 0x16aa1a7cdc1089e 0x14a47e84367837e 0x48c19782c48733) (w 0x2d2a091cae70606 0x219425a43a78e2a 0x28d21e6c41f0842 0x1dac1e684a91cfa)))) (q (q (q (w 0x73c2dd84c50a66 0x5920e7c5330b7e 0x13140cd851b0616 0x1dac3c685330ed6) (w 0x5960e785330b7e 0x247a0cdc57705a5 0x119c37941cf85ee 0xf3639b89ca85a7)) (q (w 0x181a1f0c5771bc1 0xffe3a684ed0e42 0x108a21bc45d0845 0x3c7425a4447894a) (w 0x24042b8844722ea 0x1f3c29e81810b7e 0x15dc760444783c2 0x5962b8816488df))) (q (q (w 0xf840b28c410845 0xf863e781e1088e 0x594211853d0335 0x1c4c66e41658f9e) (w 0x5967788164888f 0x1e02249c005023d 0x1e6a252c77d0df2 0x51a270c55d0d2e)) (q (w 0x185441241478a72 0x1ac41ee8f6e8a67 0x2ae23680aa8a83 0x284c5c482270ba5) (w 0x1a445ed88e911d6 0x199439785c7202a 0x1c482788f6844f 0xa3447f407180ee))))) (q (q (q (q (w 0x4d471e8071129e 0x12c22c40718276 0x1c94765428da07e 0x81c6418bba8aff) (w 0x170628f841a8b37 0x174e38c872509d9 0xc541928aad05c9 0xc74000460785ba)) (q (w 0x618f80008c27 0x34643bd87610d8d 0x13e406e463b8a52 0x197e61586ce81bb) (w 0x28745f88cdf09bd 0x76c19883968ccf 0x12fc2b18c888cdf 0x19fe2c48cf28ac7))) (q (q (w 0x2f02340c7b9160d 0x1a161e0848909f2 0x65a214c42d0851 0x129235ac6650d9a) (w 0xe7c2e784d90a3a 0x1af676583b88b9f 0x3772366c4531595 0x11741f446d9836a)) (q (w 0x1bee29d8c3e8dc3 0xe6a113c611044d 0x42e441e42cf859e 0x1df652f90fe8c23) (w 0x1e063e185790b85 0x13da3c8c27b0d9d 0x1be46244795823e 0x1cdc2d38a79111a)))) (q (q (q (w 0x17cc1e585f08df3 0x17c628f8da28797 0x13623dac7d51511 0x7443cf47dd8a7e) (w 0x13c4276811f0dc2 0x1f9e2bb8ed88f3f 0x1a443af8a4d0da1 0x16fa3f4c6650c16)) (q (w 0x14fc6a447ef8a62 0x15e43a5879e8fe7 0xfc42e8479f8f86 0x17467168aca87e3) (w 0x1fee1cb8aef0739 0x1eac1cd8beb072d 0x207e3268b4a9003 0x1b5a412c53f09a1))) (q (q (w 0x2b2a415c48f0552 0x148c18d832b212e 0x83c80c482f8a56 0x12242a885a2906b) (w 0x216e2bb8eda9073 0x29fa435c5711db5 0x1c24271487183c2 0x18bc4f544e38dfe)) (q (w 0x9241b483508c5f 0x3ec45a5487d8612 0x1b1c19587789163 0x3dc26a48c3903a) (w 0x44c597800a91a7 0x1c8438a84f11db6 0xa84417889a91f3 0x288c332875f1052))))))) (q (q (q (q (q (q (w 0x22f44628a41118e 0x288c252482f919a 0x3b2c7e684d49203 0x1d42498c2eb120b) (w 0x37e43a949418c4e 0x28dc38b871d0882 0x31aa4a4c4d309b2 0x1d0412346bd8d7a)) (q (w 0x16b2028c05700a2 0x91e23e80578a4a 0x45520adc3dd02b5 0xeb475949658052) (w 0x25a63e98e5892cf 0x3d324b3c9671ba5 0x156c342496b8b0a 0x25be32a8dd892db))) (q (q (w 0x25ce2ab84751781 0x5ba385c70b1135 0x10da44dc7351b26 0x16fc2e185310a76) (w 0x25e658f813692ef 0x108a10fd119043d 0x304a4bdc5490a72 0x108a4bec74d07ba)) (q (w 0x5861ec84f502c2 0x5524bfc53b21dd 0x131c6d441558a26 0xcac33684a49303) (w 0x1ca42948fe29307 0x110e1348442930b 0x26120cac1c10329 0x1f445fc4985836a)))) (q (q (q (w 0x272e2b88f4c930f 0x27fe24c87d10b75 0x1fc446f870b05c1 0x1cc474288a1113a) (w 0xebc46942e18cca 0x1fc607989468e17 0x1f72450c53909a5 0x3b426947dd81e6)) (q (w 0x194c7fd4a05898e 0x94064800a940f 0x28d62ed8998941b 0x4ec269801d1831) (w 0x75c29f87dd1c7a 0x28de3df8d348fbb 0x13ca526c4c31539 0x10842a64a538226))) (q (q (w 0x15646c14a5f883a 0x14a455684d294cb 0xecc76b4a7f8a3a 0x1fa46478676954b) (w 0x1de452185fc9567 0xe741cd831506aa 0x1cbc3328ab30536 0xeb440f4ab38ebe)) (q (w 0x207e38b8715153a 0x3b6255dc30906e5 0x302c3d34ac38e8e 0x1f7607987dc958b) (w 0x365a563c3790c01 0x1b3c52788b90e0e 0x5fa564c6650e5e 0xa54127413d827a))))) (q (q (q (q (w 0x2b5e448889e82ff 0x205c6c4876510f1 0x108a3b2c849108e 0x140814ae1893a) (w 0x2b965848d7895c7 0x45c2579c1d91b31 0x17142b88af58932 0x21ec7004aff8b7e)) (q (w 0x2bfe57f853115fe 0x1bdc37a826f02fd 0xaf4106417f8612 0x31141f88a5c9607) (w 0x171c46b88dd15fa 0x2c1e3328abc87e3 0x168a587c60b1a6d 0x33048794b1996a6))) (q (q (w 0x1d941e54b1b83aa 0x2c8e57e8a410ecb 0xc0e18182b90661 0x35f2597cb7f038a) (w 0x26125a7c2b917ee 0x21d450449858a0a 0x2ab60ab8aac90eb 0x32427885170e4d)) (q (w 0x1d340ad40c9818a 0x145e33d904a82b7 0x2d4e6e48f2707d1 0xf9a469c4c311a5) (w 0x3b62146d03f051a 0x1f0475243e78e9a 0x11745178a1a96b3 0x19948294a2f88c2)))) (q (q (q (w 0x10e46c68ac296df 0x2e2e22e8ac29703 0x2e7621085710d89 0x1c0442b88cf1c29) (w 0x199439488a507f2 0x22962478b2a8e03 0x16162c2858b0845 0x308a595c7cd169d)) (q (w 0x1be25a7c74b1d7a 0x443237cc5610342 0x2d3a5d3c7b70e96 0x6942d54b4f8f6e) (w 0x10747b34bb98ac2 0x27e04f8422978b 0x1aac2c4874b1a49 0x56e319815a978f))) (q (q (w 0x43fa5efc7b31b6d 0x288c52087772146 0x312c46388c5060a 0x1cdc3af8751181e) (w 0x9b6136809497cb 0x2c0e1218b030481 0x3ac25f4c74b1035 0x1f346614beb87c6)) (q (w 0x1a41ea825097e3 0x28c607b8a3084a3 0x3dc5f9c1d50275 0x302e55f86ce97f3) (w 0x304e39b85611fc9 0x3086771905f1d89 0x3bfa618c1b117c9 0x6f46184c3f8ac2)))))) (q (q (q (q (q (w 0x1d4446788910b4e 0x30c639b85090e52 0x40f4565832306c1 0x1d7c3cc8db30502) (w 0x30c21b0c8591066 0x2457148338a52 0x1344013851a95c7 0x30c63948d32804f)) (q (w 0x2d1a620c76f1b55 0x1da43d48f81052a 0x3a2c6108ade988f 0x11d42af4c498986) (w 0x313e3d98c46989b 0x1d7c29487310671 0x284c5118d4a8673 0x31de08b8a5a98b3))) (q (q (w 0xa1a1a7c44d069d 0x37fa143c30904c2 0x102676184f30812 0x3e2a1e6c22b0799) (w 0x18943a8444d836e 0x17c639785f098fb 0x64a1d2c00f0749 0x287426f84dd0e1a)) (q (w 0x1334593419395fa 0x2c9e07682e8899b 0x2a644cbbb0015 0x26ba644cc89040e) (w 0x31d44e390690a16 0x25c431789b898eb 0x14e4571462f9196 0x232e26284d509a2)))) (q (q (q (w 0x32361d484a10831 0x11ba182c3050659 0x7241c9432d83c6 0x1fac7ac8a5c88df) (w 0x1d2c04247eb8e72 0x20a42158f9c810b 0x215c4638a230852 0x1ca439b8751119e)) (q (w 0x39741408db2991f 0xf363a783cc992b 0x3aaa30dc61b2249 0x324c0464c9f8f86) (w 0x31d60938c74811b 0x166a12ec24b04b9 0x7843c0459b8202 0x324e39890128f03))) (q (q (w 0x294a264c4c910d5 0x1624517486b8996 0x294e3e68eb8945f 0xc0254fc741153d) (w 0xa1c0bf43018c3e 0xa1e44d83cc82ff 0x2e2a1e6c72b1281 0x1f5c091489b88be)) (q (w 0xd3e3a0834e8247 0x25ca35ec0f90d79 0x1d045434941877a 0x2a1e2ad913c92e7) (w 0xfc21a4c7310691 0x18ac38043f18c1e 0x20be30f882e8e03 0x1ad2028c05d00a1))))) (q (q (q (q (w 0x1ec20b46b58d96 0x262c30c89928d97 0x145e1d585169717 0x328e3df876f1cdd) (w 0x1c6c5be82850bfd 0x14b44144cb98e92 0x1d7c39486c71186 0x220640a88810836)) (q (w 0x1d52461c2491489 0x7545e94a458fa6 0x190c4364cbd81e6 0x21b63af8bcc8c87) (w 0xa043618451115d 0x303c87f85a317ce 0x330608c800a915f 0x1d342e486371521))) (q (q (w 0x330e07a82ea9523 0x331e3a585791db5 0x3c3a3e5c7cb18ad 0x2b1c4c84c5781d6) (w 0x33364cc899b1312 0x3c0c276849f07d1 0x1c74389841d0b76 0x114c22a90fe893f)) (q (w 0x114422790fe88a7 0x114603b8c72889f 0x123c0d4855b1c11 0x1fba22ac73b09f6) (w 0x28bc2e145758aea 0x2c5658a8f548fdf 0x31ce26285311cf9 0x329e65387251495)))) (q (q (q (w 0x8742ca80450531 0x38f400540458c66 0x334e3e08d34843b 0x18d435e87251c89) (w 0x14c45314cd58c82 0x6c7c84cdd898a 0x3d5a66fc0f91462 0x132c4644ce38232)) (q (w 0xf5420b44cb8226 0x33ce4a885a69193 0xb9c18a81eb1c75 0x15a67ac66505ca) (w 0x155c2a8841b19b6 0x4ea02bc4fd2022 0x9646184cdb81e6 0x9665118a130ce6))) (q (q (w 0x169c625815917c9 0x224457b851f0a1a 0x5662ac84fb119e 0xe6a286c5591929) (w 0x6a42d64be5839a 0x31a436a4cf7891e 0x22f446788910b46 0x1efc74d4c69919a)) (q (w 0x2cb60ee8b2c9a0f 0x3532686c39f0bb1 0xed426c4d25877a 0xaee16382ba876b) (w 0xd32163c46716f5 0x34ce1ad81ab0ac2 0x2cda69ac01917b9 0x34de3908eb30036)))))))) (q (q (q (q (q (q (q (w 0xe660db83250731 0x2d123f6c7090fd9 0x2a3a69dc475077a 0x222269ec551097e) (w 0x1cbc7b44d4d80a2 0x1aec5be87ae9aab 0xc5c1918be69ab7 0xc8e1d7802a862f)) (q (w 0x12246b1c5291d19 0x35f623a85aa9adf 0x9de13b827b0bed 0x14942d1842b0eed) (w 0x17a40ff86608857 0x153c80a45f78bc6 0x88e01f82229b07 0x402a620c4211881))) (q (q (w 0x117c0524d8988d2 0x2f405a843d0962 0xb9204cc09900be 0xb12052c2db01ca) (w 0xb2c19f8b2b183e 0x10f62be870e816b 0x21c2258cc3912e9 0x2e4c4ba470f8ae6)) (q (w 0x2e4e2548f6c9657 0x26625c3c42d170d 0x216c2114c1f801a 0x18cc72644c98992) (w 0x1dbc3d4485b8b92 0xc341274c398e92 0x2b2c14e8674861b 0x1cec27f8750853b)))) (q (q (q (w 0x21e685888789b1b 0x25d26c9c11917d5 0xc0c5bf48d591aa 0x1fde3fb89748607) (w 0x413c6cbc0671c51 0x262c6ed89949b33 0xcfc05a839c9b3f 0x36a62c18c409b47)) (q (w 0x2a6d5c64d0ea5 0x370e07e8db781d6 0x2b6214ac2950d7d 0x5263b785830292) (w 0x3d3235fc1db1da1 0x2ac26eec74b0b06 0x103a07cc0f90a76 0x3a3c5ee4ab187aa))) (q (q (w 0x29d466782ea9bc3 0x1c42667c33f1a42 0x15dc23842d785ae 0xf443f3471187a2) (w 0x1cec39c89c28fcf 0x37ce2b88e9a9bd3 0x42826fac5611411 0x324c5654df98a52)) (q (w 0x35fe6bf89749bf7 0x22ba4e4cc1f1391 0x290444888290856 0x231446781591446) (w 0x1d44195831b118e 0x1ca439b84fb1896 0x2a0acc5290ebe 0x149477248af8032))))) (q (q (q (q (w 0x275651a89d49bff 0x2482704c5731871 0x2de426f4e2985de 0x1d842a88a2896f3) (w 0x25ec76687da9c5b 0x38be26181d51dee 0x380c4cc8b6f1311 0x25d25b7c6231eb6)) (q (w 0x397c4c489310c26 0x266c43689991cda 0x22f4717893316de 0x16a4445888f1446) (w 0x3a2c09d851d0332 0x2c4a58a3101ee 0x264408c8113022e 0x122479489610c6a))) (q (q (w 0x19044c58995131e 0x130c3a287570eb2 0x130c41f8d789c77 0x39147b288d29c8b) (w 0x130c320863517d6 0x1994192890091a7 0x30449989891172 0x17e47178e0316de)) (q (w 0x2b0c09d851d1336 0x28c407b8e8b0ac2 0x38ec722894b0a9e 0x130c4698119022e) (w 0x3ca44b086351322 0x262c4ca898f0912 0x1d143ab87590c82 0x4ec0e388fa8183)))) (q (q (q (w 0xe7c51890d510a6 0x17e64c584d51af2 0x332c4cd888b1f95 0x24cc4c485291c06) (w 0x2b0407981ef05da 0x23ea0f7c6650c46 0x214c09d8e3d1406 0x1364499839f03aa)) (q (w 0x1d7c513851d0a52 0x1224701899b0ab2 0x2592429c4c709f2 0x30f45a48c2f02d6) (w 0xe644ba893319aa 0x1c94429898905da 0x199439781ef0bf2 0x263401b84f91332))) (q (q (w 0x258431a89910182 0x26544c784891e52 0x352a060c6411316 0x284c5118a4106c2) (w 0x35ac428884f034a 0x149428f805d201e 0x1cbc283875f144e 0x136407f914c83df)) (q (w 0x14a449981ef073e 0x1d7c7408a270a3a 0x380c4cd873f0ab2 0x2664332872f174a) (w 0x12244c88623006e 0x262c283896100ba 0x2cfc7738ac283df 0x21b451388dd0a9e)))))) (q (q (q (q (q (w 0x1cbc33285070912 0x4745f545f98ebe 0x315c5e2800b10a7 0x3a2c26889330772) (w 0x17e428e85291892 0x26445d28e031336 0x2634261898b12c2 0x263c060891903de)) (q (w 0x18d479489950c82 0x7bc5db899883df 0x246479487450eae 0xe7c5a840c18182) (w 0x266c866894a83df 0x17e62a785590ab6 0x3060608f291079 0xc5419f8d851331))) (q (q (w 0x18d617c8926867f 0x2d6a320c1b50671 0x19943978a131446 0x234e0aa81708e8b) (w 0x34ea480c4a91629 0x8945d24a0389f2 0x30670e80c0962b 0x1a325a8c97b1d15)) (q (w 0xb6c5934b5b84de 0x2dbe2948b6c964f 0x2e425d2c97d1621 0x19943978a131446) (w 0x2ede71f89749723 0x2fae4ba80ff1b29 0xed25a8cb511af1 0x12921dac42312f6)))) (q (q (q (w 0x413c09a4c2f944a 0x147c3b08b1899ab 0x34ee5e78dfa9633 0x36c26a5cc1110d9) (w 0x37844ba4cc19982 0x33040898db09ad7 0x20c608b88309983 0x5e26cac8911f09)) (q (w 0x1314450417782ee 0x31642e787449143 0x25d22e7ca230cca 0x1d7c69942e585ca) (w 0x38ac70c8cd498b3 0x1ec46234cd5838e 0x34ce01f8594988f 0x341408089651f21))) (q (q (w 0x35e43928e4692cb 0x2dc13180949a0b 0x153c5614095817a 0x1ac42c48b46816f) (w 0x22ce459890884c7 0x155c1de8a1f1a49 0xd2e1a589749213 0x58a07fc0ff12e9)) (q (w 0x367c4ce4163a296 0x7143e98302943f 0x205640a88448607 0x3e5a422c0151f89) (w 0x290c68a4d258faa 0x405a6f0d0151b63 0x3a14368884b04a6 0x311445e83cb0bfa))))) (q (q (q (q (w 0x237446f8dc11482 0x1cf44368a4f11ae 0x199434883790b8e 0x2aca129c75f0c16) (w 0x28521bcc7d503c2 0x1b2c20a8473073e 0x2b1c1dd891900f6 0x171c39786650c16)) (q (w 0x190c4c886910cb2 0x207c60e46439316 0x1b044c587750c86 0x190c7da89d48c87) (w 0x26244c586590b3a 0x2652321c98b0f6a 0x35c2321c6432172 0x266a365c5c70c16))) (q (q (w 0x266a321cdeb0c86 0x1f1c3a9484b9bd6 0x26443978cf48ea7 0x2cf23e3c9951326) (w 0x3dec4644b3d8792 0x33344c948c98846 0x2852622c3bb132a 0x182c348872f0b8e)) (q (w 0x26544c9899116e2 0x311420b8473142b 0x28141cf800b00d2 0x40a2622cca709a2) (w 0x264c3e38ccd099e 0x311428e85b5132a 0x1c5c38c881f1742 0x1ed432c80c10eb2)))) (q (q (q (w 0x2a248658a352172 0x37ac4c586431096 0x207e0d485a88f8f 0x293c46b84831645) (w 0x1a44332860b179a 0x293e3af85c70e7a 0x14942cf8c0b0ec9 0x1cf480a900d149e)) (q (w 0x19943af860b0b8e 0xe7c587459f8d22 0x23a42398a130832 0x1d7c3059015157a) (w 0xa6c00847658cca 0x22f474286d103d6 0x182c47488ed1426 0xa6c107883691db))) (q (q (w 0x1ec32c80110482 0x19a40f88c348023 0x1c5c3ac42a38546 0x20de1d6864d09aa) (w 0x134a527c3af21b5 0x2c3e3b58537004e 0x134219ec33d12e9 0x1d1c3f34b23a2d6)) (q (w 0x2f3620f91488fcf 0x3043a185731881 0x2d8e5b190149817 0x65e332866b032d) (w 0x344a297c52f12e9 0x290c4364c358c16 0x2f322cfc72f0b3e 0x119c5a34bcd8a6e))))))) (q (q (q (q (q (q (w 0x31163a585891436 0x329e23c85570b45 0x344e38e876f1ac1 0x2ca26b8c1171d5d) (w 0x1c7426a4dc181e6 0x20c61e888309bf7 0x3cf270ec11b09dd 0x1d8c16b4e2f87a2)) (q (w 0x1fce3f9897485af 0x34f267accf512e9 0x155c6be4d3d8a3e 0x38fe32987da9c77) (w 0x2d4a62cc73d18b1 0x2e625a9c4210b06 0xb6c4ba4b998912 0x1d642ef8e4685b7))) (q (q (w 0x1c5c26c89651f22 0x2dd22efc4d30e4a 0x29f23b0c7610a3e 0x1b52722d0151486) (w 0x100a68fc6991a3e 0x263a201cb8708fe 0x392e1128b87907a 0x393e3c087c3145d)) (q (w 0x25d26a9c1191aa5 0x28644ba41f583ea 0xb8e17189749433 0x25d2173c2e712e9) (w 0xcbc4ba42018402 0xcee19d8974865f 0x25d2174c2e912e9 0xb7408142eb85d6)))) (q (q (q (w 0x3ee07d89748207 0x25d2072c0e512e9 0x3d44ba40ed81da 0x406080897481eb) (w 0xd4a0fdc1fb12e9 0xb644ba435385ba 0xcd619a897485b3 0x25d219bc33712e9)) (q (w 0x80c4ba41fd83fa 0x81e10389748407 0x832104c2dd0411 0x298c4ba420d85ba) (w 0x2c5e58b897494c7 0x25d25d0c2dd1741 0x2ff44ba4347868e 0x2b9e573897497fb))) (q (q (w 0x25d262dcc5b12e9 0x32144ba4c6b98d6 0x2e7e5cf8974990b 0x25d25a6cb4d12e9) (w 0x31fc4ba4bf597ea 0x320e641897498ff 0x25d2612c2dd1849 0x32dc4ba4cd199a2)) (q (w 0x1eb63d68974996f 0x25d26b4cd6912e9 0x18144ba4d599ab2 0x317e62f89748c0b) (w 0x25d2525ca4b12e9 0x36ec4ba4a7594ea 0x1b7636e89749b77 0x25d246cc8d912e9))))) (q (q (q (q (w 0x35244ba4df19be2 0x396678689749a93 0x25d272dce9112e9 0x3a3c4ba4e5d9d46) (w 0x2b6e56d89749cbf 0x25d2069c0d312e9 0x3e3c4ba4e6b9d26 0x30f661e89749cdf)) (q (w 0x3aca449c89312e9 0x36844ba4e7185ba 0x39fe7a489749b43 0x25d2650cca112e9) (w 0x3e944ba4e0b9c16 0x2a605489749d03 0x25d270cce1912e9 0x2b544ba48db91b6))) (q (q (w 0x2d765ae897495ab 0x25d2157c2dd055d 0x33244ba4c17982e 0x2aa655489749993) (w 0x25d2746d06d12e9 0xb748484d659aca 0x315662a89749d1f 0x25d2074c0e912e9)) (q (w 0x445c4ba40f181e2 0x2d265a489749d23 0x44c25c1c2dd1705 0x1ffc4ba4e9385ba) (w 0x220e44189748fff 0x25d2097c12f12e9 0x166c4ba46078c0e 0x48e09189748b37)))) (q (q (q (w 0x25d2584c2dd1611 0x28144ba46bd8d7a 0x24c64988974940b 0x25d2530ca6112e9) (w 0x26044ba4e479c8e 0x2b4e56989749303 0x25d2572c2dd15c9 0xb745814c899912)) (q (w 0x393672689749607 0x2b8a465c2dd1195 0x33744ba4ae385ba 0x1146228897499bb) (w 0x34da6c7cd8f12e9 0x3e444ba4d3785ba 0x330e66189749d2f 0x25d266fccdf12e9))) (q (q (w 0x2c9c4ba4da39b46 0x2d605a8974964f 0x259a052c0a512e9 0x3e44ba42dd85ba) (w 0xcfe19f897481f3 0x25d242dc85b12e9 0x30dc4ba4967999e 0x333e66a8974986f)) (q (w 0x25d266acd0512e9 0x33ec4ba496592ca 0x177e2ef897499f7 0x12a43eb8c091571) (w 0x1a441e5497583c2 0x114c20043cb8b8e 0x1cdc3be444f889e 0x1df639282e488a7)))))) (q (q (q (w 0x2ae63b882d90e4d 0xcd616c833505d1 0x21d20a8c51302a1 0x2c8a289c35b0556) (w 0x1c846e94b238986 0x10640208ad51912 0xa62604c981081e 0x9341a8887d0716)) (q (w 0x1bfe37f901a849b 0x1eba682c5592039 0x1ac432283ff18c2 0x1c8438e84ef1d42) (w 0xffe1eb874d09da 0x31862948e0514f9 0x33f2702c1e11be1 0x1c242264cfd8986))) (q (w 0xbdc49547098dfa 0x3a8617b89109d3f 0x264a751cc051325 0x108a753c4c312fa) (w 0x130c54e8ea71d46 0x153b 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,4686035998006323879967),(1,216055242866692),(6,16979533911),(8,41376298551609145412224653295660884069),(9,8892402627796626940069),(11,515044718053547161499015979150),(15,1157564208629350464),(17,564563529583925776382690467982),(19,75566055071195379098886278),(24,1324083581899038729),(25,38387564200851427920691238),(26,2140029502325107515398),(27,1139536063473451095),(28,8486403077402872586264),(34,596759038545247553771170816135),(38,609136323133350497794323972231),(40,1022569908321504767206523871241),(43,1010265462141191370202492960793),(56,5903647235698736742416),(65,47189460025189667374672626098035130385),(66,140202833797270),(67,8855464081656862548032),(70,1117015866312695895),(71,9335097462318154719385),(74,515044717463179285298995593348),(75,15089787958355189424134),(76,39881383628527908515178591336019402887),(77,4422080338314117699579800034803847),(79,981896879624298639),(81,1052280468710870499102741045273),(82,103364361871412),(84,1008912430745722932),(85,1004398385019617423),(90,1139543209829343284),(91,136903627685983),(93,515044718533180521813973803150),(96,2040039),(97,111225344864159682557190192),(99,139103322169540),(100,74357276821027540949966995),(103,711654512695975969),(105,968358592548855860),(107,2515249074903823188992562502352900),(108,1842001386330562566),(109,136905774579814),(110,4685981958111478079561),(111,131954818097257),(112,1044961022799651021),(114,84122639949876),(116,103364630306868),(118,10000425012),(119,8486529200182671515712),(120,783716505653289012),(122,84122639835188),(124,1013422629590343732),(125,86321663090740),(127,10537312308),(128,10000310324),(129,5756068780064155664437),(131,12618036865012607426579),(133,1022571721747150195846537224199),(134,8052963399303364421297108674666500),(135,59485508672314747789346716269643661385),(144,117658348617879),(145,8892344059557773041716),(150,1843241),(151,1062975421308510260),(158,389298647768720209674456344162082752798742),(160,1153060606586691772),(163,140202430685341),(164,631415919036265033522105000068),(168,995397782834741403),(170,995397782834733202),(172,21104030033898921098614673870168686621),(173,1085494519158989007),(174,1153060607593316540),(176,8302003219252859027591),(177,1148557008704225473),(178,1139534415212912833),(180,812120101569158100485778120709),(182,1035950524204638342),(183,139653412757623),(187,4462669912998103529001676059066508),(191,9445818460806795747517),(192,9445746396615688069273),(197,279807698175895012607900786705),(201,68627358603005040672876071147077681192),(202,8191345248066774179987),(203,54504919637412299927881261193687015494),(205,9445746396616157946057),(215,8264843959344669401113),(231,963853891261874229),(246,10200981545),(247,115458653790277),(250,95119098552372),(253,92919806599220),(254,125905424130100),(256,95118292983860),(257,125905692565556),(259,125905155432500),(260,774711505958502453),(262,1026915284114505781),(270,720660062952112260),(271,74357498236005667501834391),(273,126455515504777),(275,314474553264290111771061764137),(276,17181909078),(277,139654620700759),(278,14093884498192089227295),(281,77077544414117043620905126),(291,106390084249003342296588320),(294,42374254122180900571708623038769758350),(296,8449545648294411444359),(297,21104030021522241010247460868982374465),(300,8458079279276121550873565743300653),(302,7121222419309793493125),(305,77380661434359820211380431),(310,918838238302544004),(315,108203214755541697383768111),(318,1031448572972048548),(319,141574580437472461531079393268393857777689),(323,9371891827838632796279),(326,77077913371533560258347208),(327,609136323133382041685091147919),(330,1144045712428351679),(331,16980574295),(334,2211030262009598127979195036737580),(336,933445177517486532621052477519),(337,287236245327359959558202499117),(338,111225787599526599590420497),(343,864795044049289269),(349,132503634845841),(354,132504104681649),(355,5192920853160968408155732638793927),(359,9445818439365110792337),(361,77380144848943670346965168),(362,314470925933343368481358725158),(363,8458074325400159676511986035105811),(364,12550823988),(365,12013690932),(366,70126147051750145118994485),(367,74357498236005668642668679),(368,309519165776233357734404456468),(369,103366039732276),(370,103366039601204),(371,97867541938228),(372,846774597487591476),(373,103365100077108),(384,13872496543863264813144),(385,1121528811319713949),(386,32945590051500394952376348),(387,8892393620597372223599),(390,138001394286764),(391,86867928932439),(392,887297097791078546),(395,314474553005990651594350796861),(401,7416329789343385321605),(406,9445746393866841890961),(407,106115557187636),(408,106115557081245),(410,842263300809064500),(411,139100906020916),(412,314474552489441284032781615133),(413,106115557072948),(414,106115556941876),(415,32071459088198018005852615277573046303),(419,103915527053364),(420,309521885637935051961304064025),(421,16979828788),(422,2576168112700238546999185020272672),(423,886468435123296014099766976591),(425,9298010295745312423989),(432,63473212974270073294717581424647970846),(433,106115691282591),(434,140200686117036),(435,106389051217824415880847377),(438,140200551743647),(444,5050877122663260428804862715420773),(447,1783478785128718412),(448,1153058410315260105),(460,309519165702428382435561971741),(466,1459208065542299657),(467,76171440408285519812329668),(474,981897979001733253),(481,7261830583424462606339795325353990),(482,120959769190533),(485,487338518047770322670398552373074110038088),(486,13872496543862459400233),(496,1139534415212847257),(498,596759340149382546285063635079),(499,127008492937414),(501,106694750809236017345388566),(504,7727890247903465320234632484626505),(507,103367843446410118131081241),(511,9408879931166014693577),(513,517283698603256938904181096573890323881992),(516,74357535124984168784773257),(525,224306412503116),(531,12885893145),(532,99135754550050072937701446),(533,7708187196958725059795520710180941),(536,963883583378350217),(537,126459139006569),(538,129661463572743782413180940),(539,119860794851527),(542,9445881516150522241184),(545,108312969576589),(547,138003139313814),(550,309521886338924840862033125405),(551,63477289743554284053985877395667230728),(552,905311496300535860),(553,314474553374984090860693209176),(554,299616552525263439123412410385),(555,124826276857160326758129737),(556,1148550411634647206),(557,129661352860747545828704270),(562,9335183030162929844424),(567,7121298999746992791705),(576,126035128835749417312296977),(584,6815166954715201037145109479039009),(585,711652314142883973),(591,633901168695811224612172914893),(594,1711436585126035516),(595,72845344589573134576918664),(597,138548934615101),(599,314474553190408551085539557407),(600,1148550409083945012),(604,1080987069898621072),(605,120960373203097),(612,9076811512392852275335),(613,1148541614467260563),(614,9076816019291618295955),(623,12617996333166656798742),(624,14093884491595690663998),(625,12618126937555850543126),(626,108313439240333),(631,122060220711062),(634,1013428127551529110),(646,115457101809206639528173615),(649,21104030026474000835185441459411345425),(651,1085494519158907081),(652,1004404982089474194),(659,1022576859644949537476464681022),(663,103364831682612),(665,812122821726039217393512292420),(666,9445746396066401747101),(672,9408884439714182652111),(674,2576175539736601708340870654853168),(682,106389051208818866430148639),(687,106389051190798420002734111),(689,103367843513966311968006217),(698,1153045214363123871),(701,1040455223410417817),(703,13758783636),(704,1044949476249731207),(706,122609976574111),(712,139101174472756),(714,1071984270166769830),(716,140204444623077),(717,127558717841460),(719,2576175538829538377219378900549704),(722,1153060609606557853),(736,15053106167432971141196),(743,126035977494082992298827836),(744,487303957835889037671412652044490075652140),(745,122060220711091),(746,107598678058758090038738980),(747,9076870068535266394247),(748,107599010140684363212816420),(749,16980582625),(751,1121517264769810484),(759,74357461301979076927676551),(760,14020088505353087230043),(763,5030631864259581138656470505128069),(764,9224493539271373480023),(765,87971199082632),(766,14093884498193834369086),(768,13208440776058035019846),(770,125357748543540),(771,6567730009707427373108),(776,16712081633),(777,4685909879623765975069),(779,1080990367828746281),(781,1080990365681393769),(791,1117024662406365289),(794,1080947480969355305),(797,63140865388220205712173265938026971165),(798,1085494517682479270),(800,314474552489441284032781590545),(801,1121520013615366168),(815,61146779985817827149719797685241200684),(819,562189010621888952253021714533380497391638),(823,9445746381771072979101),(824,107599010100150317097787465),(826,33853944789827131569438764),(827,38388006967746293205024816),(831,140202699579596),(832,17114800369),(834,279805582297442755326731616278),(846,136904567349449),(847,16712130662),(848,314473344264638476052802560022),(849,38085258954455229361668140),(858,54504919637412299927809197002109534257),(862,8412661163494734856244),(863,1153045214564720797),(866,9187514498681872695496),(867,37783101318059662709833774),(868,118208238657683),(869,309519165776233375327597371445),(870,28715308972093318854197292),(873,3481959),(876,106389051217824415410790417),(878,9408979023553701093428),(879,9408947495606993559729),(880,1035942826683719814),(892,2576165634402566604937207688192029),(893,1153045213423935648),(895,13208422760010325221414),(896,2535600816101846907796848086925380),(897,37783396443447944108728380),(898,11274821685),(900,37782510954694210417598493),(901,115462211051653),(903,9408852908469007163545),(904,71939388270291888180371598),(930,126035128889807458127020068),(937,1139547611433074913),(944,309520072249205631669158510624),(946,38551688978850972992570315507980083294),(953,9076816018191838306482),(958,116011094409268),(959,126035128849273411609174061),(960,9408852905719489896601),(968,111225344855152482161401903),(970,4990022472863264961729953019347078),(973,1720444884026638398),(974,13208765042928458195045),(975,42373807876991038522765104933537726598),(981,1153061708313116862),(982,7896012694752540540980),(986,1121520015763841193),(995,136904298537032),(997,1139543212715417788),(1006,15100780697),(1008,213858904293420),(1009,218254266122244),(1010,1153027620096827559),(1011,1121520016703480009),(1012,38388006967746293205008432),(1013,60819442221795472521859221434713882694),(1014,15385147571205036466236),(1015,77380661308245835431665824),(1016,1143998427991883804),(1017,123709487816756),(1018,1153027619290603581),(1019,1153058405080047668),(1021,9445602263833949544608),(1022,3547417),(1023,9113718503639753105460),(1024,77380661425339424266764448),(1025,3547421),(1026,1013416029299212421),(1027,3547423),(1028,17531343052985563626119172),(1029,3350821),(1031,3252519),(1033,3350823),(1034,3689754181594427990020),(1035,216060075294796),(1036,217707194990636),(1037,9408947495606255362220),(1038,224854020571180),(1039,106389051217826614903824401),(1041,9371954918371362455710),(1042,123709152592029),(1043,9445881521099398504638),(1044,14020097521899533074524),(1045,111225344855152483302187025),(1046,812122821762973238486863757380),(1047,933445177628180510611306487837),(1048,968387732828315801),(1049,2576175541247426891920734207320089),(1050,7261516148468168042114743429423177),(1051,136904567234708),(1052,871543943390394558302225358921),(1054,1843368),(1055,84122639843460),(1056,3547457),(1057,3252549),(1058,3320765255824928448549),(1059,3252551),(1061,16711950462),(1062,3318097),(1065,1040449725516734599),(1066,3481929),(1067,3514697),(1068,222657145061452),(1069,1085494519158644788),(1070,217709342736460),(1071,38387564200847579227545673),(1072,126035128804232467466305562),(1073,38388006967746293205008422),(1074,1153060609002791112),(1075,314466089676631058707153936406),(1076,36574286151890077655572502),(1077,1108003719121936531),(1078,14020097521898996146268),(1079,140202833862860),(1080,9408852909568585900185),(1082,2576175540340363448195508410384416),(1084,7748766872050815147554488925798470),(1085,9445818456958974943392),(1086,9408974489714014150812),(1087,1026930677478531177),(1088,517250301749860366105474200595580567633966),(1089,107764757241908),(1091,1085493419378811016),(1096,3514721),(1097,68916188110876350577016884),(1100,905311496569036933),(1101,136903627776207),(1102,3481957),(1104,14698127508),(1105,9298194926832661831741),(1106,106389641527148872808505361),(1107,178676679950412),(1108,9371657643955940237345),(1110,127008492937417),(1111,81923415285894),(1112,76171182117838041390915780),(1113,8855337954478413062225),(1117,77380144857964065217847501),(1118,3481969),(1119,87971199107205),(1120,1153061709319733421),(1121,1135012671898640540),(1124,70125999554378543873982599),(1125,986396080735313973),(1129,4482878044082744748514611005898892),(1130,9408969986661927780404),(1132,1153027618150424628),(1133,109962505379892),(1138,9482639885309171630216),(1139,84122639941766),(1142,521353962421429331845390997178438367633509),(1146,725163654659670032),(1148,1031449124137525401),(1152,633898146455049152787792527496),(1154,1049454175321366676),(1156,257520847869503565512575205384),(1158,9297861653862831333392),(1162,8486258962214796730392),(1163,1008911880922538080),(1176,8597128604234179313716),(1184,29319698144468333557448726),(1188,9445872513350320750740),(1192,1144031963700273247),(1201,124827752659750363341840478),(1202,14765039668),(1203,77078356133923174768345140),(1204,1121531563320582337),(1205,1108005919286091926),(1206,279805582297411222430007156758),(1207,136905372475561),(1209,2231322579063421640011813977997385),(1210,72846082571946966780158088),(1211,1153045214564769952),(1212,968358042457407620),(1213,14832746653),(1214,1040455223410835663),(1215,1153054010859167904),(1216,13154541620),(1217,14020088508101261893661),(1218,309521584181288440345229762577),(1219,136905372770529),(1252,138552827412601),(1253,1108009218089869462),(1258,138555176222816),(1261,5756068777312087449624),(1275,1010265461698397453190225461277),(1276,103366958043230825345597513),(1277,8265105220903373578304),(1278,123159664599129),(1279,9187564039927511089359),(1280,131956831363177),(1281,257520848090864494397089906696),(1282,14765154356),(1283,1139547611097391305),(1284,14093884498194169839678),(1285,6383316631413488566420),(1286,98417364869254),(1287,110511187443849),(1288,1080990367828877417),(1289,3416421),(1290,72544035706042199294214212),(1291,12618009843414641926169),(1292,869292595154722868),(1293,1148536116574019782),(1294,3383639),(1295,1121506265894813760),(1296,2089320948503085798949074168365064),(1297,3416445),(1298,3121505),(1299,2535603292888878138225496202870864),(1300,2535603292888878138225496202870816),(1301,309521885785522518650746675232),(1302,118207768846472),(1303,1153061706769506511),(1304,115458989695109),(1305,10268876934),(1306,16711950460),(1307,77077913376038260135559344),(1308,1153061709319864540),(1309,1148539965200285846),(1310,140202162249881),(1311,13208332683068834390054),(1312,3383679),(1313,3137917),(1314,1121531563320606913),(1315,87421443301508),(1316,115462211010693),(1317,115462210887732),(1318,123709488210121),(1319,70126184003803228830482565),(1320,1148557009912430812),(1321,1139543209829195933),(1322,139103322169477),(1323,135800424702085),(1324,1013397337601654920),(1325,869282149525799048),(1326,108203214782563847118823494),(1327,1135030266232430748),(1328,990907379897016372),(1329,120960373170228),(1330,2576175539736011340464121482543136),(1331,1157565308677881920),(1332,1157562001888608320),(1333,33854018585810625662386222),(1334,869283245211238424),(1335,5645379301272462032926),(1336,77076142159802075190575246),(1337,1148557009912299708),(1338,1148557007965921332),(1339,35666890761360860283920409),(1340,2576168112700718175857000131002400),(1341,14130642861308324216864),(1342,14020097521897922011165),(1343,7748321630426986422324),(1344,140204713124072),(1345,64987179143083960426365063),(1346,1157494381789249600),(1347,871556941372119782221796794399),(1348,140754200109225),(1349,140745542008872),(1350,8707894651363880632489),(1351,2393564522011669832017055712854048),(1352,1040457422434017446),(1353,15827743316089871400992),(1354,14130642861308592652320),(1355,1040449724912705683),(1356,945889557857576023181557948438),(1357,136905708085417),(1358,123709488177254),(1359,108203030288100962368938063),(1360,999917328266420359),(1361,2576145825245948775514051426123793),(1362,125909182554260),(1363,869283249036443676),(1364,3002106142924628551719135365234740),(1365,140754200436937),(1366,86321931657268),(1367,106115355779241),(1368,8560226112736668975239),(1369,633883636688441236072824627301),(1370,122060220457095),(1371,106113677393950),(1372,9408947487359112798260),(1373,1144019321397559454),(1374,314473646385435442613838397520),(1375,3023207),(1376,10268876852),(1377,136904097587398),(1378,42540468498610616544782824195403022480),(1379,38388006967746293205090369),(1380,309519166034501308107826266180),(1381,3320765255823988736044),(1382,106389051190796770332639261),(1383,17181909207),(1384,2454463750953809599533818548191264),(1385,12617670708),(1386,10000318516),(1387,2924897),(1388,968384434159108228),(1389,9445872513898734166068),(1390,9445881489758954447001),(1391,14765711508),(1392,1085487370991141009),(1393,702645114753835061),(1394,564564133899063447984381394997),(1395,9445818439363969941556),(1396,9445872497403912134830),(1397,16979828883),(1398,1044947826982305928),(1399,105015844151461),(1400,112713432014995),(1401,9445818439364976550033),(1402,132506252427473),(1403,3449209),(1404,123709890871500),(1405,15101305038),(1406,3383655),(1407,1153054010859249824),(1408,64987179071021967939264551),(1409,574473094121338893473657421877),(1410,222105241501740),(1411,2576175541549990419747866755711056),(1412,5756068781163868618805),(1413,1144019321397502110),(1414,1022569908321500267456127115302),(1415,1139532766213980294),(1416,119860861976724),(1417,3137893),(1418,12885237785),(1419,869281050014056500),(1420,309520072249205631669158674492),(1421,9445881489758954430617),(1422,968358042658717828),(1423,118207768879236),(1424,8892235973167320187016),(1425,1031445275578392782),(1426,3121529),(1427,103365100068916),(1428,112713432014996),(1429,106115557081140),(1430,905329638242435217),(1431,1153054008711307421),(1432,135254830145686),(1433,869298093920936096),(1434,761196308493181061),(1435,1044961022799585444),(1436,711652310518341665),(1437,3449175),(1438,21103786600412696970201225015555588135),(1439,3449161),(1440,2109610787560546446077945300156424),(1441,2109610786955935926285395525107720),(1442,2109610787560398836092710112460808),(1443,9445881522749001547998),(1444,103366039642164),(1445,76171182117838041390874820),(1446,139100905914420),(1447,9408979014206107541697),(1448,8412661166796424061076),(1449,9408947489558740263112),(1450,2535603292888472287334577115463712),(1451,15200680133768086650940),(1452,9408965510005369061569),(1453,1135037413527748797),(1454,135802303840308),(1455,9335097462319832735945),(1456,8892344063958369771656),(1457,2576175538829538359203331123642448),(1458,1062977070778040389),(1459,3514711),(1460,1157565308947333161),(1461,14020097521899197399100),(1462,2535588435190149223542019976560672),(1463,2535588435190149205523222078160925),(1464,131956697178221),(1465,106389641527147772021833753),(1466,2535603292888472296343975930331168),(1467,9445818464106941382829),(1468,240188780772721991279255486486),(1469,633901471333153050184327495884),(1470,140204578291884),(1471,1153027619291390109),(1472,616566683378437520299866595528),(1473,139103724306485),(1474,633901471333153050184327233708),(1475,1376352),(1476,3449191),(1477,126457259958377),(1478,99136086609449551411879961),(1479,14020088509751603462227),(1480,126035128889807458127282244),(1481,5192893615155299808378178881724585),(1482,2292184664666116030829683314130976),(1483,2292179711696774792755625400336416),(1484,874019823727242252231819968580),(1485,1157562001888608368),(1486,9187514500331408646344),(1487,97868145918004),(1488,12885336089),(1489,900799097895395409),(1490,8523409191831168762004),(1491,77078356178959722744570049),(1492,864776896871931929),(1493,9076834030390988882087),(1494,106390084249006641569308697),(1495,77078245480485829578571935),(1496,314466089824209518745889587232),(1497,9445881522749001547966),(1498,86867257270295),(1499,9482513769126442344500),(1500,106390158035979637335777305),(1501,1044961022799282309),(1502,108312969494662),(1503,8117414157133750182035),(1504,240188780625143531241661005846),(1505,125908846616709),(1506,1144037465621373086),(1507,1148557009375387855),(1508,76473745654672370307825840),(1509,38388006895680449608409117),(1510,1153060608935755995),(1511,14020088513050473570349),(1512,279805582297442758076450619465),(1513,905316444572688532),(1514,96718234826099057001496593),(1515,7084252354570109820981),(1516,103367696007569365969592390),(1517,314474553079800153585719427120),(1518,14430011540),(1519,140204713058509),(1520,14093884498192089202719),(1521,9445818464106941358256),(1522,9445602264932790034577),(1523,38387490413869084560539692),(1524,9408924967162288283820),(1525,106113879220276),(1526,103367843513964111937658905),(1527,108203214782563847118676038),(1528,1139543211641413806),(1529,869281050014154888),(1530,9445602264931716177972),(1531,139101174472878),(1532,869281050014056581),(1533,125355601207437),(1534,9445872513349582290996),(1535,812122821762932697843678519313),(1536,1153027620096696465),(1537,140754200363223),(1538,1040455223679312073),(1539,66497856833787026402869393),(1540,8560320688878599569460),(1541,9445881520549575532763),(1542,136904298913985),(1543,38388007003775639510253630),(1544,3121509),(1545,314473344264683517546634403869),(1546,135254360244374),(1547,77077322904563871630131252),(1548,14161068164),(1549,1035941177416278183),(1550,136905708314825),(1551,8322490455),(1552,1121518367435563140),(1553,9445881522749001294014),(1554,1135011021691519029),(1555,136904768757953),(1556,108203214782563847118823462),(1557,34156250045217882449068076),(1558,91819959591047),(1559,1589839395187032124),(1560,14020097521899533074492),(1561,886400735498763035596462563366),(1562,13134644792563942072388),(1563,9445881489757880590388),(1564,9445881510652762874046),(1565,108203399286036679835312198),(1566,97867541979188),(1567,106390158035981836895903769),(1568,77380661402831324217852123),(1569,12885893161),(1570,9445881522746920943823),(1571,9408979025203304317148),(1572,136904097628375),(1573,38388007003775639376035900),(1574,106389051190797869844267039),(1575,9408979023553701331164),(1576,16644571177),(1577,1139548159779283132),(1578,9408623198495705374772),(1579,14765236371),(1580,314474552710815725917550682143),(1581,103363288014900),(1582,1035937873579024425),(1583,110512194084916),(1584,314474552489441279634735104029),(1585,9445872513900143747260),(1586,9076843046387410083975),(1587,16712007895),(1588,4204037599480646630904705795870343019765563440),(1589,115461875507252),(1590,16643530793),(1591,117658348609669),(1592,1080989266169765993),(1593,125909182669001),(1594,1117010368754556953),(1595,968380033428299912),(1596,87971199107124),(1597,13577312602188096593959),(1598,113643491687329514616717385),(1599,124807187562548),(1600,812122821762932697843544301585),(1601,124805576818740),(1602,118210654576692),(1603,1135037413527888044),(1604,8560320698770512724020),(1605,77380661420849018577494191),(1606,1085495067304075400),(1607,314474553374930035568724746310),(1608,77380144857962415681773744),(1609,1711436585125765173),(1610,115457101809206639326847023),(1611,2576145825245690521095919175467039),(1612,2576168111189302646921681460396064),(1613,9335174030108284944436),(1614,16643432489),(1615,1148541613930717359),(1616,135802303709236),(1617,1148550411634614491),(1618,139642339319839),(1619,106389641527147773028917327),(1620,131956697145449),(1621,1026930674324349033),(1622,125357748330601),(1623,1080990369707925609),(1624,138553766912117),(1625,9445818456959444811983),(1626,1148550411231920335),(1627,990876039654703156),(1628,77078282337941882249027756),(1629,633901773896658357116427010258),(1630,905329639316234393),(1631,2454463750954141690464541191045137),(1632,1040453574142926980),(1633,846766900167876660),(1634,9445881516149313994911),(1635,1148541614467727495),(1636,68916889154713392757547060),(1637,126035128867289459990429732),(1638,76776087731468377948741702),(1639,716156463324733492),(1640,77380587620358628872519732),(1641,77077913376038258994585776),(1642,8412616109905939562548),(1643,106115355779217),(1644,869298093987987519),(1645,87971467567240),(1646,123709756219444),(1647,84121834528820),(1648,7932901679850289528979),(1649,968384431541919879),(1650,106113676836880),(1651,2576175540340474259280834415018016),(1652,1117018059497611305),(1653,106390158035981287140098077),(1654,633902378470248625024578281678),(1655,106115690905630),(1656,1080994217999442092),(1657,871586562342371328102878609440),(1658,3610635377484837824569632715669556),(1659,106389641527147773028458513),(1660,7674777890300112208007),(1661,120960373202996),(1662,140202162643145),(1663,139103053660364),(1664,1153061709319618748),(1665,139102315454665),(1666,1022576860013929463193937829926),(1667,9408924968812025708745),(1668,13577871053491706593360),(1669,14093884498193632993367),(1670,107601666525879120920616996),(1671,106389641527147773028835360),(1672,14093884494344268242975),(1673,9408974522701711638676),(1674,14020097521898996146236),(1675,14020088509750529458235),(1676,14020088509750529450013),(1677,1044949476249239685),(1678,9408965508355497582782),(1679,7748791630851748451635522590867503),(1680,1148557009039663292),(1681,9445818463005818880111),(1682,1121522216397709481),(1683,14020088509750529368109),(1684,14020088501504192159789),(1685,114861087508177387602452557),(1686,8228216236355917185054),(1687,108203214755541699262603271),(1688,108203214755541699464142895),(1689,8781695141206178209927),(1690,118210654445701),(1691,574473397017020715467392753717),(1692,141295566585920),(1693,63140865403075486146672815893079564334),(1694,309520676712101926535529283616),(1695,120960708673605),(1696,122609975935006),(1697,812120101089506725772310945817),(1698,7748752016770491319457928652120096),(1699,114861087508177387602190381),(1700,120960708747316),(1701,13171547294508356771932),(1702,874017103607259134218628964361),(1703,76473450488747290592059524),(1704,5172638446277990141194655717916862),(1705,1040449724912705671),(1706,20771479603946580317182993916293070916),(1707,103370942566972344440119369),(1708,990910128676118580),(1709,5172623587974540044265836049186988),(1710,106114751266832),(1711,14093884494345342009403),(1712,9298167939327006572692),(1713,106390084249003342497554457),(1714,77078356138423477672861748),(1715,1044945627757215825),(1716,1148557009375043636),(1717,968377283910877236),(1718,1031438677367398553),(1719,871547570758171728896317431833),(1720,968380033428299924),(1721,37783433336941040001228877),(1722,8560329699926614810760),(1723,132505782591689),(1724,1026936177184374916),(1725,314474553264218049226603929629),(1726,106389051217824415813804064),(1727,77380587633869974691758132),(1728,74357129229057800495366290),(1729,14094316844858378952807),(1730,2576175539736011340464119670374431),(1731,1824027674583752780),(1732,126457260597391),(1733,111225787599528250737033264),(1734,13872496542763149090889),(1735,137999716352052),(1736,136905372655809),(1737,1040449725516685447),(1738,129660873245406027023900689),(1739,905311496703254663),(1740,7416311780993062330500),(1741,981902929958609095),(1742,13614134027244725207072),(1743,136902150586440),(1744,118210989957172),(1745,9445872508949119631412),(1746,8892375589155761168519),(1747,122060220211335),(1748,77380661402831324217827543),(1749,1153058410315161801),(1750,7674750867053080666247),(1751,7727890247903576009709022910128169),(1752,14130777986341253455932),(1753,14093884498194169970782),(1754,77078319244940828349309135),(1755,86321663099012),(1756,62870636662092569238446220),(1757,97868213100596),(1758,140204444623080),(1759,1067478469435760772),(1760,112713432015001),(1761,10537312390),(1762,7674638256168252850309),(1763,77077913394053208803508400),(1764,140202431144134),(1765,2535600813381616266739538607964192),(1766,1076486768202145926),(1767,103366958002694580072947734),(1768,13909281932424078098464),(1769,125908175888532),(1770,2535603292888878138225495933976605),(1771,2535603292888878138225495933952025),(1772,136905372795073),(1773,136905372541121),(1774,140202431144086),(1775,110511657312409),(1776,38388006967746293205286972),(1777,633902378470275652120437309614),(1778,2576175539736601708340871393149008),(1779,139104932864215),(1780,126458199482487),(1781,17114800353),(1782,702645111263600673),(1783,905307647540011140),(1784,905311496300437556),(1785,77380144799410672321093833),(1786,115457101809206639527968799),(1787,9445872513900143747292),(1788,314474553190431069633096441885),(1789,16845930644),(1790,1148550411634352305),(1791,314474553005990655443782287404),(1792,123709890969806),(1793,17114800321),(1794,8301940162807540523060),(1795,2535600813381616266737337235669021),(1796,9445881510652964200638),(1797,120960373014580),(1798,8486529178192438960152),(1799,1035953266741813289),(1800,13023946316472826789976),(1801,9408979023553499766974),(1802,113643639274794003492175945),(1803,299617157098894243277373513760),(1804,720660062750679092),(1805,139104933036225),(1806,999917328065093779),(1807,139104933036273),(1808,111225344855152483302383633),(1809,74357424376962982666748038),(1810,9187514494832574906515),(1811,87421443276945),(1812,1008889885857685557),(1813,87421443252359),(1814,2535588435190149223543669781094432),(1815,7933032307332046069895),(1816,115457101755155197662339103),(1817,8855513613009849483408),(1818,12986944727638752878617),(1819,106692315812004387575529560),(1820,968361891083649159),(1821,106389051190802268293767200),(1822,87971199090823),(1823,636377956280511527815711629504),(1824,170160791926406762045179126039182974386198),(1825,9408924951216752156825),(1826,314474553079777631738687561757),(1827,8412517030714137411636),(1828,9335178527112722612397),(1829,786473),(1830,8892375604550803234868),(1831,9408852905719422787737),(1832,136905371926630),(1833,106389051190802268360810527),(1834,1062977070912282788),(1835,8892235973167320187033),(1836,1031445274437034036),(1837,8117513251717976735796),(1838,1031427680103465012),(1839,887312490618208308),(1840,14765711556),(1841,140204444410049),(1842,140204444549313),(1843,106692315812007136153272408),(1844,140204712665245),(1845,8117513254467359785012),(1846,139104932782273),(1847,1139534415212519476),(1848,70126147096801535897665589),(1849,1842020078028251140),(1850,9445881505703013900445),(1851,87971467567254),(1852,7121298999747663880337),(1853,9408965514402811355326),(1854,125908847050953),(1855,120960708714548),(1856,1121523861571182644),(1857,77380144848953015792959657),(1858,107598678099293235598630948),(1859,309520676712101926535528972310),(1860,9224480049372071608498),(1861,14765670533),(1862,633902378470167539337678536756),(1863,596740298018057497146769309749),(1864,8560320698774203703348),(1865,7084410015748688412725),(1866,9445881516150320775343),(1867,116009483796532),(1868,106389641527148872540086289),(1869,9445818456959444811977),(1870,120959769223301),(1871,1134990677303566389),(1872,702645112874115100),(1874,9445881521099398504670),(1876,8302025743298712903840),(1878,114852638899398225093468189),(1886,1148557008569901247),(1887,1062977070777835684),(1889,1108003719927685270),(1890,136904097587350),(1891,140204444623049),(1893,14094540948),(1894,1148544913002610895),(1895,1148554808607236246),(1897,115759001155155279460712518),(1898,136905372795105),(1900,135254830145734),(1901,1108007568553951367),(1902,1080994217999245484),(1903,999917328669024391),(1904,999917328669073543),(1905,136904097587335),(1908,9335137999112780685444),(1909,633902378359608698477062373582),(1912,139102650998985),(1913,106389641527148872540037137),(1914,139102315061401),(1915,139102650605721),(1916,7121289985950399856799),(1917,8892375592454497796232),(1920,8560329692229227577479),(1921,138003609215111),(1923,1013428127148531847),(1925,125908846977172),(1928,125907571515539),(1933,1153061706366836926),(1935,9445746397715199697049),(1938,1135039063399170237),(1939,1108007568822427783),(1941,17114800360),(1942,314470019017617729175188652064),(1943,139104932995273),(1944,120960708747417),(1945,77380661380308926490812592),(1947,9150634525732254580777),(1948,8560329696078257004680),(1949,8228180212511533465736),(1952,106389051208817217095589917),(1953,609136020754357694537387278470),(1957,125908847091913),(1958,1108007568822427798),(1959,110511187476613),(1960,1139543212245459092),(1965,17114833145),(1966,1139547611433148617),(1970,108312164221061),(1978,14020088505352482988085),(1979,10201079861),(1980,135802840621203),(1981,123709689569481),(1982,1080990362527146057),(1985,106389936675054052161806368),(1986,106389051217824415410806801),(1987,131957436235919),(1988,255046176938117856474140295190),(1990,2292169806060655839924442538180616),(1994,9445881516150320652447),(1995,140754200338601),(1996,9445872482559229943961),(1997,125908511432852),(1999,1153061705090981983),(2000,136904567349417),(2001,9445746381771072995481),(2003,13134545706772720951337),(2005,5172638443557316751253578446143660),(2012,314474552969101674194794111049),(2013,5192923331761425220952177470046368),(2015,761196308224704645),(2016,139103322169492),(2017,13245334269153927553118),(2018,3320765255824928448516),(2019,9408979023553500029150),(2020,1139547611433148585),(2021,106390158035981836896362576),(2023,12986944728738331992096),(2024,2535581005434293326934769056317472),(2025,761192459464155268),(2026,136354877857879),(2028,13208364209366677250121),(2031,2535581005434293326926520235851801),(2032,1013416029299310728),(2035,1080989268317249641),(2036,2535600813381616266737337705431069),(2037,2535600813381616266737337705422877),(2038,4624919264543238402428341316157472),(2039,9408965504507206557855),(2040,15301812341),(2044,16644751479),(2046,8265145769249180598430),(2050,111225344855152481960271920),(2051,8296352310013491277394380142559236),(2052,720660063086321799),(2054,14093884496543895789647),(2055,812120101089506725772176728089),(2058,14093884498193834369118),(2059,1819524072808636460),(2062,124826276857169123925016614),(2063,6936696433977169444957),(2064,108203214755541699262930991),(2065,106389641527148872808988745),(2066,106113409425558),(2067,74357129229057799958372487),(2069,114852565098911131977130029),(2071,14020088509751603200059),(2072,14020088509751603241019),(2075,13577312604388730724423),(2076,1008889887535661109),(2078,14093884494344268259387),(2079,1148550411634647238),(2081,9335137994714801275044),(2088,869283249036984348),(2090,1157565304919687264),(2091,8855473093258928529472),(2094,1085493417432424617),(2098,115457101755155197461012511),(2101,1085497268072390820),(2103,9371594577066536214561),(2105,7121298999746992775313),(2106,10201538625),(2107,1139543212782469326),(2111,77380661420849020725223623),(2118,6494042136800291659911),(2119,58337533773424132162265223),(2122,1013432526336262303),(2126,8486204919017993150497),(2127,2292184663456931943283924251574304),(2131,74357830281905344559308966),(2133,16980336836),(2134,125732085665565219805011990),(2139,1144036915261579422),(2141,92919001399433),(2143,1044949476249239621),(2144,139104932995304),(2145,139104932995241),(2147,279805582297415733729370046486),(2148,9482747976646218530880),(2152,9408965512752537133215),(2154,963878632757076101),(2157,70126184003803232857030790),(2159,77077839584549018143350918),(2160,1112516666678870180),(2161,2535595865248236584062326535585824),(2162,126455716831366),(2163,13577600837514064363600),(2164,136905708314793),(2165,14094388902452416749655),(2166,106389641527147773028409361),(2168,15436013655),(2171,13245334264205454065726),(2172,111225344864159682556985361),(2178,1153060609606402205),(2179,9445872497404247769248),(2180,136904834941028),(2181,136904834842696),(2186,9150666049822886010953),(2190,7121168344774290382871),(2191,11275280437),(2193,8855464099249048592480),(2197,716158662683459716),(2199,77380144848956864553672879),(2201,38386715538020300755558444),(2205,720663361822556292),(2207,1842034374364053553),(2208,1035953272043544681),(2209,1035953269896061033),(2213,16980353230),(2215,1139547611433074881),(2219,1044961022799741061),(2221,127008962584740),(2224,1008911876090142745),(2225,136352327180313),(2226,1026935627428962436),(2229,125908712800453),(2230,1008928926440464542),(2231,103367843581520306378563606),(2232,1085491219885859022),(2235,12885893173),(2237,10201538613),(2238,139650795937950),(2239,105563585749045),(2240,105565935476894)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743052 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x108a6d6cdad1829 0x3a2c58484f5004e 0x9e52684c30e26 0x2c22751d17b132d) (w 0x130c0138b311d16 0x3c1c56a8f070a9e 0x9b422182e29d4f 0x369402186e90172)) (q (w 0xf646d3871909de 0x2c05cc4a90992 0x3a6c2de87d703ca 0x3a9c2a78a4d0952) (w 0x281426184d11b42 0x2bf442483ca84db 0x30d46b98897102e 0x5944cc875f142a))) (q (q (w 0x15bc2b385c7084e 0x26444ca89191296 0x1cd44cb8caf1336 0x2c6248cc70992) (w 0x1344502839f04da 0x130c1f784db1b42 0x293454e85ed1e96 0x47a136cea70a9e)) (q (w 0x2b8c0138b31018a 0x9b62a78ea704da 0x47c4e58d9b09e5 0x2e40f243cb8992) (w 0x12a474d85bd0fae 0x130c2688e8b149a 0x266c50a89988173 0x110e1cf84730bda)))) (q (q (q (w 0x27c42ec8b132029 0x17544c8456793ba 0x26622b7c8e91426 0x159c658856f202a) (w 0x159e17181eb1336 0x265422184170c12 0x92c1858edd0f1e 0x159a221c39f029a)) (q (w 0x7940b28995071e 0x1ae4124828b0136 0x66c75487110c12 0x146c2118f7b1192) (w 0xf402180b90886 0x2c1ec816109d6 0x3a2c2688103073e 0x1c4c38c87470e96))) (q (q (w 0x17b47a584c30796 0x2e61368a4d153a 0x108c2b880271e99 0x2450280c509ea) (w 0x3c1c56a4027949a 0x594745810282cb 0x9e26180270172 0x39c005811902c1)) (q (w 0x3a8a05cca4d078a 0x2e401387f30e8e 0x584264800a82c3 0x2e40138e9d01d6) (w 0x130c2698a4d0986 0x108c3f38996804f 0x2e6013853b0a62 0x3ae3eb82cb1d05))))) (q (q (q (q (w 0x391a004c0091cbd 0x245ad842701d6 0x14f475180b91232 0x44c2e987e7000e) (w 0x366c2bb84d51f36 0x14c421184f5018a 0x2626180270a76 0x26544cc8d4b1869)) (q (w 0xe7c05cc99b1322 0x3e6c26a80091326 0x33f427a897d018a 0x14f428e84c30846) (w 0x26013853b0a62 0x3162088da7115d 0x3ae26183ad1ba6 0x2e2062c4cf0189))) (q (q (w 0x13541cf80eb19fa 0x25f406289930986 0x108c7bd8d9b0aee 0x14c429e851d0986) (w 0x2e600480270a76 0x47c01e8b611079 0xf4427a80b90012 0x314524800a81d7)) (q (w 0x3c1c062c3d10986 0x12a4004802701d6 0x312075c5770172 0x9c2bb80eb1dbe) (w 0x108c05c84a90012 0x2601385310a76 0x31e2013c72b18f9 0x2e60e48df11b32)))) (q (q (q (w 0x2e4468c80151011 0x3163328a231996 0x3ae3d283890f5d 0x1e920b0c1dd0961) (w 0x5963a5876f0b06 0x1f2c52a8ee9018d 0x174c17340c78012 0x7960ef8e188337)) (q (w 0x1fba136c71905cd 0x234c0bc43898af2 0x21c20bcc24b0682 0xf2e2bc87810872) (w 0xeac33d86490bc5 0x19c08c81328757 0x8601080908267 0x1354012826b0411))) (q (q (w 0x1c5438b90e10bc6 0x19440fe85ea8123 0xadc0ee83928887 0x13264988758856f) (w 0x13ae3248d770831 0x17f227ac26d0ead 0x2cd46bc45679b62 0x1c5c482456f81e6)) (q (w 0x2b043ab875b09ea 0x16f60d08c6089eb 0x1d5a35ccc6f117d 0x9b456246e98f72) (w 0xb6411947119b1e 0x1f2e3c3868a8467 0x48a3f3caad0275 0x3cc6e9412383a2)))))) (q (q (q (q (q (w 0x17a4138802a83a3 0x32744b0402b840a 0x1064138c64d040b 0xeb47888a0f1ada) (w 0x4bc3e582e88bd3 0x3c2c01585e9040e 0x10741ea8a330016 0x192420887210e4a)) (q (w 0xeb47888a0f0832 0x4be56081368057 0x130c01583ed0092 0xeb420884190c6e) (w 0x2662015cf11141e 0x25c22f4c9330652 0x81401547cb993a 0xeb46b684190c9a))) (q (q (w 0x1f2a015cf11141e 0x3dc73882058c9a 0x10e42a647cb875a 0x1fbc3e58f0a8fdf) (w 0x1f2e262802b1ef6 0x7e46bb843b0d15 0x1c841d6827d151a 0x26a213ec02b098a)) (q (w 0x3cc41b870517e6 0x9f47888a0f0f96 0x10ec21b427da23e 0xeb43288a8d082a) (w 0x3c4450784c50e42 0x2d7c21b47058056 0x1b523e5c721082a 0x202634885591b3a)))) (q (q (q (w 0x250c0da88498552 0x274c4f589e51216 0x1f2a457c98d12e2 0x283c1d6827d04e2) (w 0x1c1478884c50056 0x27cc5b48b4684e3 0x25c428e854b115e 0x1e9440489f284fb)) (q (w 0x28644d487df037e 0x1474239827d0fde 0xaa44f289d3131a 0x9f64b889eb1216) (w 0x22447e5906f1359 0x13ec3a88ad1119e 0x1fbc3948a19122e 0x1474239800d1332))) (q (q (w 0x1f7a154cde9131a 0x263400687ef1432 0x18dc13e82a90f4a 0x117422f84150c12) (w 0x108c24a8461092e 0x39645608439106e 0xac7bd870504e2 0x1c9426284c3141e)) (q (w 0x3c441d687170e3a 0x3dec67c84228057 0x39f41d68c730a76 0x1c2c788800b00ce) (w 0x125c67c42718056 0xaa631b8f0084fb 0x10448a5850f0fdd 0x4641ec8e2f09de))))) (q (q (q (q (w 0x2cc121446180ce 0x12402584b70272 0x35b420a8a5f0872 0x447c047c651011e) (w 0x2c138806718d6 0x74473e870b1e22 0x23a059c3ad0056 0x3c44005827100ce)) (q (w 0xac0e88e7d0e16 0x25442de408f875a 0x250c4f8895b13e6 0x1f7c6d58c4113a6) (w 0x143c60e8b2d1c56 0x452c25b8423074e 0x31ac202845d0092 0x9c423080670552))) (q (q (w 0x7443858f110016 0x10e423980b3075a 0x10520e8c02b1cfa 0x19c63581d1040a) (w 0x1c2c788800b0166 0x74604783ad0056 0x23c0e882050831 0x3c4400580670166)) (q (w 0xac38583ad18d6 0x2ce6f78418811f 0xac3858f110015 0x2a243758e8e83a3) (w 0x2443ac4205a0ba 0x1c2c0598c6b040a 0x1054025802b1e22 0xeb4047864900ce)))) (q (q (q (w 0x45da059c1d1132e 0x12c0158c6b1cae 0x19c0478649082a 0x2cc88f80b3075a) (w 0x2c1d6802b18d6 0xae788802b0e16 0xbdc19489db16d9 0x13ec7508e9f0e5a)) (q (w 0x2a244cb9039039e 0xac54686630dc6 0xeb425684a908e6 0x2ce60e8996811f) (w 0x2cc0e7c02b22f5 0x2c24277808f0e2a 0x14dc6e9801900fa 0x125421184c50a1e))) (q (q (w 0x10542078439095a 0x1474324802b075a 0x2ce3eb8b92811f 0x78c6e9801900f9) (w 0x5b405985c31a6e 0x12a4324802b075a 0x374a03ec7d7110e 0xeb403980191a6e)) (q (w 0x2ce11a82088033 0x5b60e7869d132d 0x74620e851707d9 0xfb452f807d22c5) (w 0x24a40b6808f00fb 0x3a22102c1cf0056 0x2994506899b0e92 0x144427e81b11ba6))))))) (q (q (q (q (q (q (w 0x2bec21189d3098a 0x1cc4194820507a6 0x23c0e8851d13e2 0x271c4a1802b1252) (w 0x1bc20e8c16d039e 0x119c86d80130166 0x452c5c18d77004a 0x7448558f510cf2)) (q (w 0xac0478649075a 0x410c03e402582da 0xeb4494802522b6 0x5b40e7808f0056) (w 0x1f440488380804b 0x19241d683ef0f8e 0x19e43e286ec80fb 0x101c233807d14be))) (q (q (w 0x9406090db07da 0x19241d6808f02da 0xeac443854c804b 0x3d4416e872100d2) (w 0x1457188cb1ba6 0x192401583ad004a 0x131c8ab8102804b 0x9426884d90e42)) (q (w 0x96324802b075a 0xeac0348efb0845 0x1c842628e710016 0xeb42688bc318ae) (w 0x94203ec0250c92 0x108c738800b092a 0x23e32483ad098e 0x24621184951561)))) (q (q (q (w 0x2440478db71ba5 0x9403e85490a72 0x13aa047c3ad0c92 0x1f429c808f0032) (w 0x6632483ad004a 0x1c840488e910015 0x3fc5948dd31142 0xeb400c89810c92)) (q (w 0x644c0800a804b 0x12842c0407d875a 0x1c84525408f8122 0x23c03e40919d22) (w 0x192400c8091075a 0x2ce17f896080fb 0x276c27d872915a1 0x247c490892b122a))) (q (q (w 0xac4cb80b302db 0x14748558c73004a 0x17242c084ad08e6 0x2c38a8edb1ff2) (w 0x143c4c086490122 0x13141d6801909a2 0x37a40b641cf80fa 0x2632059c0b302db)) (q (w 0x1b9c12141d1976a 0x10402581cf0886 0x2c2c087150eb2 0x192400c89810122) (w 0xbfc0b641cf875a 0x10540348961132e 0x172476d8759039e 0x31cc012802b0e2a))))) (q (q (q (q (w 0x1344287851d2156 0x16042568473098a 0x2604048807d0016 0x5b61d686490032) (w 0x73e1ec8da70829 0x2cc1ed8d330551 0x1b8c55581cf132e 0x2cdc2f181fd0db6)) (q (w 0x160423984ad02da 0x2c268851d0a1e 0x1f463984c52156 0x644c080250122) (w 0x66324802b075a 0x1c9a012c4c50845 0x1ca43bb407d85b6 0x2ce07682e68123))) (q (q (w 0x5b63c2912f1699 0x9f20e7c6af0de1 0x290454c406380c6 0x3b40054205943a) (w 0x30ea104cf9b1b42 0x8d6252877b0d86 0x287457e8bef09b9 0x9462ab8693078e)) (q (w 0x14943358b8f14ed 0x156c27e8fcf144a 0x9f62ac815884e3 0xd9a154c3150b9d) (w 0x2a5483242dd8916 0xe063a18c4686cf 0xd21d3c50110bd 0x11dc367403b8076)))) (q (q (q (w 0x347c63d86fe8757 0x290457e86910e7a 0xf4e46688bd118a 0x13b42dd849f086d) (w 0x3045ce43ed8e3a 0x101e81085d0880b 0x124a207d17d0729 0x353c3c54437800e)) (q (w 0x7ec175443998c6 0x118634784708887 0x107400b80a1049d 0x2863418422802f) (w 0x5743c6814108c9 0x71c04c41418a7a 0x378c157878c8133 0x3f0c300415d8ed2))) (q (q (w 0x1d403b8036855f 0x1e2c678878c88cb 0x1b4030800a88e3 0x290c116447792c2) (w 0x13fc01344939a2a 0x15842828c0e892f 0x12866498b04893f 0x12de2ff90df0c05)) (q (w 0x131624781b50b59 0xb921b8c6b306e1 0x335c5f244dd8b22 0xcbc0a880d289d7) (w 0x39fc72f800b067a 0x14465608d71190a 0x143c65085910a99 0x7840208da7182a)))))) (q (q (q (q (q (w 0x46471e8137204a 0x39fc642843f1582 0x392c05489608a2f 0x14445188fe10a77) (w 0x263456084c30a2e 0x16f636e89668b03 0x3102122c24512c1 0x17463a58be91872)) (q (w 0x164453a84451a41 0x18de6c787a68bff 0x2582324c72305c9 0x337c28841fd83fa) (w 0xb9a341c98d0a2e 0x2632361c0e505b6 0x263408c85111b42 0x266a097c683025e))) (q (q (w 0x252c28287a9067e 0xe0c4c5826d1b1e 0x35ac2888029176e 0x143c0cc8c850a2e) (w 0x31dc09d8d6114fe 0x167473f84c3162e 0x22ca19fc7290eea 0x2b0419f43839746)) (q (w 0x16044c68683025e 0xcfe3e68da2825f 0x39607282db09b9 0x35aa2c0c2071985) (w 0x26642c88ac10a2e 0x3f4a097c98d025e 0xb645774683917e 0x144236dc39d072e)))) (q (q (q (w 0x4bc4cb45118a2e 0x2b3c5db8c84825f 0x4be4c6812f0a22 0x13ca288c1dd2011) (w 0x46409b80410efa 0x1b8e158908c8a2f 0x303a373c1c90a5d 0x4ea375c4fb0ab2)) (q (w 0x1c7c17246ff98b6 0x93c64583948e0b 0x774228472386ca 0x22942d3890b011a) (w 0x6842948ccb1116 0x33a44e9812f0ab6 0x277433280a912c2 0x5c40aa8cc88efb))) (q (q (w 0x1e9e701899682ab 0x1bcc8b6845f0965 0x17544ab47c781d6 0x3fb4463855b1426) (w 0x1cec26d84fb079a 0x220a1e6c98f0e52 0x6640f583cd073e 0x25844c886a52286)) (q (w 0x1f04391820303ea 0x12c40e4870505b2 0x1e9c0978c171692 0xbac65086dd1332) (w 0x1f2e2948932879b 0x266425881d5079a 0x305c4c78ca10dba 0x1f1c2058882879b))))) (q (q (q (q (w 0x9ac1e686ef0de6 0x1f0416281c90e46 0x4bc26d84b102c2 0xbac60b87051942) (w 0x135a1e6cb4905b2 0x231c28e8a131a1a 0x1cec27d83011552 0x26543e3c98f0817)) (q (w 0x80c0fa8c711322 0x305c054483783d6 0x253c4488e9890bf 0x385c467802b11fe) (w 0x102c06787511322 0x18b4394873b09f6 0xadc0f5898f0817 0xf3441b8365049e))) (q (q (w 0xb640978c170e4a 0x258417587a71692 0x1ebc2a7899510be 0x3284097883706ca) (w 0x1c941758c170e0a 0x220e1e687a71692 0x5c45058cd70041 0x1e8c8b685190726)) (q (w 0x9a40bc40218ff6 0x75401087af06ca 0x1c14650812f09b6 0xb6c16c82eb182e) (w 0x3af470940219692 0x20dc1b2417992ce 0x26643928c17025e 0x1e9c5a483cd02f2)))) (q (q (q (w 0x220a134cca105d6 0xf340bc89990042 0x1bfc00540219942 0xb6c0a98a71022a) (w 0x1c146508baf0392 0x2a412f82d10512 0xbac73c83cd182e 0x842378b4905b2)) (q (w 0x634098415384d2 0x82c5fd8c5b02e2 0x25ec8b584d682e3 0x163c12f815302e2) (w 0x724054846f175e 0x328413487af0042 0x1c941758c170e0a 0x97c71940219692))) (q (q (w 0x2a41b5846f1cf2 0x2d2416c82eb182e 0x29820a9c021079a 0x5c62f18b4b088a) (w 0x263c4a58cf711f5 0x5c48b5851b0a3a 0x19843a888cf1122 0x1cec3a7802b011a)) (q (w 0x82c30d89990e52 0x397c6354171800a 0x53442f899502e2 0x1edc3d0839303aa) (w 0xadc359828b0d6e 0x1924650824f0e46 0x4bc1758c170e0a 0x2d2416d82d90e4a)))))))) (q (q (q (q (q (q (q (w 0x54c01083cd0f4e 0x16f441b89988043 0x4bc010814d8406 0x1c941758c171942) (w 0x861e687a71692 0xf34010814d06c9 0x305c3d38b490e4a 0x861758ca1025e)) (q (w 0x265a0a6c00d025d 0x26640a68ca11c36 0x1c9465084c8829b 0x3044c941539692) (w 0x3740bcc99702e3 0x89c885418d825e 0x1cfc54d89610eb2 0x1564650817102a6))) (q (q (w 0xac3be425f825e 0x97c4ad89431372 0x63617581eb031a 0x263a12fd0e912c1) (w 0x844ca899b031a 0x1f1c4c8418d829a 0x2a45a48c710e4a 0x26540c682eb03d6)) (q (w 0x102a134c12f029a 0x7744cd898f0ab2 0x258439282d90ff6 0x26541348e5d05ca) (w 0x1dd40c6874f0fb2 0xbac0f5812f029a 0x110c10e414d8042 0x5520c6c0a503aa)))) (q (q (q (w 0x5560ea82eb17f6 0x6340aa85810439 0x75417280a505b2 0x1eb417240a5829a) (w 0x4bc26d8e3d026a 0x29637380a503c2 0x264c30e86eb132d 0x18cc853414d9316)) (q (w 0x82c5998e4b029a 0xe4c1aa917d06e6 0x266c4b082d9058a 0x192465080a91692) (w 0x29419f89990042 0x4bc175801b0dce 0xb943e986da82ab 0x82c319821e831b))) (q (q (w 0xe4c1aa917d029a 0x31bc72582c50092 0x266c4b082d90f5a 0x55409880a91692) (w 0xcfc4cc86e7031a 0x1924650812f09b6 0x536052802105d6 0x178453c84b3060d)) (q (w 0x15fc53f89050842 0x1dd43928d6109aa 0x258472589510ebe 0x7540cc84db1cba) (w 0x8ac0a681dd0392 0xb64162812f011a 0xbac010899b014a 0x136c6378d7902ab))))) (q (q (q (q (w 0x1c94097814d0392 0x24bc6ca8936831b 0x1d44294890d119e 0x1dd4394887f1fda) (w 0x11462e8158843b 0x2dd45148355060a 0x9d4394875f069a 0x2c12783e50f96)) (q (w 0x265c10e85810406 0x2a44b08e4b12a2 0x136c1ba899b031a 0x7740e481d50332) (w 0x234010822b029a 0xb6416282db025e 0x2662022c0a505d6 0x4bc022814d852e))) (q (q (w 0x2a466a40459692 0x5640aa82e482b3 0x55602282eb0036 0x3943e690bb0871) (w 0x11400d81551332 0x54c052870505d6 0x26443138fec8037 0x14bc53f89970332)) (q (w 0x25845a4802b0e4a 0x1b9c29d89510152 0x84052801b1bb6 0x265a022c12f09b6) (w 0x376c09780e589f6 0x29400d80450a76 0x395c5258438808b 0x1c9416c83730fca)))) (q (q (q (w 0x1f3405a84dd072a 0x6c37380451332 0x29401082eb0e0a 0x1fec16c8b488037) (w 0x29400d81e10fae 0x317c005401b85d6 0x7845e98e3d1c0a 0x45ac24d80ba8043)) (q (w 0x30f410584d51d96 0x2fd414981e519ba 0x1eb40688b2b19ae 0xcf409784db024a) (w 0x38f400d832f0676 0x11666781e1026a 0x3f8466f8e3d0101 0x8402280a583c2))) (q (q (w 0x29601080a4808b 0x2a942da80170845 0x1ac02f8cd5196e 0xe340528fe119ba) (w 0xcbc19d833d008a 0x5e01081e10036 0x3f8446d8cdf1fa5 0x12ca00bc0170042)) (q (w 0x2f8c37a8f1b0032 0xd940b086ad170a 0x6c2c8833b1656 0x6c19782c5002e) (w 0x164c28a8a628043 0x18da022cf1b1ffa 0x1bcc34685dd04da 0x1ab474a916d008a)))))) (q (q (q (q (q (w 0x4bc26d8b2b06ca 0x5c00d85910676 0xcbc1628add0042 0x115449740218036) (w 0x13ec6e58529121a 0x116316898f0e52 0x344c01587ff0f51 0x131202fc7f7011a)) (q (w 0x156c55388f70a52 0x1d444678891131e 0x18b4022854f00be 0xcf418a8729132a) (w 0x3fe44b085911332 0x6640ee80a90fee 0x2b7419d83650736 0x136c00b801b0042))) (q (q (w 0x2a43fb8997025e 0x674481405f802e 0x29606789531276 0x1fdc4cb80451329) (w 0xcf418a812f014a 0x258400b85911332 0xcbc5578cd70042 0x17c14587ab0a9e)) (q (w 0x6c19d83651656 0x1294653863a808b 0x288c44889330a52 0x2ee3a888c7119e) (w 0x1ca4316898f09f6 0xcf418a812f132a 0x9d400b85911332 0x44ea068c01b1656)))) (q (q (q (w 0x129433289dd040e 0x14a4452888b1446 0x274c4a1890b13d6 0x136c3fb8ff901a2) (w 0x266419e8315025e 0x1c444b080170b22 0x2abc66b80210716 0xa2c3d5854f065e)) (q (w 0xcec1b28b2b00be 0x2b42010c0450036 0x265c39484fb0c5a 0x136c7fc848f036a) (w 0x16444cc8529025e 0x1fdc4b0893311f6 0x5c4c7833d0152 0x1fdc04640458036))) (q (q (w 0x17e09d807700ea 0x27ca03bcc0f132d 0x1dc4a388a91fd2 0xc543fb84510c5e) (w 0xd542c88999067a 0x23644a881dd17ea 0x2a409784db0d82 0x1140ee898f00be)) (q (w 0x8400b801b025e 0x1dc3188996808b 0x1fdc228899b1316 0x254402f80a912c2) (w 0x23645fa898f06aa 0x16444cc812f09b6 0x77401080170036 0xe6c15c899480bf))))) (q (q (q (q (w 0xcec0e48b2b06c6 0x2992022c0450036 0x1ca419e83150f96 0x4bc27d85911332) (w 0x294010853b1336 0xcf400b805f008a 0x1fda010c9970036 0x8600b80210152)) (q (w 0x2a2022c0170a75 0x18b405d405f802e 0x25844ca84fb0e52 0x266419e831500be) (w 0x1ef47fc80450b22 0x2cac13a812f09b6 0x265c00d80210f82 0x2d0202fc0210f7a))) (q (q (w 0xe7c4c5848909f2 0x147462f89810c2e 0x1ae42ef800b009e 0x2a44b08e3d0276) (w 0x136c0228951071e 0x1b043ec80c1025e 0x164402f8021002e 0x1f4c4cb40778036)) (q (w 0x1de0108077132a 0x1ca44998df91295 0x17c03b899b09f6 0xcf418a812f008a) (w 0x11600d85911332 0x38f409d8cdf0101 0x6c1c780b9199e 0x5c0548021008a)))) (q (q (q (w 0x6e60884a4802f 0x365a010c56d1bc1 0x1944b040458392 0x5e560801680bf) (w 0x1de3de88011cf5 0x2b2040c56118c1 0xb0c12e80bf08c6 0x1ae03581dd0492)) (q (w 0x2362a184a30301 0x45c63b8e250d05 0x3892052c0c10392 0x2562054c0c10226) (w 0x3044ab895306f2 0x3e840528954815b 0x2e6606898e814b 0x30408b840918ed))) (q (q (w 0x39b44cc40bb8e8e 0x4be65d878881a3 0x103a0a9d0d50771 0x5563c38689057a) (w 0xccc5fb820d211d 0x28cc0aa878b0686 0x151c0a984d501ee 0x430c7cc8f97025e)) (q (w 0x1c4c3e480d1002e 0x266470d87430e2e 0x55606e899282a7 0x262c4cd8995131e) (w 0x3040a980370c8e 0x1d6c51a80d1131a 0x266470d87430f92 0x23ec2398848806f))))))) (q (q (q (q (q (q (w 0x19c1ea80630822 0x1d0c4cd8f790016 0x23ea0a9c0c11326 0x227c0ee8891114a) (w 0x133c2068fa70276 0x264428e8017073e 0x684022894a82b3 0x5647bc81530016)) (q (w 0x263c4c985f91266 0x3bd451a898d0182 0x367c385875b0c12 0x108c544896107de) (w 0x4bc28e8bcd1a06 0x1c5c01b8ddb0056 0x3443e48e1b0e26 0x30bc2d440379332))) (q (q (w 0xc545368cd881a3 0x8bc2ac856d0bfa 0x443b288ed10c6 0x1a4401b8731024e) (w 0x2c0c1078c67131a 0x196454d87170e16 0x4600b802b00f6 0x1ddc49e851d0975)) (q (w 0x342c4748a2314fa 0x5c3988011139a 0xac34880370ebe 0x263454d87170f6a) (w 0x24f2008c65918ce 0x23a45118a7d197a 0x4433289cd1a16 0x19643da8c67131a)))) (q (q (q (w 0x1a4401b80170056 0x23fc1c1881e8023 0x44428e8075129e 0x3cc18884d30276) (w 0x178c49b81d5204a 0x224438a871714fa 0x23bc874864f1446 0x156468589b311d2)) (q (w 0x1a44360801701ba 0xdc33286630022 0x24f40ea856e82a7 0x40544748a2314fa) (w 0x3e8405284c30ac2 0x4400b8153131a 0x2dc20a9c0370cca 0x263a0acc0370d82))) (q (q (w 0x54c0ac8f970faa 0x1b3c24489cc82a7 0x43a430487d51366 0x1c5c61a87590eae) (w 0xdc26c84d3073e 0x24ec3ea839c82b3 0x1b44244829b20a2 0x3cc49b86150d9e)) (q (w 0xc54194851d02b2 0x225c45b87790eee 0x5c01b873111ae 0x309c327895482b3) (w 0x29bc08a8953015a 0x2c4c680651a16 0xdd407380f71842 0x34946bc4065806e))))) (q (q (q (q (w 0x2c08884c712a6 0x29b47df8e3d026a 0x1e7427640ad824e 0x26343a380a50986) (w 0x1b0403280ad0ab2 0x290480a854f15fa 0x1a44008815302b2 0x2632032c0370ebe)) (q (w 0x1942b0856d0172 0x54c0ac8a41202a 0x1a4401b875f0022 0x252a032cb870023) (w 0xedc00540a58ac2 0x3cc054811917ba 0x2644499802b204a 0x89c4748a2314fa))) (q (q (w 0x319c05d80a5202a 0x1cf401b80170986 0x296032801112c2 0x2b64c8802b1315) (w 0x26342ac80dd044e 0x444b08065014a 0x20f2008c0370e7a 0x2ec63340658c86)) (q (w 0x444c940a58986 0x295c6bc40118182 0x1d5c38b81d501e6 0x2e63e9875b0c8e) (w 0x2ee4a58bcb1265 0x2b3c4c684f9002e 0xfbc05c80370fa6 0x444ca80111b3e)))) (q (q (q (w 0x54e0088994822b 0x19041aa82cf11f5 0x156439e89331af6 0x54c05c87d309f2) (w 0x4540e480a5131a 0x367c1f78037002e 0x25bc5c381710022 0x266a008c011132a)) (q (w 0x1292008c0111c06 0x266201bc3290a52 0x385c4c2899517be 0x23ec4c587390e5a) (w 0x2e2c4c9898f1266 0x108c2a78ad9132e 0x377451d8c151d86 0x46400880170e96))) (q (q (w 0x21944ca40a58016 0x261460989991a72 0x252c49988fb1316 0xa1c3968b8b131e) (w 0x1444812801706ea 0x165c4cb813903c2 0x3b6c60a8ec315b2 0x1444052899b0022)) (q (w 0x4e40cc81e1204a 0x31dc516800b0232 0x14147088f848173 0x23a08acb8b1316) (w 0x2fc432b8537099e 0x22dc684878e811f 0x2294348901d0a3a 0x2fdc0478995091e)))))) (q (q (q (q (q (w 0x1214401808282a7 0x14a41af88e308f6 0x17a46bd8a7d18c2 0x20e2b089331332) (w 0x23ec0558b0102a5 0x1b8a0a9c94b0ac2 0x56600b8249041a 0x2a0c4ca89631111)) (q (w 0x564055808f02a6 0x10cc277911f0106 0x158408a802b15b2 0x252c49988fb0e5a) (w 0x1cd44cb8993131e 0x2944cd80b90e26 0x4dc0cc81e101aa 0x46481281390a22))) (q (q (w 0x28b400880170016 0x28b40058d9318ee 0x23e12089608107 0x2a052cb2112c1) (w 0x117437a40ab952e 0x40fc352828d1bfa 0x2d6205cc6330f82 0x4562c485410e36)) (q (w 0x130c7788b0f1b35 0x6c45aa415387b2 0x101c2fe41598a52 0x2bf45208c93179e) (w 0x147c45c88b71446 0x171c6f286cf0a4a 0x12243af87310cca 0x58630a86910e7a)))) (q (q (q (w 0x2ce44a981a31241 0x6dc0d5892e8303 0x37b40d78920831b 0x23cc0de8902833b) (w 0x6e40df89208347 0x6d6006898c835f 0x784387857522f9 0x195c4b041b98a62)) (q (w 0x87e7e48960843b 0x4322115c0171231 0x1eec605422f8182 0x9762c58ee08483) (w 0x1b120d1c1af0345 0x182c54f41af8182 0xa1e3a58da884d3 0x98a144c0fd0769))) (q (q (w 0x1d2c5a942638e92 0xa362c483fe8517 0x3baa149c73b092d 0x1cf411342978182) (w 0xade27c8940844f 0x325215cc769174d 0x1cbc81542c38e7e 0xb3e39f850c858b)) (q (w 0x38ea168c4f91211 0x1ca4229430589f2 0x1ae002806a860f 0x25ca188c0c11aa1) (w 0xc7c303433f8c1e 0x32606580c8869b 0x280a065c72b04b1 0x1ccc15142598aae))))) (q (q (q (q (w 0x9463a082508547 0x17421b9c749096d 0x1cdc417437986ca 0xed617b8832871f) (w 0x35521e6c60d0fd5 0x147c71643e58c42 0x101e39e887887ff 0x144a138c1a504e1)) (q (w 0x1e1c0b641a7834e 0x936124824c82db 0x64a204c66b0d69 0x95c14e41938e82) (w 0xa7638983ec84af 0x1c121f6c72f19e9 0xc3638f8b9f061a 0x2582205c65512c1))) (q (q (w 0xafc4b042bd857a 0xb061608960857f 0x25820fbc1f712c1 0xac44b041f583ea) (w 0xb2616489608563 0x2582165c2cb12c1 0x19644b0440d8c9e 0x110e32589608873)) (q (w 0x2582222c63912c1 0x18fc4b044518ca2 0x118e322896088a7 0x2582166c2cd12c1) (w 0xacc4b042b5856a 0x8de11b89608567 0x258203ac07512c1 0x1ec4b0407980f2)))) (q (q (q (w 0x1be037896080f7 0x2582036c06d12c1 0x1a44b0406180c2 0x7ee0fd896080d3) (w 0x258210bc21712c1 0x86c4b042198432 0x7e60fc89608437 0x25820ffc1ff12c1)) (q (w 0x8e44b0407380e6 0x8c611889608473 0x258211ec23d12c1 0x90c4b0423b8476) (w 0x8fe11f89608487 0x82a110c2250441 0x89432e420b844a 0x31639780c4844b))) (q (q (w 0x179a237c51f0aa9 0x1ec20a447b83fa 0x125e1848352890b 0x11ea24dc51d1f95) (w 0x102c76a44a38886 0x12de2058c668967 0x130c3cf44bb85e6 0x102c3aa44c58012)) (q (w 0x102c3ad44c98fa6 0x12fc80388b48a1b 0x2bf4281810f079a 0x41e50e81070782) (w 0x41aa1e6c3c10325 0x12a46ba45118cfa 0xafc03680be8a27 0x434462a40bf8112))))))))) (q (q (q (q (q (q (q (q (w 0x3ee07d82011b1e 0x26ac4cf8a071339 0x2692100c9951b3e 0xafe06089250022) (w 0x145616082b5049d 0x146647788ab080d 0x22dc57e8a41080d 0x116c1fe80af0186)) (q (w 0xefc245851910ae 0x1452740af8d26 0x1ec10e8416877f 0xeae34983aa880f) (w 0x135a22dc2b31b71 0x19ac802451b9d2e 0x2214410852d055a 0x266a156c81d0fc2))) (q (q (w 0x954156452d8f86 0x10b436b900f1902 0x20a4618852b08fe 0xd748b786c71102) (w 0x115c42b88bd0d32 0x8146078a23143a 0x231c46288cf119a 0x252c06f8e150ada)) (q (w 0x14b44c58999132a 0x1f3c3eb859d06ea 0x31d40e88ff9131a 0x8163ea89970faa) (w 0x1b1a12ac7d5132d 0x17a4618877b0a46 0x1a5c51187dd1266 0xc1c463835f06ba)))) (q (q (q (w 0x5c2b68d8d181e 0x37c27f87290ebe 0x266c48c89951296 0x9544c6898b1332) (w 0x1f0c3e787d7040a 0x1a5c5118880840b 0x231c291852b06ba 0x38546258c0f060e)) (q (w 0x9562b684ff0c56 0x24aa1afc06f1009 0x954499442d801a 0x7841cb9025062a) (w 0x5f470b898f040a 0xb0c8bd8737020a 0x26645f083550ada 0x231452084db036a))) (q (q (w 0x5f6396862b1b1a 0x100c19480550559 0x2b2c61887770856 0xbd4178872d0d8e) (w 0x1563af8bcf0c56 0x1544c4817d22dd 0xb0c5e78819021a 0x34440da89990ebe)) (q (w 0x115c42b8891117a 0x23345118a1d1482 0x363446388c5119e 0x1cdc39684ff0c56) (w 0x1562b682f109b6 0x262a086c05f0015 0x2a02ac94b00aa 0x7841af8d930d92))))) (q (q (q (q (w 0x262448c898f0986 0x141428582f105ea 0x81602f808282fb 0x52212ac97b1d39) (w 0x33f412a8dc90a72 0xab62068c668293 0x3082161c43918cd 0x10e43ac40fd81fa)) (q (w 0x115e2068f2a8807 0x11fe1ed821b0b29 0x7a2296c4391e55 0x14be09b813500ea) (w 0x91229cc40b1b79 0x7fc5dd453b859a 0x10420ffc4450b92 0x1c5445845438fde))) (q (q (w 0xeb43268c1d1812 0x15be1db8bdc8aab 0x29ba05bc3bb016d 0x130c102457f80be) (w 0xaf41064205800a 0x32122c0c243011e 0x1f142864593876e 0x83c14d82428b53)) (q (w 0x16f60fe8e808b6b 0x174607a81fb05d5 0x18022dec40d0b79 0x3b141dd854f21ee) (w 0x388a2eec747182a 0x10460a45df8986 0x178e00e8d348bc3 0xb9a2f0c03d0bc1)))) (q (q (q (w 0x17e630282db03fa 0x17f66bc805f1831 0x23a300c06f0275 0x912303c24521ca) (w 0x22403542c18582 0x19ac214809080d7 0x8e4361800a8113 0x14ea048c05f00de)) (q (w 0x4084366406d80da 0x2f9c3cb8a5d1b66 0x8e63af873d0b8e 0x8fa169c45d05a5) (w 0x1cc5f481f783ee 0x383c8a080ef0596 0xb2c0fb423f8c12 0x7de039821d17d2))) (q (q (w 0x11fa214c1f506c9 0x91229dc21d0d4a 0x85c01f824f03ea 0x186e133820c8c2f) (w 0x189e3558a2f0de9 0xcec316c1f505c5 0x16240758be90e3e 0x18be258874b0d56)) (q (w 0x10a61ca842905d5 0x35fc10b85e10475 0x40438f82d90016 0x2c9c5ae82eb05c6) (w 0x429a2f0c2cb0b22 0x18b2318c4530432 0x31141b282ff0e4a 0x18b62c8874b1846)))))) (q (q (q (q (q (w 0x452c2c180a11471 0x58a050cb4f0572 0x15dc659416384c6 0x1bcc79b851484c7) (w 0x7f42f542b98dda 0x331c7a145eb8886 0x41a31bc74b0af2 0x19c40b48401069e)) (q (w 0x287457e805110ae 0x231c46288cf1426 0x1462e386190782 0x41e8b5867b0bd5) (w 0x32e21a7c6331175 0x17ae3528a3716ee 0x1aa319c1e3186d 0x12d4704837906d6))) (q (q (w 0x1e041e58cc10846 0x8ea1bcc5791c9e 0x3aa25ac07f03f2 0x2b544bb8c9f061a) (w 0x3b6431b8cc708ce 0xc362bc874b0986 0x3b643d584670c6d 0xe7231cc5790986)) (q (w 0x3b2c57c463b83c2 0x108a31fcad509a6 0xf2e1e58e4f0516 0xd4c0dc843d0845) (w 0x18ec7d1897f0612 0xb2c00b81e11636 0x1fe10b807e8373 0x108a184c6170479)))) (q (q (q (w 0xb2c6698be30932 0xd4e3528ca308a6 0x25fc2df849915f1 0x425221ec1e11e3e) (w 0x23421145758aea 0x2360f0887b0a6a 0x18ec11e8b0b1f45 0x25fc2ba84530596)) (q (w 0x144221ec1e1087a 0x14c47bd451183f2 0x1bec43785c30b7e 0x14d6037800a8a63) (w 0x9ac122457580be 0x44fc20d426584ca 0x90c0fe865a84d7 0x7d407845bf8476))) (q (q (w 0x3c0c6e684ec8b87 0x1d2c3d487ab0e3a 0xc2429a82448c2f 0x2ab40788335056a) (w 0x3c60fe86c30886 0x2b4219ac5c318a9 0x18b421145358342 0x31522e1c7b70bfe)) (q (w 0x7141c982bd0562 0xd94337462d86d6 0x1f0c58d82bd0562 0x17ec671800a8c87) (w 0x11e42af45fb9132 0x157e15590f888f3 0x1f9a160c1f50581 0x192e03d864583ae))))) (q (q (q (q (w 0x12e047804b0c0d 0x23e03d81d50bf5 0x264a2fdc2c920e5 0xcf4316464d8e72) (w 0xe6c158866e8c5b 0x24044ba464f83b6 0x194610e807b03c2 0x108c256858703cd)) (q (w 0x2e145f186f51922 0x2cac43e86ad1d2a 0x5c3e08f330962 0x195619d833d0b22) (w 0x118c24283b10155 0xec6548821b07ae 0x37241468aed0845 0xa361eb846300f6))) (q (q (w 0x1c6c2f5854122e1 0x328c3df85791d4a 0x4ec08885748caf 0x59408a84228223) (w 0xde208ac6a50f82 0x5963e18353051a 0x1ce03480730015 0x114c15a82190485)) (q (w 0x114c5f18114851b 0x45616587c10d4a 0xdbc04e82b30531 0x330204ec6b30432) (w 0x110479241e583ca 0xdbe55c824e8567 0xde669681a51235 0xb6418883710f49)))) (q (q (q (w 0xb643b943118e3e 0x19662928d0e86e3 0x262232ec22b18a1 0x5c49146618456) (w 0x19ee18c8d168cdf 0x108a337c66f1345 0x1a943df8ca3069e 0x1e1428b8d6a869f)) (q (w 0x45dc28bce7f1582 0x1a0e3a5874f0fbe 0x2b4462287291331 0x39fc21f851d0846) (w 0x12240d582f1190a 0x263c4c4898b1296 0x28f432684c3132a 0x1a0e341828b1422))) (q (q (w 0x3bc433f81531db1 0x45dc64241538e96 0x1f7c14384230752 0x1d3c3418cfd02a6) (w 0x1042143c98920ea 0x1fbc56c800b00d2 0x3684268898112f6 0x1a0e21183a90986)) (q (w 0x313a34bd0751311 0x1d2c5ef8bc719fe 0x5ac2f1813a8d33 0x10fc2a68d6b0016) (w 0x2b041458edb0bf2 0x130c3a58c851cfe 0x1a641788919087f 0x13da35ac989050e))))))) (q (q (q (q (q (q (w 0x1ad235bcc1b008e 0x8d41fc46b9884e 0x26544c9898b0956 0x233c5118afd10ae) (w 0x19343a888c7118a 0x266439487f31422 0x2f741cf84d30a3a 0x8d62618cc715aa)) (q (w 0x132c00585931345 0x269c48d88c71722 0xe7c32682350ea2 0x134c5ee87290a3a) (w 0x3f1c8bb899915aa 0x331c76c84670776 0x130c3a582870c6e 0x1edc67642359422))) (q (q (w 0x3b6410283e88d8b 0x8d43a5917b0d8f 0x4ec6fd80ea8d9b 0x44c4168575073e) (w 0x13c41dd84671466 0x262c48c8ed9040a 0x130c3a58995131e 0x233c42b82350d9a)) (q (w 0x2844396864d0ea2 0x3ac1e5891881d7 0xd946ad40eb846a 0x16fa366c2bd0562) (w 0x1061f48c1b0082 0x13dc35b803d0b7d 0x12e423046db8082 0x16fc14d82c90186)))) (q (q (q (w 0x13dc0238043007a 0x130c3a5874f07be 0x3ac11540c39422 0x1f0c18640eb846a) (w 0xc3617b80ea846b 0x26621efc42701d5 0x2662230c3df0d8a 0x3ac23084210b86)) (q (w 0x1b12210c3df061a 0x118626187b7188a 0x1b6c25cce6b1265 0x130c3a5874f0d9a) (w 0x14a428e83df061a 0x1ca407581a515a2 0x12e22dfca110c9a 0x147429485bf0186))) (q (q (w 0x3ac26181a515a2 0x1ca41ef830d046a 0x233445e8a110912 0x16fe32684211c2a) (w 0x7ac0fe874512a9 0xb6c56982e7062a 0x1b6c3ca45c381da 0x1d2c3a786cd0082)) (q (w 0xd9468e46c58986 0x363c233833b0dc7 0x4040fd84f705d6 0x1b14061800b023e) (w 0x130c3a585bf0b86 0x8d407581271422 0x22f446383df061a 0x19342108e15119a))))) (q (q (q (q (w 0xf7c1868235131e 0x742fb865a81d7 0x1b3c11d823d0cc6 0x2cac3d7868f0522) (w 0x7ec1758d8f1906 0x13dc08d800b0202 0x1d3c36680410db6 0xdac50884c30e96)) (q (w 0x2b5469f882c8083 0x4344595411f8776 0x4040fd8e5b1b1e 0x47c27b811b0016) (w 0x122402080c314be 0x8d450884c30e96 0xc34075862d08c2 0x22f4467885707be))) (q (q (w 0x19342108e15119a 0xf7c1868235131e 0x2662020c98b132a 0x24ca061c04102a6) (w 0xac0478b71006e 0x288c00482871232 0x19343968751118e 0x280402080c305ee)) (q (w 0x23e0208009131e 0x1f2061ca3d22f5 0x82456c876f0b96 0x13b40478da10d06) (w 0x2467e81531db6 0x106261874b0082 0x10403ec5051315 0x2b941c384b4811f)))) (q (q (q (w 0x1afc0038bab16fa 0x185c3d28389065a 0x1f0c1e584c5193e 0x119c27882f11312) (w 0x130c2768edb07d2 0x1e047898f0e96 0x247421f8517168d 0x119c4c785090a0a)) (q (w 0x130c2768edb07d2 0x196c303408f8e96 0x2c5de8cdf0b26 0x8d434b40eb8996) (w 0x2b5426a808f01d6 0x10476d874f000e 0x2a003c74b0986 0x13c408980eb8e16))) (q (q (w 0x1d2c00384c31db6 0x244c785091232 0x3a2a003c041000e 0x130c6608ecd2296) (w 0x46e03e898e8083 0x2dba08fc7b702c5 0x26645b889330bd2 0x47c39688ad0706)) (q (w 0x7740cc8bf903fe 0x330407b806f0276 0x45ec8bb898f000e 0x46e00388ad0236) (w 0x45da0a9c509131d 0x45ec08d800702ca 0xc440fd8c3c8237 0x1f7c3a58a3d1982)))))) (q (q (q (q (q (w 0x1c3a789190082 0x10608d822b0236 0x1c044c84163884e 0x35641e781fd073e) (w 0x2174499884717d6 0x2dcc32c851d0a52 0x122426d846f08f2 0x19241194165834a)) (q (w 0xcf407f81f505ca 0x7f472a423597d6 0x38dc4c88663088a 0x24cc29482879cce) (w 0x86c1f18165046a 0x16b20b2c5ed005a 0x14a425c4235850e 0x6940b282350a3a))) (q (q (w 0x263c4cc894b0912 0x5960a984c31316 0x192410d83e30465 0x25ec73581f505ca) (w 0x130c5f5833d01fe 0x1c1435886e28467 0xcf407f823303ea 0x8ce08d800717d6)) (q (w 0x24cc29481b10469 0x47c08d84891332 0x22b44c580070466 0x1040a9898f000e) (w 0x18fa020c99502c6 0x47e2618cc712fa 0x2c0b1c21b05bd 0x45ac3b78e8905b6)))) (q (q (q (w 0x7f42e485410bce 0x1043048fe703fe 0x1c456811b023e 0x1ad2003c4c30e96) (w 0x1064c7807d05ee 0x52456c8af11b35 0x45ea03eccfd04aa 0x1c3e082cb1636)) (q (w 0x77403580948237 0x3624370841d00ea 0x3b6410286c711f6 0x262c499917b130a) (w 0x26643a5881b0c9a 0x30c00386990236 0x2b64089917a80d7 0x2cc42768bab03ee))) (q (q (w 0x206c4c7824900d6 0x1c261874b22ee 0x1c08a917680d7 0x1ae2035c06b012b) (w 0x3582047c06b011e 0x1f470582db099a 0x13b42e58ad915aa 0x1d2c00c8da11db6)) (q (w 0x23c03ec6990986 0x8ea047c00700d6 0x1e9403086ab0d6e 0x79c080871f0016) (w 0x2b4c2148beb05c6 0x206c19d81f515ce 0x1d2c04782cb0f82 0x1a6403e843f0986))))) (q (q (q (q (w 0xe52030c06b000e 0x1f0440d836b0676 0x1d2c030808f0596 0x4ea030c06b000e) (w 0x2284037806d03d2 0x17e4211800b177a 0x32145608ecd1d96 0x45422984c31b26)) (q (w 0x109c45680071232 0x1c0358061022a 0x109c51e891880d7 0x1c030811500d6) (w 0x10400c843280c3 0xe2020c061000e 0x7e42f288f905ee 0x206c30491410cfa))) (q (q (w 0x383201cc0070e96 0x8fc005811305ee 0x645988edb1756 0xdd440d82490072) (w 0x1c261874b0082 0x1f45c5403980c2 0xe603080070072 0x8641b74041812a)) (q (w 0x32b422c85c910b6 0x18401c88ad0082 0xe600384c30e96 0x460431d843715c9) (w 0xb4c2218c8704de 0x14fc3b885150c4e 0x1aac65a81850f4a 0x1a6426186370c72)))) (q (q (q (w 0x1d2c76c80850012 0x195a020c7bf15fe 0x106020806188a6 0x1043178ad511a9) (w 0x1aac65a87a50a7e 0x2466380610c6e 0x1d2c00380390f7e 0xe617a80078986)) (q (w 0xe41158c43000d 0x4ba003c00705fe 0x1da48a580398142 0x26244cc87b717be) (w 0x160c21184c305e2 0xe2020c0070b12 0x1da45ef85470f6e 0x239c09d40398986))) (q (q (w 0x39fc34b4061945a 0x160c21185ff0a8e 0x1044cc80070b12 0x40941448b1c8083) (w 0x153c703893300d7 0x15e44c785830b12 0xa24041406d800e 0x68447d893300ea)) (q (w 0x1414102806d0352 0x263c6a080df1232 0x16242bc84c30f26 0x1041f780070b06) (w 0x1d4030406da2ee 0x1b2030c199019e 0x381c499406d85ee 0x24641028b1b00c2)))))))) (q (q (q (q (q (q (w 0x15e44c7858d0a9e 0x2e2c28282f7000e 0xfbc0038579131e 0x4543e082cb0082) (w 0x3b2a036d17700da 0x1a5c03ec4c31582 0x16242c1842300da 0x114c6e34085800e)) (q (w 0x214036822a811f 0x5943268e16812b 0x16342bc854f132a 0x1ca43ba83ef000e) (w 0x254042806d0082 0x2541f781a501be 0x25600387931a82 0x169c245852919c9))) (q (q (w 0x1d4446788910b56 0x12c48a0864d0332 0x141404a8107022a 0x10439483ef0a9e) (w 0x1c2c485830846 0x263a020c06d010a 0x10602080070af2 0x102036c1bd06f1)) (q (w 0x1f448c408585ea 0x16242c18423010a 0x10602082ff000e 0x21610e807b1919) (w 0x3d3c1e284e90a85 0x108c01c8998812b 0xe600385890b06 0x2a020c0411315)))) (q (q (q (w 0xea403d8a2d012a 0x15e4102806b0082 0x1c2c485830846 0x45dc01c917b0eea) (w 0x1ae18f8bd68073 0x253201cc2f50071 0x2560c689350342 0x2b5456c87ef1b59)) (q (w 0x3b2c4c084d101fe 0x1046d08ef10752 0x15e4261874b0072 0x1c2c485830846) (w 0x129c04f80bc800f 0xb342538ae10386 0x1060ea83928073 0x265c04fcf5b1335))) (q (q (w 0x2f6201898a8143 0x1e3a01cc1c30071 0x38421140c38e3e 0x1bdc377871b0d5e) (w 0x1f142058c02819f 0x41e177892681c3 0x12242838b990b55 0x46e77b8f76822b)) (q (w 0x29441c0858320ed 0x1a1c749411f978e 0x29cc3d8867f02ba 0x1d1c0608a510702) (w 0x172c064411f823e 0x3bc47a580c98846 0x2b8c08185df1d86 0x44ca0a4c4c31612))))) (q (q (q (q (w 0x1a442ee80af0546 0x264c05e899111f6 0x24cc29080a1132a 0x4642128bc51c56) (w 0x100c304800b0772 0x524156875901ce 0x153c1cf811f01c2 0x31247308adf1d16)) (q (w 0x265c06087470986 0x16741ba851d0236 0x2be22285e48143 0x24cc56f80f31eed) (w 0x3864cc851d0a52 0x38208dc40d0ea9 0x2492050c2ed0142 0x24f2070c93f01e6))) (q (q (w 0x24b208fc92301e6 0xa1411041498fe2 0x2846f3898e82bb 0x636177892282cb) (w 0x45c43e88df30809 0x70e17684b68353 0x41c6f082ef1249 0x41e2a7831f031a)) (q (w 0x45ac08382ef0291 0x38a42bb85710af2 0x3046248e6115be 0xa5a083c9d502ae) (w 0x15e42dd8a2f053a 0x41a0c6c7bb0482 0x14740b28f310386 0x3040c641078142)))) (q (q (q (w 0x3d2c1d480c882cb 0x2c2408185df1d86 0x398456f8e8b15c6 0x3263a380c10986) (w 0x5942dd89ff0351 0x322081c7bb0af2 0x38e2083c1070a3a 0x39c00585b30aea)) (q (w 0x312456f8e8b0eae 0xbb40b2c7470986 0x28428e8107131e 0x12ec48d40a1932e) (w 0x1432083c0a11b22 0x19e4067418d8fa6 0x386c4c440cf9bee 0x20b20d4c7470142))) (q (q (w 0x146442b898b0a0e 0x77606089951326 0x24740fbc1611245 0x774492892b124e) (w 0x1d7c15741dd8182 0x273c4ea89d1139a 0x47460a83bb03ba 0x97c1dc8609178a)) (q (w 0x370c0f6840318ce 0x3a2c064854f073e 0x130c6248e6115be 0x1e4c3a380c10a3a) (w 0x1462064c1070352 0xea083d01d0076 0x398c4cd403b9a62 0x77621c875a8353)))))) (q (q (q (q (w 0x246a115c1a91741 0x324050822b0352 0x110c3b580ce8193 0x7c5f882cb1bee) (w 0x3260648996803f 0x1d9c3348279020d 0x427c79688891122 0x1a442d58c99172a)) (q (w 0x29ec80640cf8c16 0x1d342f7410788ea 0x15c42bb8b228353 0x8ce1f98a5c8457) (w 0x32411acc0d132d 0x16746f389d4847f 0x3122120c0c9132e 0x324c01d42558a3a))) (q (q (w 0x19941578c2917b6 0x2f3c12f89a30c16 0x23a44758a231712 0x1d7c12a854f202a) (w 0x269c39e86910482 0x28411f89ad134a 0x265c08187470182 0x312201dc51d0192)) (q (w 0x1d4c06082250456 0x16744ea80090e8e 0x8ac11389a28483 0x40c4d68c490a9e) (w 0x269c12080c1134a 0x265c050803b047e 0x265c308851d0192 0x81441f403b8192)))) (w 0x32626184d31d16 0x81c06f163d 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,4686035998006323879967),(1,216055242866692),(3,17114521721),(4,15101255881),(6,16979533911),(8,16711688345),(9,8892402627796626940069),(11,12953264180),(12,16175112393),(13,1607853793696514108),(15,626470506108633884294654722088),(16,314474553079777633937241112607),(17,564563529583925776382690467982),(18,14161658060),(19,13872496543862459400265),(21,15369576601),(24,1324083581899038729),(25,38387564200851427920691238),(26,2140029502325107515398),(27,14020088505352818434077),(28,72845824128356207287140392),(29,968357490822193205),(32,7121298999746992775321),(34,905329638645112967),(37,8560325187527941095464),(38,609136323133350497794323972231),(40,513166747193309631127456441388985651634201),(42,60452120723882431667167285),(43,1010265462141191370202492960793),(47,84121834545192),(48,532361975218661571473181048865),(49,932355636938809479),(50,136904297742360),(52,110510113611816),(53,864776898751209525),(54,552186244368318229646720376857),(55,84121834528808),(56,5903647235698736742416),(57,110510717607976),(58,84122371432488),(59,9408960995957830828192),(60,110510650499112),(61,110511187370024),(62,118211258556468),(63,495228912380657396922425835560),(64,314474552489378214395135647773),(65,7933045813729995849860),(66,1085480223628271656),(67,8855464081656862548032),(68,517283698603256940415338371092176792264774),(70,77380144799407921796718745),(71,77077913394052657503928360),(72,1049422835011190824),(74,864778000343506977),(75,15089787958355189424134),(76,4868332962466785702914012541493383),(77,4422080338314117699579800034803847),(78,9408879905323732836392),(79,16980582526),(80,968339896823980085),(81,1052280468710870499102741045273),(82,8892235973167118614568),(84,1121514518138265747),(85,8523364146484884848772),(86,10268475464),(87,8707903660214080274472),(89,97867541930036),(90,1139543209829343284),(91,136903626842183),(92,77077913371533560258298049),(93,47758325830954728444067893),(94,136905707028520),(95,7674624745369370665000),(96,2040039),(97,1139540462862303411),(98,567611759503729303637004464576146232901661),(99,1139543211977138364),(100,990910128474759208),(101,1032480380771010924905849700397),(103,21103786600416929169931186185733210144),(104,309517654397566402960028041248),(105,968358592548855860),(107,2515249074903823188992562502352900),(108,1842001386330562566),(109,136905774579814),(110,4685981958111478079561),(111,131954818097257),(112,1035909834756816920),(114,136345952133207),(116,103364630306868),(117,945866432935248006),(118,10000425012),(119,8486529200182671515712),(120,8892362054164602585128),(122,84122639835188),(124,1013422629590343732),(125,631423776611140964169152503860),(126,1121518367435628693),(127,10537312308),(128,10000310324),(129,968358042658742312),(131,2576168108166766723442125987979296),(133,1022571721747150195846537224199),(134,689131016531509288),(135,59485508672314747789346716269643661385),(136,5903674260050582601768),(138,2292169806060729559345093564170265),(141,1153058410315161640),(143,1026902635367858200),(144,117658348617879),(145,1085491218207727668),(150,1843241),(151,77380587633869427754893522),(153,7933005263191407755399),(158,389298647768720209674456344162082752798742),(160,9445872501804441862332),(163,140202430685341),(164,1143996227424321560),(166,16644014167),(168,995397782834741403),(169,123153423212569),(170,8486074293187987038281),(172,2535603292888472269315779217039385),(173,1085494519158989007),(174,126455716831273),(176,314474553079777633937912307765),(177,74357498236005668642414632),(178,9187491979584223780904),(180,812120101569158100485778120709),(182,626470506219318860588716105780),(183,139653412757623),(184,2039910),(187,4462669912998103529001676059066508),(188,983142),(190,8523364102500124270645),(191,9445818460806795747517),(192,1008893188150665249),(197,279807698175895012607900786705),(198,136905372475432),(201,8377363106487111451338147499655208),(202,8191345248066774179987),(203,54504919637412299927881261193687015494),(205,8191322751509583790132),(206,1008892088639037473),(209,1008889889078911009),(211,2576175540341064555076347834392593),(212,8523395679382683246727),(215,1121518367436030152),(218,16980295801),(220,633902378433359637726060814376),(225,1121528812795338805),(231,72846488539933675336630447),(232,117658347577367),(238,140754200109096),(242,69823768117495329182588980),(246,10200981545),(247,115458653790277),(250,95118829191208),(251,37886081120604410511440572937463570456),(252,125905692565544),(253,90718635196456),(254,125905154768936),(255,127008962027560),(256,9187037056639573753920),(257,125905692565556),(258,968380033025499176),(259,125905155432500),(260,1031442525657808948),(261,1026915284114505769),(262,1026915284114505781),(267,96218475716648),(268,127005338427432),(269,127004801294376),(270,132506789158952),(271,1139547611433148456),(272,126455515504681),(273,126455515504777),(274,8855486620552901754921),(275,38388006967746293205286953),(276,17181909078),(277,1031448024693047511),(278,14093884498192089227295),(279,1157562001888428096),(280,91820295004200),(281,7261394825205866787613918974517317),(282,123709488111736),(283,128104984256552),(284,520010942184180883266804128604303265316908),(285,792724804889280552),(286,1044931881714614312),(289,1044931881714384936),(290,1044931881580167208),(291,106390084249003342296588320),(294,5172638442649035714316601402818702),(296,1022572628441514911766288195663),(297,21104030021522241010247460868982374465),(298,136904097587293),(299,269901155030468521481835331633),(300,31435650370187261385113608),(302,118211392823431),(303,136905708314664),(305,9445818456959310553295),(306,1067480666646577192),(308,13208377720165559361615),(309,34155475169369098644045873),(310,135800693096500),(312,2535593389368748322620184807596057),(315,108203214755541697383768111),(318,2576175541247426891916886722117661),(319,141574580437472461531079393268393857777689),(325,1148544363515273416),(326,1085494515534463016),(327,609136323133382041685091147919),(329,1693419987123494985),(330,1144045712428351679),(336,933445177517486532621052477519),(337,34156213151735781605679149),(338,111225787599526599590420497),(340,126037490230686425585352805),(342,136904567349288),(343,38387896287281850947977286),(344,106114751782952),(345,1135039063399112893),(346,132503030849576),(347,3579060206902842753046),(348,42540326499458052276906483848052277434),(349,132503634845841),(350,106114751766568),(351,136896043286552),(352,8892375573758436868136),(353,136903627710504),(354,14020088513049668362285),(355,5192920853160968408155732638793927),(356,106114751537192),(357,132504104607784),(358,132503030603816),(359,14093884498192760496175),(360,31435650370187261385031688),(362,314470925933343368481358725158),(363,8458074325400159676511986035105811),(364,12550823988),(365,12013690932),(366,106389051217824415411085329),(368,309519165776233357734404456468),(369,103366039732276),(370,103366039601204),(371,97867541938228),(372,846774597487591476),(373,103365100077108),(384,13872496543863264813144),(385,1121528811319713949),(386,12986944724889437282336),(387,38388007003778938716274776),(388,70124560519167615516966952),(391,86867928932439),(395,314474553005990651594350796861),(401,7416329789343385321605),(407,106115557187636),(408,106115557081245),(410,77075441183528923494252584),(411,139100906020916),(412,314474552489441284032781615133),(413,106115557072948),(414,106115556941876),(415,272377942209317940915126026313),(419,103915527053364),(420,309521885637935051961304064025),(421,16979828788),(422,801724854700613693),(423,9408924972111030395086),(425,77380661380308377942892584),(431,1013416029299187752),(432,63473212974270073294717581424647970846),(433,106115691282591),(434,140200686117036),(435,21103786600415720133422095515993243679),(438,140200551743647),(440,9076816018191838306356),(441,631419546256495281921452195974),(447,1783478785128718412),(448,1148557009912316124),(449,1080973871396167761),(455,113945944534690003401089053),(460,309519165702428382435561971741),(466,1459208065542299657),(467,38387564200847579160322073),(469,111225344855152483705151561),(472,8523427204579470811176),(474,314474553374930040517667561497),(479,8560325195776761331845),(481,7261830583424462606339795325353990),(482,120959769190533),(486,8377363106487111451338147499679784),(489,113945944480637461352546351),(496,1139534415212847257),(498,2535581005434330242940914612355140),(499,127008492937414),(501,106694750809236017345388566),(502,440751388853116100960460701748),(504,7727890247903465320234632484626505),(507,103367843446410118131081241),(511,309520072655047512089650978848),(513,136905708085288),(515,8892267502764704342056),(516,6653432572926306143531395917070385),(517,136905372803112),(518,136904835899432),(519,77380624270623805621510302),(525,224306412503116),(531,12885893145),(533,7708187196958725059795520710180941),(534,684615321202122776),(536,963883583378350217),(537,126459139006569),(538,129661463572743782413180940),(539,86871620378757),(540,136904835670056),(542,5192925804921088642669636710768680),(545,132506789388328),(546,128108608659496),(547,138003139313814),(550,309521886338924840862033125405),(551,63477289743554284053985877395667230728),(552,128108474212392),(553,132506789404712),(554,299616552525263439123412410385),(555,140204444524584),(557,62870599701049876713406504),(561,128108608430120),(562,9335079406134445023319),(567,106390084249004992301891615),(568,77380587633869427754631340),(571,80274080735272),(573,8560320698773867495464),(575,8781695141206379520040),(576,126035128835749417312296977),(578,8560194582591139160104),(584,6815166954715201037145109479039009),(585,314474553079768619039928582175),(587,9298019304593834606645),(589,106393626158978431892250704),(591,314474553374930040516258545695),(592,122115527869582896510910508),(593,8892362092100639424552),(594,1711436585126035516),(597,138548934615101),(599,314474553190408551085539557407),(600,1148550409083945012),(601,136905372737576),(603,136905372655656),(612,1121531563320287272),(622,1139516820543406132),(623,12617996333166656798742),(624,14093884491595690663998),(625,12618126937555850543126),(626,108313439240333),(629,9445602264933461123217),(631,122060220711062),(634,1153058407227531316),(648,1085494519158644776),(649,72846340961486832418758792),(650,132503634845736),(651,9482765999846794141748),(652,129359748680723983330164806),(653,990899681168097332),(659,1022576859644949537476464681022),(662,140204444295208),(663,554655171869065638311988723752),(664,1153061707440529568),(665,812122821726039217393512292420),(666,20106967047813608239381041546782826525),(668,140204444622888),(669,9408924972109150609448),(674,2576175539736601708340870654853168),(682,9298280541413594177588),(687,111225344864159682557124625),(689,103367843513966311968006217),(691,38388006967746293205024828),(695,125908510998661),(698,84122438541352),(701,1040455223410417817),(703,46246947231520409346441246),(704,574473094121325366181831811112),(706,122609976574111),(712,139101174472756),(713,1031442522436575284),(714,1071984270166769830),(716,140204444623077),(717,127558717841460),(719,2576175538829538377219378900549704),(722,1153060609606557853),(724,139104932995112),(730,1044909883629305895),(734,1121522211564716072),(736,15053106167432971141196),(743,126035977494082992298827836),(744,846760851511083048),(745,122060220711091),(746,107598678058758090038738980),(747,9076870068535266394247),(748,107599010140684363212816420),(749,16980582625),(751,9076834030390317596806),(752,633901773564504349605418663976),(753,14429528197),(756,138548934582325),(757,633902378396466153429483135184),(760,14020088505353087230043),(764,900801299199983656),(765,7121298999745717608488),(766,68916151104795462822035496),(767,1148557006959288372),(768,720660062952005672),(770,125357748543540),(776,16712081633),(777,4685909879623765975069),(781,1026924629963341877),(790,9408708759741664755752),(792,9076883578784056729640),(793,9445881507352281227316),(794,1080947480969355305),(797,9445746381770938777753),(798,1085494517682479270),(800,314474552489441284032781590545),(801,9408852893621439111208),(802,1013396238089912372),(805,8301940143016330559528),(807,9445746381771072839720),(808,77380144799400225215291432),(810,631422266376370301448219918388),(814,136342931841048),(815,61146779985817827149719797685241200684),(816,4295393304),(819,562189010621888952253021714533380497391638),(823,1026875694917255192),(824,107599010100150317097787465),(826,33853944789827131569438764),(827,38388006967746293205024816),(829,14020088509750529450037),(831,140202699579596),(832,17114800369),(834,279805582297442755326731616278),(843,12886147193),(846,136904567349449),(847,16712130662),(848,314473344264638476052802560022),(849,38085258954455229361668140),(862,8412661163494734856244),(865,90170222338100),(868,118208238657683),(869,309519165776233375327597371445),(873,3481959),(876,106389051217824415410790417),(878,9408979023553701093428),(879,9408947495606993559729),(884,140204444664049),(892,2576165634402566604937207688192029),(897,37783396443447944108728380),(898,138001326964788),(900,37782510954694210417598493),(901,115462211051653),(913,633902378359595161836838142124),(930,126035128889807458127020068),(944,309520072249205631669158510624),(959,126035128849273411609174061),(968,111225344855152482161401903),(973,1720444884026638398),(981,1153061708313116862),(1006,15100780697),(1009,218254266122244),(1012,38388006967746293205008432),(1014,15385147571205036466236),(1017,123709487816756),(1018,1153027619290603581),(1022,3547417),(1027,3547423),(1028,21103786602893413711402746301108322336),(1029,3350821),(1031,3252519),(1033,3350823),(1034,3689754181594427990020),(1035,216060075294796),(1041,9371954918371362455710),(1042,123709152592029),(1043,9445881521099398504638),(1044,14020097521899533074524),(1045,111225344855152483302187025),(1046,812122821762973238486863757380),(1048,968387732828315801),(1050,7261516148468168042114743429423177),(1052,871543943390394558302225358921),(1055,84122639843460),(1056,3547457),(1057,3252549),(1058,3320765255824928448549),(1061,16711950462),(1062,3318097),(1065,1040449725516734599),(1066,3481929),(1067,3514697),(1068,222657145061452),(1069,1085494519158644788),(1070,217709342736460),(1072,126035128804232467466305562),(1073,38388006967746293205008422),(1075,314466089676631058707153936406),(1076,36574286151890077655572502),(1077,1108003719121936531),(1078,14020097521898996146268),(1080,9408852909568585900185),(1082,2576175540340363448195508410384416),(1096,3514721),(1097,68916188110876350577016884),(1101,136903627776207),(1102,3481957),(1104,14698127508),(1105,9298194926832661831741),(1107,178676679950412),(1110,127008492937417),(1112,76171182117838041390915780),(1118,3481969),(1119,87971199107205),(1120,1153061709319733421),(1121,1135012671898640540),(1130,9408969986661927780404),(1138,9482639885309171630216),(1139,84122639941766),(1146,725163654659670032),(1154,1049454175321366676),(1176,8597128604234179313716),(1188,9445872513350320750740),(1192,1144031963700273247),(1202,14765039668),(1204,1121531563320582337),(1205,1108005919286091926),(1206,279805582297411222430007156758),(1212,968358042457407620),(1213,14832746653),(1217,14020088508101261893661),(1218,309521584181288440345229762577),(1219,136905372770529),(1252,138552827412601),(1258,138555176222816),(1275,1010265461698397453190225461277),(1276,103366958043230825345597513),(1277,8265105220903373578304),(1278,123159664599129),(1282,14765154356),(1284,14093884498194169839678),(1288,1080990367828877417),(1289,3416421),(1291,12618009843414641926169),(1293,1148536116574019782),(1294,3383639),(1295,1121506265894813760),(1296,2089320948503085798949074168365064),(1297,3416445),(1299,2535603292888878138225496202870864),(1301,309521885785522518650746675232),(1302,118207768846472),(1305,10268876934),(1306,16711950460),(1311,13208332683068834390054),(1312,3383679),(1314,1121531563320606913),(1315,87421443301508),(1317,115462210887732),(1320,1148557009912430812),(1321,1139543209829195933),(1323,135800424702085),(1324,1013397337601654920),(1325,869282149525799048),(1327,1135030266232430748),(1329,120960373170228),(1330,2576175539736011340464121482543136),(1331,1157565308677881920),(1332,1157562001888608320),(1333,33854018585810625662386222),(1337,1148557009912299708),(1338,1148557007965921332),(1340,2576168112700718175857000131002400),(1342,14020097521897922011165),(1343,7748321630426986422324),(1344,140204713124072),(1345,64987179143083960426365063),(1346,1157494381789249600),(1347,871556941372119782221796794399),(1349,140745542008872),(1351,2393564522011669832017055712854048),(1353,15827743316089871400992),(1360,999917328266420359),(1361,2576145825245948775514051426123793),(1362,125909182554260),(1364,3002106142924628551719135365234740),(1365,140754200436937),(1366,86321931657268),(1369,633883636688441236072824627301),(1370,122060220457095),(1371,106113677393950),(1373,1144019321397559454),(1374,314473646385435442613838397520),(1375,3023207),(1376,10268876852),(1377,136904097587398),(1379,38388006967746293205090369),(1380,309519166034501308107826266180),(1381,3320765255823988736044),(1382,106389051190796770332639261),(1383,17181909207),(1384,2454463750953809599533818548191264),(1385,12617670708),(1386,10000318516),(1387,2924897),(1388,968384434159108228),(1389,9445872513898734166068),(1391,14765711508),(1396,9445872497403912134830),(1397,16979828883),(1401,9445818439364976550033),(1402,132506252427473),(1403,3449209),(1405,15101305038),(1406,3383655),(1407,1153054010859249824),(1411,2576175541549990419747866755711056),(1414,1022569908321500267456127115302),(1416,119860861976724),(1417,3137893),(1418,12885237785),(1420,309520072249205631669158674492),(1421,9445881489758954430617),(1422,968358042658717828),(1423,118207768879236),(1426,3121529),(1427,103365100068916),(1429,106115557081140),(1431,1153054008711307421),(1437,3449175),(1438,21103786600412696970201225015555588135),(1439,3449161),(1441,2109610786955935926285395525107720),(1442,2109610787560398836092710112460808),(1444,103366039642164),(1446,139100905914420),(1448,8412661166796424061076),(1450,2535603292888472287334577115463712),(1451,15200680133768086650940),(1453,1135037413527748797),(1454,135802303840308),(1457,2576175538829538359203331123642448),(1458,1062977070778040389),(1459,3514711),(1461,14020097521899197399100),(1462,2535588435190149223542019976560672),(1464,131956697178221),(1465,106389641527147772021833753),(1466,2535603292888472296343975930331168),(1468,240188780772721991279255486486),(1469,633901471333153050184327495884),(1470,140204578291884),(1471,1153027619291390109),(1472,616566683378437520299866595528),(1474,633901471333153050184327233708),(1476,3449191),(1477,126457259958377),(1478,99136086609449551411879961),(1480,126035128889807458127282244),(1482,2292184664666116030829683314130976),(1483,2292179711696774792755625400336416),(1485,1157562001888608368),(1487,97868145918004),(1488,12885336089),(1490,8523409191831168762004),(1492,864776896871931929),(1494,106390084249006641569308697),(1496,314466089824209518745889587232),(1497,9445881522749001547966),(1498,86867257270295),(1500,106390158035979637335777305),(1502,108312969494662),(1503,8117414157133750182035),(1504,240188780625143531241661005846),(1506,1144037465621373086),(1508,76473745654672370307825840),(1509,38388006895680449608409117),(1512,279805582297442758076450619465),(1514,96718234826099057001496593),(1516,103367696007569365969592390),(1517,314474553079800153585719427120),(1519,140204713058509),(1523,38387490413869084560539692),(1525,106113879220276),(1526,103367843513964111937658905),(1531,139101174472878),(1534,9445872513349582290996),(1535,812122821762932697843678519313),(1536,1153027620096696465),(1538,1040455223679312073),(1539,66497856833787026402869393),(1542,136904298913985),(1543,38388007003775639510253630),(1544,3121509),(1545,314473344264683517546634403869),(1546,135254360244374),(1551,8322490455),(1553,9445881522749001294014),(1554,1135011021691519029),(1557,34156250045217882449068076),(1558,91819959591047),(1560,14020097521899533074492),(1561,886400735498763035596462563366),(1562,13134644792563942072388),(1566,97867541979188),(1567,106390158035981836895903769),(1570,9445881522746920943823),(1572,136904097628375),(1573,38388007003775639376035900),(1574,106389051190797869844267039),(1576,16644571177),(1577,1139548159779283132),(1580,314474552710815725917550682143),(1584,314474552489441279634735104029),(1586,9076843046387410083975),(1587,16712007895),(1588,4204037599480646630904705795870343019765563440),(1589,115461875507252),(1590,16643530793),(1591,117658348609669),(1595,968380033428299912),(1599,124807187562548),(1601,124805576818740),(1602,118210654576692),(1603,1135037413527888044),(1604,8560320698770512724020),(1606,1085495067304075400),(1607,314474553374930035568724746310),(1609,1711436585125765173),(1611,2576145825245690521095919175467039),(1612,2576168111189302646921681460396064),(1613,9335174030108284944436),(1614,16643432489),(1616,135802303709236),(1618,139642339319839),(1620,131956697145449),(1621,1026930674324349033),(1622,125357748330601),(1624,138553766912117),(1631,2454463750954141690464541191045137),(1632,1040453574142926980),(1634,9445881516149313994911),(1637,126035128867289459990429732),(1638,76776087731468377948741702),(1640,77380587620358628872519732),(1641,77077913376038258994585776),(1645,87971467567240),(1646,123709756219444),(1647,84121834528820),(1648,7932901679850289528979),(1650,106113676836880),(1651,2576175540340474259280834415018016),(1653,106390158035981287140098077),(1655,106115690905630),(1657,871586562342371328102878609440),(1661,120960373202996),(1664,1153061709319618748),(1666,1022576860013929463193937829926),(1667,9408924968812025708745),(1669,14093884498193632993367),(1674,14020097521898996146236),(1677,1044949476249239685),(1681,9445818463005818880111),(1683,14020088509750529368109),(1684,14020088501504192159789),(1685,114861087508177387602452557),(1687,108203214755541699262603271),(1688,108203214755541699464142895),(1692,141295566585920),(1693,63140865403075486146672815893079564334),(1694,309520676712101926535529283616),(1697,812120101089506725772310945817),(1698,7748752016770491319457928652120096),(1699,114861087508177387602190381),(1700,120960708747316),(1702,874017103607259134218628964361),(1705,1040449724912705671),(1707,103370942566972344440119369),(1708,990910128676118580),(1710,106114751266832),(1711,14093884494345342009403),(1712,9298167939327006572692),(1713,106390084249003342497554457),(1714,77078356138423477672861748),(1715,1044945627757215825),(1716,1148557009375043636),(1717,968377283910877236),(1719,871547570758171728896317431833),(1720,968380033428299924),(1722,8560329699926614810760),(1723,132505782591689),(1724,1026936177184374916),(1726,106389051217824415813804064),(1728,74357129229057800495366290),(1729,14094316844858378952807),(1730,2576175539736011340464119670374431),(1731,1824027674583752780),(1732,126457260597391),(1733,111225787599528250737033264),(1734,13872496542763149090889),(1735,137999716352052),(1736,136905372655809),(1737,1040449725516685447),(1741,981902929958609095),(1743,136902150586440),(1744,118210989957172),(1747,122060220211335),(1751,7727890247903576009709022910128169),(1754,77078319244940828349309135),(1757,97868213100596),(1758,140204444623080),(1759,1067478469435760772),(1760,112713432015001),(1761,10537312390),(1762,7674638256168252850309),(1765,2535600813381616266739538607964192),(1767,103366958002694580072947734),(1768,13909281932424078098464),(1770,2535603292888878138225495933976605),(1771,2535603292888878138225495933952025),(1772,136905372795073),(1775,110511657312409),(1776,38388006967746293205286972),(1778,2576175539736601708340871393149008),(1779,139104932864215),(1780,126458199482487),(1781,17114800353),(1782,702645111263600673),(1786,115457101809206639527968799),(1791,314474553005990655443782287404),(1792,123709890969806),(1793,17114800321),(1797,120960373014580),(1802,113643639274794003492175945),(1803,299617157098894243277373513760),(1804,720660062750679092),(1805,139104933036225),(1806,999917328065093779),(1807,139104933036273),(1808,111225344855152483302383633),(1811,87421443276945),(1813,87421443252359),(1816,115457101755155197662339103),(1818,12986944727638752878617),(1822,87971199090823),(1823,636377956280511527815711629504),(1824,170160791926406762045179126039182974386198),(1825,9408924951216752156825),(1826,314474553079777631738687561757),(1828,9335178527112722612397),(1829,786473),(1830,8892375604550803234868),(1832,136905371926630),(1833,106389051190802268360810527),(1837,8117513251717976735796),(1839,887312490618208308),(1840,14765711556),(1841,140204444410049),(1842,140204444549313),(1844,140204712665245),(1846,139104932782273),(1847,1139534415212519476),(1849,1842020078028251140),(1850,9445881505703013900445),(1851,87971467567254),(1855,120960708714548),(1856,1121523861571182644),(1858,107598678099293235598630948),(1859,309520676712101926535528972310),(1860,9224480049372071608498),(1861,14765670533),(1862,633902378470167539337678536756),(1867,116009483796532),(1869,9445818456959444811977),(1874,9445881521099398504670),(1878,114852638899398225093468189),(1887,1062977070777835684),(1889,1108003719927685270),(1890,136904097587350),(1891,140204444623049),(1895,1148554808607236246),(1897,115759001155155279460712518),(1898,136905372795105),(1900,135254830145734),(1901,1108007568553951367),(1903,999917328669024391),(1905,136904097587335),(1912,139102650998985),(1913,106389641527148872540037137),(1914,139102315061401),(1915,139102650605721),(1916,7121289985950399856799),(1921,138003609215111),(1938,1135039063399170237),(1939,1108007568822427783),(1941,17114800360),(1943,139104932995273),(1947,9150634525732254580777),(1948,8560329696078257004680),(1949,8228180212511533465736),(1952,106389051208817217095589917),(1965,17114833145),(1966,1139547611433148617),(1970,108312164221061),(1978,14020088505352482988085),(1981,123709689569481),(1982,1080990362527146057),(1985,106389936675054052161806368),(1986,106389051217824415410806801),(1987,131957436235919),(1988,255046176938117856474140295190),(1990,2292169806060655839924442538180616),(1994,9445881516150320652447),(1999,1153061705090981983),(2001,9445746381771072995481),(2005,5172638443557316751253578446143660),(2012,314474552969101674194794111049),(2013,5192923331761425220952177470046368),(2016,139103322169492),(2018,3320765255824928448516),(2024,2535581005434293326934769056317472),(2026,136354877857879),(2028,13208364209366677250121),(2031,2535581005434293326926520235851801),(2032,1013416029299310728),(2035,1080989268317249641),(2037,2535600813381616266737337705422877),(2038,4624919264543238402428341316157472),(2039,9408965504507206557855),(2040,15301812341),(2044,16644751479),(2058,14093884498193834369118),(2059,1819524072808636460),(2063,6936696433977169444957),(2065,106389641527148872808988745),(2067,74357129229057799958372487),(2071,14020088509751603200059),(2072,14020088509751603241019),(2075,13577312604388730724423),(2078,14093884494344268259387),(2090,1157565304919687264),(2091,8855473093258928529472),(2106,10201538625),(2111,77380661420849020725223623),(2126,8486204919017993150497),(2133,16980336836),(2134,125732085665565219805011990),(2139,1144036915261579422),(2143,1044949476249239621),(2144,139104932995304),(2147,279805582297415733729370046486),(2152,9408965512752537133215),(2160,1112516666678870180),(2161,2535595865248236584062326535585824),(2163,13577600837514064363600),(2165,14094388902452416749655),(2166,106389641527147773028409361),(2168,15436013655),(2178,1153060609606402205),(2179,9445872497404247769248),(2180,136904834941028),(2186,9150666049822886010953),(2190,7121168344774290382871),(2193,8855464099249048592480),(2197,716158662683459716),(2205,720663361822556292),(2208,1035953272043544681),(2213,16980353230),(2215,1139547611433074881),(2221,127008962584740),(2224,1008911876090142745),(2226,1026935627428962436),(2229,125908712800453),(2235,12885893173),(2239,105563585749045)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743052 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26a401d851d0191 0x20fa064cc9d0142 0x2bfa11fc20506be 0x1f5c04642418fae) (w 0x9be0088988811b 0xee050803b0192 0x108a050c5f10cbd 0x7e413940c992d6)) (q (w 0x31148a5408b8116 0x39c2ba412f825e 0x45c52d8d7103f3 0x2060d0808084e7) (w 0x130c1028a2d01d5 0x78412040eb80f6 0x9e61b183968483 0x3cc73b81030275))) (q (q (w 0x15841b3428583aa 0x38c2ba42878356 0x2c6a071c139026a 0xf4420342898f82) (w 0x86c0264291892a 0x71415e8278809b 0xca40ac427996fe 0x22c1b141598e62)) (q (w 0x2dc447d82c90bf6 0x46a045c6631312 0x37146bc42978f7a 0x664483889b1b12) (w 0x43b427680fd035e 0x224414d854f16e6 0x23842a28a27127e 0x1884436866502b2)))) (q (q (q (w 0x122426187310ebe 0x278c4f489e713b2 0xa7628387470182 0x26644cd81611321) (w 0x26543a3825f1c36 0x1d1c70d825f053a 0x24aa0b0c9970076 0x2494493892d03ee)) (q (w 0x30470d825f02c2 0x5865d089970e8e 0x24620fbc2ef134d 0x130c097416182c2) (w 0x1d1c3d8811b0ed2 0x265a08dc161132e 0x398c4cb412f855a 0x19c4050429d82c2))) (q (q (w 0xc9c5098a23117a 0x3f44445888f0632 0x171c244850716e6 0x8c26a40a18cca) (w 0x3f42a48b811b12 0x1b447e8c491586 0x2840cc81bb1752 0x26944d590571346)) (q (w 0x8e261859d0182 0x1b630a862113b1 0xa743c982ef0045 0x5844cb803b025e) (w 0x398c0fb40238236 0x24644cb81610046 0xbb470d891a8047 0x262c0f680228143))))) (q (q (q (q (w 0x3f612f89b28047 0x1d1c70d8de722c1 0x8c4cb8de71242 0x1cf41f88de48237) (w 0x4be332886d0d22 0x1b44d189ad134a 0x275c09789cc82c3 0x3040368c0d139e)) (q (w 0x1b4177816080db 0x275439880c1055a 0x30340fb406d9232 0x1b6036892713a2) (w 0x1b47318deb22c1 0x265c01d80230236 0x5846f5892082c3 0xec011811b00da))) (q (q (w 0x94c07e406d932e 0x30344dd899d0e62 0x26d43a384db1bce 0x37ac4de89b70182) (w 0x265c01d806d1362 0x3804115406d8046 0xbcc03640fd8aee 0x46c09689208237)) (q (w 0x1462011c06d0046 0x4e41dd81991526 0x1d1c762854f182a 0x9bc143894a80db) (w 0x2654244806d022e 0x15d401d81711336 0x8c3ac86090152 0x1b64c789970e8e)))) (q (q (q (w 0x3cc2a7806b01a1 0x4e409b8ec50332 0x10d4565406b8022 0x19ec2f88d290162) (w 0x22e446f83fd1b16 0x227c44e869510a2 0x2b245c888fd0776 0x74c2258a1b186a)) (q (w 0x358409d8b51073e 0x46400580f709aa 0x26ac399866500d6 0xab400889a3134a) (w 0x30414580a90aea 0x1d6430484c31eb6 0x1352058c4890e8e 0x1ac1cf811911ce))) (q (q (w 0x26644c88b710d96 0x5c42618575055a 0x3d6c05484890162 0xec036898f132a) (w 0x4ea01dc023132e 0x16e4771806b9466 0x1d1c3ab81650b5e 0x265c01d80a90aea)) (q (w 0x3b0a01dc98b0046 0x9ba036c00b0232 0x8c01d80b185da 0x265c1618023932e) (w 0x153c76990148077 0x1cf427984f10776 0x7b401d40d18d22 0x3de00489d08077)))))) (q (q (q (q (q (w 0x8c01d80b10585 0x265c25b8023932e 0x36143fa8ce68077 0x91208dc1a50ac2) (w 0x265a0b0c23d0446 0x246a0b2c0231b22 0xee01d816505e6 0x35e458884371d9d)) (q (w 0x596060828b0986 0xec4cb81c30045 0x2c605884b68077 0x6ee4a580011331) (w 0x265c01180b10075 0x42c10a85f28047 0x203c69d88d715fa 0x15a4157403b90ba))) (q (q (w 0x34c2058c75f078e 0xec5ed88eb1712 0x1d7c27e85591a16 0x171c30586650d22) (w 0x2d9c5ec403b8162 0x30d2058c519055e 0x1ff45098129074a 0x2ba085c8951116)) (q (w 0x1f0459740af8b92 0xac41c58ae88387 0xac419841ed8722 0xa3a0fbcb7f04f2) (w 0x8563a48fef0e36 0x1b540cb8693114d 0x301c1b241978dae 0x90c222820c8447)))) (q (q (q (w 0xcc41a082190476 0x1392115c2c90bf6 0x2efc26b81730682 0xa220a1c143098e) (w 0x75466d41738596 0xa1e8718e4084a7 0x1a947d582650ddd 0x2fda144c7c10596)) (q (w 0xa3e1cb839b0562 0x222a14ec5750261 0x12242d18bd10fda 0xf0430e8b4485a7) (w 0xc3630e8b0c85bf 0xb7a188c07b19b5 0x6fc02dc05b0916 0x14a43848a8e8633))) (q (q (w 0x1d401c4327836e 0x38ac0354039828e 0x15fc5198134865b 0x15d4616823a8683) (w 0xd92073c0e71466 0x3e8c31d80e704ce 0x1f0c29840e783c2 0xdbe15e836486cf)) (q (w 0x4fe2b2813f10c1 0xd9a1bcc7d70ca1 0xaf4345438783c2 0x2d521c4c2450bca) (w 0xe2e39883290a52 0x262a1c8c5291f19 0x3744ce43a581ba 0x1a121d4c9a7134a))))) (q (q (q (q (w 0x5521e3c95f0212 0x265c011898d0182 0xf2e4cd898b132a 0xd8a1e3c951078d) (w 0xa3e1478c010686 0x35321e5c3cb131d 0x26b21e7cf8d0e0e 0x3d6c4cb43d18752)) (q (w 0x8c4c643cb8796 0xcb603a832c87bf 0x6c46b183cf02b1 0x18541e0848909f2) (w 0x30ac36a41598a52 0x19b43358257117a 0xe2c5b6888f0ec6 0x26240db83990b5a))) (q (q (w 0x155c0ac89190022 0x1cc429482d30aa2 0x26642f484890c2a 0xf7c27c89951326) (w 0x24cc1e589970182 0x95e0e3832c82b3 0x5664c781591315 0x2a2a196c5591335)) (q (w 0x265c4c487c905e6 0xe2e1f7899905de 0x24b44af8257121d 0x26b4008892c84af) (w 0x22dc01a8d048797 0x2a8c2af835706b2 0x28cc0e3802d11f6 0xefc52381370272)))) (q (q (q (w 0xbb44a5843900f6 0x45fc30582a30c26 0x1a4400880ad1312 0xe2c4cd89931232) (w 0xcb41f780c10046 0x26544cb815907be 0x24ac00889aa8547 0x6dc137891886b3)) (q (w 0xa8e4cb82a30362 0x265c1c5cf5b1331 0x248c00889a2877f 0xf8e0088918879f) (w 0x266a151c3bf0545 0xca439884fd14ca 0x156472243bf8a52 0xefc15f83cb07d3))) (q (q (w 0xfc67018988877f 0xefe4cb8995077e 0x1dd43ed82ed03b9 0x14b44cb43f386ea) (w 0x5641df83f305da 0x5664cb83df0546 0xfa41e583f1132d 0x6c40db82bf132a)) (q (w 0xa8c1ef899702b2 0x28d40acc98f1266 0x2adc55942a3932e 0x10341d389910ada) (w 0x1674701875b1336 0xe9e3ea80c11326 0x4b44ca898b1312 0x5641ef89970546))))))) (q (q (q (q (q (q (w 0xefe51a89968547 0x262415183e3132d 0x4d21f4c2ef0547 0x295c5238a5903f2) (w 0x1d42da43f18396 0x67c47d82d510ea 0x252c2b681a7194a 0x2464206875907e2)) (q (w 0xc741ba8793199a 0xf043ba80c121e2 0xefc096884b02e2 0x26341518159132e) (w 0x26544c5802307d2 0x69e3ea81dc833f 0x265c0d38ba100c9 0x5640cf812d07de))) (q (q (w 0xfac1ca41599266 0x255c0f681091772 0x27a40fb91070ab2 0xd142a58e690f92) (w 0xafc4d2848909fa 0x3044e789b513ce 0x3744c7419f931a 0xe0c64c41ed931a)) (q (w 0x1e340cc81d90eba 0xd142a587c9220e 0x26ec48e84fd0ab2 0x444c681ed1362) (w 0x7dc0cc83c683db 0x26f41a2854b220e 0x275c4fa83cb14d2 0x67e0cf898d03da)))) (q (q (q (w 0x3040cf83d11341 0x299c3ab419f931a 0x265c0ac819f0e86 0x1f244cc419f8046) (w 0x18c21141ed83ba 0x1c5c77a4063a156 0x67c0f689888547 0x7b6179819f932e)) (q (w 0x1f242d287130141 0x56400881ed06b2 0x26544c48997033e 0x13e443389568143) (w 0x26d408281c10912 0x27a420181370276 0x2bac7ad87170aea 0xbbc49280e11dea))) (q (q (w 0x55c06089cf13ce 0x134439088b0833f 0x2820f6c3ad0832 0x15d409d42d585de) (w 0x5244af81950382 0x152c0ab8381125a 0x25b4342854f032b 0xdb44a5431d81ba)) (q (w 0x22dc367868f1766 0x294433388c10cc6 0x95c3a187690f62 0x13e418e81ab037e) (w 0xf0430a80dd0912 0x59c09a431d8a96 0x3e1c22d81910346 0x108c5d9843b0892))))) (q (q (q (q (w 0x3040a3858f06da 0x294453987430332 0x1ec4882854b1182 0x39dc0c041478ed2) (w 0x156c0ca4147828e 0x3c00141678a9e 0x27e440685330982 0x223450e83cd167e)) (q (w 0x2d142d5802f1112 0x13e424486150782 0x6540a382568007 0xc0cc81ab037e) (w 0x37418e810502ce 0x246415180bc805f 0x5644c6819f005e 0x8c16a898f132e))) (q (q (w 0x444071402f8142 0x14b43ed40e38382 0xc4b6414783ba 0x6ac2ad81471376) (w 0x24ac07980e312ba 0x67c16a898f005e 0x8c4cb898d02b2 0x28417680a106ea)) (q (w 0x13e41c18866805f 0x4dc4db81d3020a 0x15d4201813b12b2 0x2e6c17680f301c6) (w 0x2bac77a89490e2e 0x152c16a892701e6 0x28401789d113da 0x8c4cb898d02b2)))) (q (q (q (w 0xe944c7402f877e 0x2642050c3df02f2 0x147428f81ed0076 0x10ac21c873f0eea) (w 0x1d7c39888e91446 0x224477988fb00f2 0x15643488d0b11de 0xc54045403b89fa)) (q (w 0x30fc3bb877b1296 0x288c4488ef30076 0x156468588e911de 0x1a443af873109fa) (w 0x5640508171131e 0xee1ef8997005e 0x1b5c13d8d470d45 0x284c51188bd1926))) (q (q (w 0x2e5415b888b111e 0x156c0d284890b56 0x18244da86650212 0x1d5420189d912ae) (w 0x8bc27e829703ee 0x273c4d280db13d2 0xda4198408b8182 0x253c3de81f68143)) (q (w 0x1dc4cd4147937a 0x252c4cb8159038a 0x156c2a7803b19de 0x1a1203bc98907be) (w 0x1ef44cd40038006 0xc0d2894b03ee 0xf7c01d808b00ee 0x59e4cb8159005e)))))) (q (q (q (q (q (w 0xf2406c88430215 0x431c743841b10ba 0x9c44d985ab1782 0x1d0c14b8109034a) (w 0x1cc40b389bd028e 0x22c03b84fd0e82 0x56401783df0076 0xe6a03bc989132e)) (q (w 0xb243de839d0142 0xe0c4ce89bd03b2 0x5644cb80770912 0x39944cd40778076) (w 0xec03b8ba10872 0xeaa01dc98f132e 0x1de30a8269157e 0xee4ca82ef0075))) (q (q (w 0x2d0a045c7bd1ce9 0x350a050c52508fa 0xbcc01d40d9909e 0x38407189568077) (w 0x42e0ab80c1124a 0x22e48d808b1225 0x4407980e31299 0x22e4cb83cb0116)) (q (w 0x28fc20086950061 0x237457e8b3f1fb2 0xf042d08f7511ae 0x38a018c6650912) (w 0x24744a7814781e6 0x524071895e82cf 0x25520a4c157125a 0x55c491811f01c6)))) (q (q (q (w 0x1364079891881c7 0x203c0188fd10a3a 0xf941cf83a106fe 0x1d0c12f80e30b8e) (w 0x18541e0831f0292 0x22c4cb810b02ce 0x26344c7855b0ab2 0x56401d854f0046)) (q (w 0x156c0b384f9005e 0xec4c6898f02b2 0x6ac00140318046 0x147425e8bd08117) (w 0xf941cf84d909aa 0x3cc22b83cf0b8e 0xf0406e89190796 0x444ce411f857e))) (q (q (w 0x2762008c11f123a 0x1d6412f86090b9e 0x472980db1116 0x55c06080e10216) (w 0x115c07140db863e 0xb5c61540e18292 0xcfc0f887e310e6 0x12f4170802d13f2)) (q (w 0x136426880d51b86 0x1dc1cf83a310ba 0x3842e3866507ca 0xf0406e851d0a4a) (w 0x36c3a0808b05a6 0xc7c39884891632 0x5644cb80111316 0xec4c7802f131a))))) (q (q (q (q (w 0x262a008c0310046 0x2634008803189f2 0x1f6a008c023131e 0x100c3ad874307c6) (w 0x1dd400884390076 0x2462008c997005e 0xbb44cb826f0076 0x2b448c40118022)) (q (w 0x460088994805f 0x459201dc40d0eb5 0x1d5c38b88251d16 0x14fc0ed87d50b8a) (w 0x444c487d50076 0xee177899702b2 0x56401d87dd1231 0x4b4008403b8022))) (q (q (w 0x69c5d0403b8076 0x4b401d89970022 0x194008408b8022 0x265c045803b07de) (w 0xee2ae81068023 0x26aa032c1cd051d 0x2d92045c7c50fa6 0x2cfc4c883fb0cf2)) (q (w 0x1b645a2888d0c1e 0x36e0d880590916 0x7c3478fd91321 0x11cc28e86d31792) (w 0x2fb45e08b7910ee 0x23ec032894b176a 0x169449981b101b6 0x1c4c38a85590782)))) (q (q (q (w 0xb2c4cc898f1326 0x14040608ba10eaa 0x44205808b07be 0x14e44cd401f932e) (w 0x265c008801f00cb 0x367c555899c803f 0x22c360801f01b7 0x265c51a89970022)) (q (w 0x23bc87586f4803f 0x2fb45e08b6708e6 0xc0c4a58bb5034a 0x15641e083491266) (w 0x2e84165898f1326 0x102c1ef80c10a02 0x36c3af89970022 0x7c4cb80110d82))) (q (q (w 0x265c0328010803f 0x1f4c5d0401f803e 0x3b540088997003e 0x7e4cb80110816) (w 0x7a032c4fd131d 0x252a00fc2f305de 0x6944c4893314a6 0x15443b0408b8362)) (q (w 0x265c3e2899881b7 0x376448d40e18022 0x7c4cb80110816 0x2462071c99704de) (w 0x51c499410b803e 0x1564193810b023f 0x26343a080e10782 0x265c008840b0eb6)))))))) (q (q (q (q (q (q (q (w 0x38c4cd81790046 0x1d6c3e2899b0376 0x444cb840b01c6 0x265c137810a81c3) (w 0x38607082ed01c7 0x3843a186e90021 0x1b4c08740e1932e 0x15442ab810e828f)) (q (w 0x1b046cf89888293 0x59e4cb801102b3 0x5e6011832d1319 0x440c0c5a91331) (w 0x113408f4191932e 0x2464000875f1296 0x5e40c887311336 0x36f400f80e102ce))) (q (q (w 0x47e00889970816 0x444cb82ed02b1 0x42070c11f01c2 0x4b44cb898f0966) (w 0x168a070c0e1131e 0x4c106411f8922 0x101c685804b0d1e 0x318446b84731482)) (q (w 0x44ac49981b714fa 0x1ec000870b1296 0x262c4cc87170b9a 0x266c2ac8759005e) (w 0x12cc4c785a909f2 0x265c060840b0216 0x8c00f898d0022 0x38c17680e301c2)))) (q (q (q (w 0x38c17685388003 0x64cb80110002 0x2008c505131d 0x13aa009c91905ee) (w 0x3004199834306c6 0x8e1788000803f 0x1282070c51f1071 0x210c69884091a8e)) (q (w 0x217442c8197102a 0x264a071c401001e 0xeec60a410b8e9a 0x264c057899082cf) (w 0x2634003899a82f3 0x26fc00389d68323 0x65e0da8998832b 0x33ac6c38d7d10b1))) (q (q (w 0x10bc252419f959a 0x68e23e852507f2 0x2bf46198f9f0619 0x7667bd8d748377) (w 0x1c4e041dd980a 0x1c49c41ed93c2 0x114475f41f1928e 0x8be29285c0841b)) (q (w 0x2bea12bc0091319 0x87400c8d071b6a 0x97470e800a84df 0x452c1d78d9b0b16) (w 0x130c56f84d50a6e 0x270c004914084e3 0x208c1e2427b939e 0x144c14880ab0b0a))))) (q (q (q (q (w 0x40038d53115a 0x2144c6801300f6 0x2712147c0130c12 0x207bc28f01ee) (w 0x413d80f7195a 0x3e8c24b863a81ef 0x4c16587d70fba 0xa3e2f58ea484f7)) (q (w 0x1f5c7d18abb0c75 0x3f214bc57b0596 0x3f60ff8cc10ae2 0x263407b898f0026) (w 0x90612089a481ef 0x77207bc0f71325 0x32ac89189c100f6 0x187c36086090026))) (q (q (w 0xac4d741dd8002 0x77400980010c56 0x3f44d842a381ee 0x18ac0ee82a30762) (w 0x776009800101ee 0x4c360802b1421 0x407b861f13b2 0x186c21e40f783ba)) (q (w 0xb2c3eb835f0c76 0xa5c612863a83bb 0x1c04682cb0fae 0x1dd48bb80130002) (w 0xf844c4408d8002 0x3f044cc42979332 0x4c2618d931466 0x118c0ec408d811a)))) (q (q (q (w 0x2344ca41d980f6 0x8c120408d931a 0x2634009808d13c6 0x30140ec408d931e) (w 0x8fc29f84d283b3 0x1d441c789330986 0xa5c4c8898b02fa 0x3dc39681d922ee)) (q (w 0x1cdc4c68013011a 0x2364c980230002 0x263c04681910001 0x12642be828e811b) (w 0x263407e808c81ef 0x2364c789930026 0x1e4c4c781dd1311 0x3f601189950026))) (q (q (w 0xd020becca90001 0x252c0f0835f148e 0x16020ecc0131312 0xd7c7f08a330436) (w 0x15403d84631312 0x263c00081d902f6 0x3f404680230026 0x12a40428b7a81fb)) (q (w 0x266c65687bf0d4a 0x5f422980130002 0x266c3e181b882fb 0x23ea0dcc0131312) (w 0x39c14d82c9197e 0x13fc14988c70b9e 0x2dc41b385e91316 0x26440f086430f86)))))) (q (q (q (q (q (w 0x26544c481971336 0x136c396817d0372 0x407e800d0e76 0x8c009808d131e) (w 0x18ec1b7839681cf 0x45da07ec7c303c2 0x4006851104f6 0x5f6046898f01ce)) (q (w 0x7644ca817b00a9 0x8c0be898f0002 0x4c073802b011a 0x1efc07b834e82f7) (w 0x3dc13d89ac81ef 0x4e207bc4450a22 0x5f6009813503f2 0x12610d80490c05))) (q (q (w 0x3f841188f2502f1 0x1245198373154a 0x78407e874902fa 0x11142e689891336) (w 0x5ec01180f70b92 0xac4c78001001a 0x4c04684db01ce 0xebc05540499326)) (q (w 0x118c1eb8d53090a 0x2ae144899a811b 0x266a073c0231311 0x31a207bc01302e6) (w 0x37c4a58145203e 0x93c5be8749132a 0xac415e87d90706 0x1041cb85fb0536)))) (q (q (q (w 0x1674000874f19de 0x4c0ea85ed0092 0x147411185fa8083 0x26547c2902311f6) (w 0x75400084fb1316 0x17b4024855b0026 0x385446780411122 0x3dc4cd898b132a)) (q (w 0x12427d801301e6 0x4006873b0bda 0x50c14e404181ce 0x29c10a897b031e) (w 0x4c0ea80f3013a 0xac410c83690532 0x31bc09840a78d66 0x3e1447d80750456))) (q (q (w 0x2244053894b0ab6 0x262c4ca8e15119e 0x12427d84db06d2 0x3cc000873b0bda) (w 0xcc44cd801303aa 0x10607380f70082 0x11cc4a58cad0a69 0x266c6698e430172)) (q (w 0x1cb400984530596 0x17b402484fb09b6 0x4c2053c0010e76 0x2dc451981ff148e) (w 0xb244a580370132 0x6640d08a2300ea 0x261456888c711f6 0x265406f84891c2a))))) (q (q (q (q (w 0x4c2ce872d1316 0x14a4000873b09f6 0x14a405385ed0092 0x12407380411266) (w 0x2c9418040418bda 0x26540568b71006e 0x262412980ab1266 0xfbc015807b08c6)) (q (w 0x13ec00980230082 0x3439d85ed0092 0x400689990002 0x1aa01bc0010322) (w 0x126c0ba4041808a 0x49426f80cd07ea 0x90c098821b020a 0x252c7c288fb00ea))) (q (q (w 0x2cec448851106c6 0x303c47588ef195a 0x1cdc1c983551412 0x156400084fb09b6) (w 0x114c2f68049006e 0x754079898b0596 0x1bd2035c0e70026 0x11a422e8299070a)) (q (w 0x1aa410c85950862 0x24cc0358331051a 0x39c165845309b6 0x26540fb805480d7) (w 0x1ac3ec80011266 0x343c9859d0e9e 0x17b402480370002 0x86c519405581ce)))) (q (q (q (w 0x291c03a82430262 0x252c47d81ff0596 0x6643048cad01be 0xca432083391896) (w 0x13ec02a8bcb0a52 0x12401b85590002 0x15607380130bda 0x6640228a3300e1)) (q (w 0x2f2c32083391296 0xfbc03d82531266 0x156400084fb00aa 0x4c2f68049006e) (w 0x4006899901ce 0x1060e48040808b 0x24ca02ac0451319 0x252c2828bcb050a))) (q (q (w 0x402a82731316 0x262401b85ed0092 0x912035c0130046 0x114c1658575177a) (w 0x304c76189950226 0x135426989332296 0x26644c5894b1dee 0x81408582731466)) (q (w 0x1cb403580550986 0xdc2f680490002 0x8e00980231312 0x114011808d1319) (w 0x20c406440238026 0x14a47a04037822e 0x5cc72189331296 0xd2022c0130596))))))) (q (q (q (q (q (q (w 0x138c13b85f51a5e 0x324c36b8d270e0e 0x38c21785250112 0x3842448251105a) (w 0x264c1e08045132a 0x288c50984ff0046 0x231457e8a1d118e 0x22f4467889110ae)) (q (w 0x43968d8d119a 0x1c0c28e8870806b 0x4144348dcf0a9e 0x784321817d0bd2) (w 0x231450e8035131e 0x266c4c584ff1b1a 0x37a439689931716 0x39c000800d0046))) (q (q (w 0xd600081970026 0x263c4fe855b1fd5 0x24cc2f483870002 0x344cd84331296) (w 0x8c009802b0002 0xd403d82530082 0x40cb801301ce 0x158c40b4035931a)) (q (w 0x323c0c98a1d101a 0xc1c1e088c50d36 0x264c5c5898b0ea2 0x439684fb0ab2) (w 0x1a840ec40458046 0x7840be81051316 0x1cb40228049131e 0x401a80231bd2)))) (q (q (q (w 0x65c00980e706ea 0x13ec05d40458002 0x17a401040558002 0xde44ca81d9015a) (w 0x94c02a8049131e 0xd407383750082 0x1ec1f78001001a 0x40cb8013008a)) (q (w 0xa140094021931a 0x3ac07340358042 0x3742020c0210026 0x134c3a885610a3a) (w 0x4451980611296 0x130c10282731dee 0x5bc39680411316 0x266c00980e70046))) (q (q (w 0x16740008021000e 0x87468d80828083 0x11cc72289950986 0x24cc4a580810ac2) (w 0x39c03d803518ee 0x84003899b0026 0x266401189930002 0x158419c40458082)) (q (w 0xd4030894b1266 0x262c10282730022 0x39c0208999008a 0x84003899b0026) (w 0x2b2008c59d0002 0x4c008860d0c32 0x4601189930002 0x8141af8b1d02f9))))) (q (q (q (q (w 0x444c780e703c2 0x417a80130042 0x4677882708003 0x215c4628a41089d) (w 0x158c5f34013919e 0x9b403640219fb2 0xac56081fd0bf2 0x8e00085930986)) (q (w 0x364c1ee886b0015 0x5c62840358e9a 0x39fc8a580230083 0x2b3c3a38516808b) (w 0x402280498002 0x1560cb80459332 0x1864cb80010b79 0x1ae00087c509e9))) (q (q (w 0x182015c02b132e 0x5544ca40418082 0xac4cb80c1015a 0x4020402b8b9a) (w 0x392c4c6802b013e 0x2664022805500c2 0x93c00083708057 0x56c31884a322d6)) (q (w 0x43a685c910b6 0x2b4c632800a8083 0x11ec2208f250712 0x172422280af03fe) (w 0x11600081fd0e9a 0x11441ec80690829 0x15600083ad0412 0x3a22030c7cd0bc1)))) (q (q (q (w 0x416d8b270f06 0x1b40b18c8880db 0x3df43a685c9015e 0x426181fd0c12) (w 0x2c12e914a80db 0x1c600080ed0202 0x2462030c00100c1 0xf481340818056)) (q (w 0x85c5ca823b0a9e 0x30c12786630562 0xb6438f8b5d1c92 0x40fe859105c6) (w 0x1c437c894a807b 0x644261803d0a3a 0x1b41a58933001a 0x2b4c17581010016))) (q (q (w 0x1544c584890b22 0x40fe8061132a 0x264c22285d6807b 0x6c401e868f0d22) (w 0x1c7c0058c53131e 0x2d7417189950202 0x18456982eb18fe 0x109c499850b0b22)) (q (w 0x7f402a898b0322 0xd2c006808105fe 0xf60cb80011332 0x4302036c1010add) (w 0x43842014071881a 0x420681fd075a 0x1034540899a8107 0xf601e89968113)))))) (q (q (q (q (q (w 0x2362c887c917f9 0x42c88b5d229d 0x27e1d489a08133 0x264c4ca85590005) (w 0x262c04f898f033a 0x263404c80890182 0xab420680710106 0x176c1a5802b03fa)) (q (w 0xae000803d1332 0x2340158b150101 0xae000803d1332 0x108c005850f1e4d) (w 0x39fc2c9826d0d86 0x40fe8ac10046 0x1fa011c00100fa 0x8f40b0824503c6))) (q (q (w 0xb2c3eb8aff0b36 0x1540fe80410886 0xd4201ec0010046 0x422180f11c9a) (w 0x8ec02381368083 0xedc130800b00be 0x1b0c63582d906a2 0xbac74b82e70fba)) (q (w 0x7f401587751582 0xacc2f3405f8002 0xac3ba8445015e 0x2caa038c00103fa) (w 0x2ad45ae823b0562 0x1fe0008edb1b4e 0x20625f8523027d 0x2ca041c1ab12d9)))) (q (q (q (w 0x45f5408985b6 0x10ec0258412811b 0x1b6000806c8097 0xe22044c0010111) (w 0x32242208b5d18ca 0x1114057807108f6 0x22401587750b92 0x18ca04cc00103fa)) (q (w 0x246204fc0010f86 0x173401740238046 0x29ac30c83cc814f 0xb3c117851f1026) (w 0x342c21585a7060a 0x288c27f87290ab2 0x22444628a41118e 0x2052055c75f119e))) (q (q (w 0x100429981a3001e 0x122412880e10782 0x1c44ca80df1326 0x263c16c83150082) (w 0x17c61e82eb1906 0x1dd42e68ac1002e 0x13fc1f781fd0056 0x215c4638a23118a)) (q (w 0x246400088cf1122 0x3e011898d014e 0x320c06f82d90081 0x2b0400b8c3d05d6) (w 0x40fe802b0eea 0xfbc0078d8d1232 0x1ca4011898d014e 0x3e000865d0056))))) (q (q (q (q (w 0x8f42cd803f0015 0x96c33a4023848a 0x351462588290aa6 0x2eb46b781b1159a) (w 0x231c511875f0a52 0x233c44888c51482 0x1cdc394850b0ea2 0x264c6c1807e807f)) (q (w 0x1b44ca80450016 0x290401f898f007a 0x262c2858751118a 0x263439b84c300aa) (w 0x1ca43ba85cd0322 0x23449980890056 0x1a2a01ec00103fa 0x456c03982650096))) (q (q (w 0x641d68451041a 0x7f4044802b0eea 0x7344a5403f8002 0x38d44ca88fb0962) (w 0x14a46b789851336 0x1d44467889104fa 0x439d87290a06 0x110c16580228083)) (q (w 0x8e00081fd0112 0x11dc4cd88350475 0x2ffc47d82c9013e 0x265404c89930782) (w 0x262c020898f0046 0x233c57e8857007e 0x1cec2818751118a 0x109c0468933007a)))) (q (q (q (w 0x22417e802b0e52 0x3c00082ff03fa 0xfc01180de807b 0x3c01e82ff084e) (w 0x2dd45208360801f 0x2de437e88890212 0xec69e80a1175a 0xf043af85591762)) (q (w 0x265a011c5290362 0x19fc771400f801e 0x4054807d0016 0x3c9437281608077) (w 0x179407f83b31186 0x1d6c38a826d21c2 0x7f4206825f16ba 0x3c060802b0eea))) (q (q (w 0xcbc184403d8002 0x1d643ad8b5d071a 0x166c005803f8002 0xab42068089133e) (w 0x116000800f03fa 0xb9438282d90e45 0x3fc5f5833d0406 0x12e000800f0f7a)) (q (w 0x156000853f19f5 0x17e00785991335 0x316447a913b1295 0x13e453f8319064e) (w 0x166c4c787170ab2 0x191c02f89870eb2 0xf0456090f10056 0x3044c985cd005e))))))))) (q (q (q (q (q (q (q (q (w 0x17e000800f1232 0x6640e0830f05bd 0x13e409b8135009e 0x2c01f803c80e3) (w 0x10342cd81fd0112 0x155201ec001001e 0x4007802b0eea 0x3c156898c807f)) (q (w 0x191c01d87da8133 0x1b434e8acf18ce 0x26417c898d1232 0xdd4007802b0eea) (w 0x291c041894a8077 0xe44499406d820a 0x4d4038804f0332 0xf0430e84f9026e))) (q (q (w 0x3a5c63540718912 0x1c40368207076e 0x17c48c89951582 0xf417c802f1326) (w 0x30401585cd0076 0xee000859d001e 0x407f833d1261 0x401d866080bf)) (q (w 0x2d0c05b8c9880db 0x12243af81b10a52 0x266c499850700ba 0x17c4c586092212) (w 0x130c34e8c671cc6 0x1b44c9898d1312 0x30401585cd008a 0x3282022c03b001e)))) (q (q (q (w 0x8c49980ff067a 0x287c4cd861d00ba 0x1b0400c859912d2 0x11427e90f10056) (w 0x262400780c11326 0x401d806d007a 0x223c6b789328033 0x266c42a87430096)) (q (w 0x262c1e080dd171a 0x262400c803f132a 0x1b427e803d1326 0x304015803b008a) (w 0x392c01e400f801e 0x3864005400f801e 0x455681d31c7a 0xae00082e68033))) (q (q (w 0xcea01dc00105c9 0x4174403d8002 0x11600082ea807f 0x3b2025c00101fd) (w 0x407a405f8002 0x1c6000810080db 0x7ca041c00105b5 0x416c40998002)) (q (w 0x29e00083368143 0x298a054c0010b21 0x456040ad8002 0x2ce0008346815f) (w 0x31aa05bc0011655 0x464240b98002 0x30e0008b9e8177 0x31fa064c0011699))))) (q (q (q (q (w 0x466840cd8002 0x38e00088d481bf 0x3562073c0011ad1 0x430240eb8002) (w 0x3c60008a4a81db 0x36ea079c00114e9 0x436e40f58002 0x3f600084b081ef)) (q (w 0x396a07fc0011a91 0x472f41018002 0x4960008ada8213 0x224a069c00101a5) (w 0x46d041318002 0x50e0008e7e827f 0x382a0a2c0011941 0x4740415b8002))) (q (q (w 0x58e0008c9a82c3 0x2aa20b7c00116b9 0x474641738002 0x5e60008d6482eb) (w 0x1fca074c00101d1 0x41a5417b8002 0x63e0008b4882fb 0x28120c9c0010d79)) (q (w 0x4498419d8002 0x68e0008a7e8343 0x2b520dcc00115a5 0x41f641c98002) (w 0x7660008d8e83ab 0x337a0eec0011d2d 0x46b541e18002 0x7de0008b2683e7)))) (q (q (q (w 0x3e205ac0010169 0x413e40f98002 0x7f60008cfa83f3 0x33720ffc0011cdd) (w 0x455642038002 0x81e0008964840b 0x48a104c0010679 0x406241238002)) (q (w 0x66e000819a818b 0x5a0b6c00102d9 0x42ff40178002 0x85600084dc841b) (w 0x7ea10cc0010e09 0x40fa41fb8002 0x88e00084f483eb 0x1742048c0010121))) (q (q (w 0x4325422b8002 0x8fe0008644847b 0xcd2120c0010c59 0x432a42458002) (w 0x94e00082c084a3 0x146a12dc0010611 0x407d425d8002 0x97e000866e81f7)) (q (w 0x1972130c0010cc1 0x40f242658002 0x9b6000851683cb 0x105a000c00100f9) (w 0x82401d407d80d2 0x9ce050824e84e3 0x279213bc9d513e1 0x274a13dc9a5181a)))))) (q (q (q (q (q (w 0x40c09a4195832a 0x40e10281d7047e 0x76c327836f0739 0x2f520ebc7c30412) (w 0x92404d41b38366 0x2a0c0f4822102ba 0x7da033c13300ce 0x544125830b0416)) (q (w 0x26e007814301a6 0x46476f846d00cd 0x4fc24a809b0016 0x5b2033c001015e) (w 0x1c640f4803f093a 0x1479b85df0272 0x35e42f180bb0052 0x50c29b914b00ce))) (q (q (w 0xfe00780af0986 0x7a4357849d0571 0x32405387850f0e 0x35e40f0822b0276) (w 0x452c05784c30522 0x7a204dc00f0286 0x7840b6813b093a 0x4646bc8f3703e6)) (q (w 0x452c04d803f00ce 0x130c05781430a6e 0x1cdc4cb403f801e 0x8ac0b5813a80cf) (w 0x130c1488d7903c2 0x3c0a1897b015e 0x32c42558b6a8137 0x1cbc75640c9801e)))) (q (q (q (w 0x3c06489dd1286 0x1e4c6528df48193 0x32446b8a411296 0x3260a1851d00ce) (w 0x98204dcc510135 0x26e4cc809b0192 0x117c37982bb03d1 0xf9c05387870276)) (q (w 0xf7413681f303c2 0x1d346c980350d4e 0x26c77a914b007e 0x246426180af0286) (w 0xd64c7898d132a 0xfe4cb812720e9 0xd601a809b9312 0x29e09f8aa10015))) (q (q (w 0x35e401b87190261 0x2ec00081171eca 0xde00784c3015e 0x7ec19140c99232) (w 0x7040e38a470126 0x2146ef813704a6 0x24e057807b043a 0x29a064c0c91319)) (q (w 0x44778805f0b0a 0xd404d80c88023 0x1c40fd802a806b 0x3b0c0b581448057) (w 0x5ac300409b826a 0x46408981090016 0x2bc261897b0136 0x262a04dc0bb0286))))) (q (q (q (q (w 0x464089800b027e 0x2bc01b809b0a5e 0x12247f88ad0814f 0x4fc7f380a70a0a) (w 0x14bc08c81130016 0x147401b809b012a 0x3c36080af0286 0xd4033907518a2)) (q (w 0x26244c7898d132e 0x8240e28ef8806b 0x34e1ba8260814f 0x4943c787cd0d11) (w 0x452a089c00f0152 0x7d408984cf1e76 0x13bc223814502de 0x6e456c8073182a))) (q (q (w 0xa6208cc13f0152 0x165c127846b0562 0x44c3b5876d1e06 0xaf40fa823a8227) (w 0xac40f383928263 0xc4c267824f00c6 0x36042e98f03028a 0x4c456c84c3002e)) (q (w 0x4fc0058119008e 0x6e429b814f00e6 0x93a031c0110152 0x11405082370532) (w 0x105c20884cf042a 0x452c031845f08d6 0x10c56c80110226 0x2c08c80470262)))) (q (q (q (w 0x2a40dc8073027e 0xb2c3e683948087 0x7d41b140638152 0x112030c06100c6) (w 0x724089c00b03f6 0x85c05241318372 0xa0c04b413380d2 0x1e6c2708ef313ee)) (q (w 0x201c52088910306 0x158446888c5119e 0x252c4998301034a 0xd5405289951322) (w 0x10c0168105008e 0x3bc4039800b0232 0x54c39b8793027e 0x3c05481b902fa))) (q (q (w 0x1e643ae81248087 0x18c61f83550a3a 0x265469c8a411122 0x9c60988c5119e) (w 0x24cc4c5872b0ac2 0x5f402189911296 0x54c39b83751332 0x52c6b04043801e)) (q (w 0x11e041805f19c2 0x7d43ec82cb014d 0x1a441e1405f84f2 0xb40d4899307a6) (w 0x3c4628afd1322 0x2c0388100805b 0x14740cf8811005a 0x233c2a78ad11122))))))) (q (q (q (q (q (q (w 0x6c40138e170912 0x24cc4c58cad132a 0x5f400880610372 0x26444cc872b0152) (w 0x54c39b84c30086 0x46007803501a6 0x46a016cdc30225 0x3fc099851d0fb2)) (q (w 0x7ec00587750f26 0x7d412782b101d2 0x12c01d80a1011a 0x3e1447d40438412) (w 0x233c1aa88910bf6 0x262c6568027093e 0x24cc2b082090086 0x54c39b89911296))) (q (q (w 0x2a021c00f0e52 0x1a3c0dc813f08fe 0xc543048433195a 0x15846c283b514f2) (w 0x10c0d885291296 0x1ca43af81530e6e 0x82402f4043801e 0x6e4089405f811a)) (q (w 0x10c02f893280c3 0xed2031c7930eea 0x2a84429854f0866 0x11c0054071801e) (w 0x130c3ba813f00e2 0x6a405f800a808f 0x8e41c9899306c6 0x2bf452081cd0372)))) (q (q (q (w 0xcac18d847308fa 0x23ec2a78553062a 0x2b44462838f1aba 0x9c4c283b51896) (w 0x2644023898b195a 0x17c03181b10a52 0x1cdc3c984c30086 0x3c394877502a6)) (q (w 0x4601a80d30022 0x263a021c04b04e1 0xbfc13040118022 0x46008803506ea) (w 0xd6034821b0149 0x86c34790e70485 0x11e034846308fe 0x93a008c0111319))) (q (q (w 0x1840fa80a10266 0x12c04682090086 0x46008899680bf 0x1863388ad7048d) (w 0x18e4c684b70021 0x1e4c03187db0451 0x3c4c840638022 0x26343a380bc80e3)) (q (w 0xee408e8bc4812f 0x31243c28130814b 0x33a053cacf1dc6 0x24644c984890a0e) (w 0x3046f68097132a 0x1240be8747043e 0x444c680a70a9e 0x263c03180711312))))) (q (q (q (q (w 0x312452f81ae80c7 0x1d1c2648994812f 0x130c0258d78814f 0xb400280bf801e) (w 0x18c161820901d2 0x14a42cf402d8022 0x26cc4dd89b5126e 0x1d7c58340e9801e)) (q (w 0x3fe007825f1332 0x277c49e852916c5 0x6c408a4101801e 0x305406883bb128a) (w 0xe7c1dc8bc5023a 0x2b7c7458e610392 0x171c26187930e8e 0x153c24485070202))) (q (q (w 0x1462080c00f012e 0x724448811d02ce 0x143c81185971ac2 0x141c080851d14be) (w 0x130c3c9874701fe 0x3fe24480970a9e 0x1d7c332872f1ba9 0x279c49f909d0a0e)) (q (w 0x3a407f82bf13b2 0x319c04b86090a9e 0xb0c00b83750182 0xb40088063014e) (w 0x2940e4402d801e 0x3a2c7308c4901a2 0x1d1c3c984c315be 0x1cbc097851d001e)))) (q (q (q (w 0x27544d8860f0b8e 0x29c01689cd139e 0x4403182c30182 0x18c0088e6d001e) (w 0x38fc633402d931a 0x18e0088793159e 0x1247ae86350401 0x1d1c01680630eea)) (q (w 0x18e4c580111b3e 0x4ec052cb151231 0x178c63381a102d6 0xb402581fd017e) (w 0x18c1f780110986 0x50c52f8822814f 0x1e4c04b80a5006e 0x89201bc011005a))) (q (q (w 0x29c01b8c671c3e 0x443a3802d0182 0xde007806307de 0x2b3c63387d30449) (w 0x30403183ef006e 0xde007802d0022 0x1e4c56780490fb5 0x246400880370d82)) (q (w 0x1dda024c02d162a 0x2dc42a78daf04aa 0x26643af872f044e 0x3c348873d0d82) (w 0xdc0248e6d00e2 0x3044c98011005a 0x2a008c98d0022 0x2b40ce802507aa)))))) (q (q (q (q (q (w 0x9604283c5080e 0x105c016c2c70845 0x87403d80851aee 0x9cc07a4037801e) (w 0x126229828d04a6 0x3e0a031c14d0021 0x37fc010884d023e 0x2bf4448842b202e)) (q (w 0x1a6c51180cb143a 0x231c46288cf06ae 0x171c3a88c0f060e 0x1d7c2ac873f0c1a) (w 0x86038872909f6 0x262c0df80ab0ea1 0x1d403d88fb195a 0x13ec39f89930092))) (q (q (w 0x24cc4ca800f0e52 0x13ec3948559089a 0x262401089190ebe 0x109c0088063132e) (w 0x1e140564021932e 0x10e43ad8717028a 0x6044ca40858806 0x12540e740978042)) (q (w 0x35e415a897b190e 0x12c07a81fd0186 0x1c5c38c800f0056 0x29e2058403014b) (w 0x68c1a684af1295 0x1c5c38c872f0126 0xbc4c581591232 0x2ae20584f90eb2)))) (q (q (q (w 0x2fe499872f0899 0x1dd41f780a7005e 0x1c5c0fd8192805f 0x346007875902c2) (w 0x2464068802f1311 0x102c3af85590156 0x2ae05f8990805f 0x29e0078775014e)) (q (w 0x29620587750149 0x1bc41e6866316ad 0x8bc239868f1026 0x183c083827f1f72) (w 0x15644c9898b0b8e 0x2fe3978a650ebe 0x3d401d82b5062a 0xc5a068c0710096))) (q (q (w 0xf0405f8fb91a7a 0x264c4c585150c1e 0x1c451580d10142 0x6f420580c10e7e) (w 0x29e2ac875f014e 0x29c055c00f0155 0x2624017875f0ab2 0x2654008802f00ca)) (q (w 0x26aa010c0970042 0x82017c9a9001a 0x30c105409798a2 0xf14269872503ba) (w 0x3cbc4ca40a7801e 0x24640358994817f 0xbe404b8999017e 0x58c4d5406b8042))))) (q (q (q (q (w 0x1ae04b806b134e 0x82a05fc1450eb1 0x2fc38b826701e2 0x3c057875902c2) (w 0x2652061c919017f 0x25c01080c30ca6 0x6418c88fa81a3 0x3b4055898b1326)) (q (w 0xc448c800f0182 0x84008855901a2 0xbe4035875f012e 0x194c05f40218042) (w 0x8601089888063 0x27c2035c42d1251 0x65c4cb40979392 0x2fe3928d788157))) (q (q (w 0x4c2068c04303f6 0x29942198315006a 0x24cc0d8852903f2 0x265402f83750e52) (w 0xd60698997001e 0x3c046804b01a1 0x24cc656804080bf 0x10600783751316)) (q (w 0x17c4cb80210022 0x840698065006a 0x34c17f80630022 0x265201ac9970042) (w 0x84c06b40d1831a 0x4a40b48ceb1f12 0x213c4448bb519e6 0x23ec293801f0ff2)))) (q (q (q (w 0xb7c02d835508fa 0xf04499839504b2 0x2a40be80b50116 0x136c3c989991326) (w 0x17427c83750ab2 0x1c43e980c10c52 0x34c6cf80d1132a 0x7e0088021006a)) (q (w 0x24cc5d68d4d0045 0x2944c885c70c1e 0x156439f84c90d3e 0x367c4ca800f09f2) (w 0x69402d408b81a6 0xc0c579894b11f6 0x264c01189330412 0x13e406085590e7e))) (q (q (w 0x1c431487d300ba 0x26546cf80d30116 0x440108035003e 0x2b2c1628988803f) (w 0x34542f8903d0856 0x288c52088910502 0x233c1508c0f060e 0xc0430f88c7118a)) (q (w 0x1cbc3af85590e7e 0x1c407289970cca 0x86031801f0022 0xd84065870d07ed) (w 0x17c481e842b1596 0x290444882811a2a 0x303c1838a23143a 0x231c46288cf0542)))))))) (q (q (q (q (q (w 0x156439f83010c3e 0x265c332872f0ebe 0xd605780848047 0x262a02dc0791acd) (w 0x3040aa8919006a 0x844403813c806b 0x325c01988f10642 0x252c082835b1c62)) (q (w 0x23ec2328e27026e 0x20242258483091e 0x262c053851d2296 0x24cc15380dd036e) (w 0x156405789891326 0x3c311817d0182 0x266401a80711232 0x182c39f80b08067))) (q (q (w 0x23ec02d80ce806b 0x3740c5898b0872 0xd41dd86910c16 0x26240b8855900e2) (w 0x26640be8ba900ca 0x4400f80210066 0xd458a8032806b 0xce010801f0022)) (q (w 0x1d6c21c82231239 0x3741118924806b 0x2f6a02dc0c107de 0xa9c4c98b710c12) (w 0x262402d80350eb6 0x3c06086c10ab2 0x264c06e8a8a806b 0xd458a874f0182)))) (q (q (q (w 0x1e4c36087750fb6 0x4400f80210066 0x1f2406f8e1a8043 0x1b0403189990152) (w 0xce0078021003e 0x34c032802300e1 0xcc010801f0022 0x10e403e81308047)) (q (w 0x247418a83bb08e6 0x378430582af157a 0xafc33280dd044e 0x3c3af855904be) (w 0x51406e80bc806b 0x304104804b1326 0x1cbc3328dd71266 0xd43af855900e2))) (q (q (w 0x264a02dc375002e 0x19402d8071044e 0xcc01180c1006a 0xdd400f80110ab2) (w 0x464c78021002e 0x80c5d2401f83fe 0x4d2010c4c3015e 0x22fc08640238222)) (q (w 0x45c36480338272 0x4ac27740358396 0x7c4cc405b8336 0xf601e840e803f) (w 0x26244cc80a9018d 0x196004898a80c7 0x40a03cc17b0021 0x246203ec919025a))))) (q (q (q (q (w 0xae2042c01103fe 0x2d6c05085b908ce 0x8ac015813b00b6 0x7401484990aee) (w 0x40108b111af2 0x130c10181430176 0x4b448c8009015e 0x760428011001e)) (q (w 0x45946df82950de5 0x243c98e6104c6 0x9a010c00f0022 0x2bdc5c485d50466) (w 0x1e5c47488eb1426 0x1bcc03f868f03d6 0x8464385b10b6e 0x4b4165872b0bda))) (q (q (w 0x443eb8aff0986 0x42002c00f000a 0x3602010c2fd00c6 0x303c002854f0216) (w 0x1cdc098839506aa 0x1f5c09682cb007a 0x130c3af87750f26 0x348c6af40058022)) (q (w 0x81c565916506ba 0x148c33186731cc2 0x312c61882750a3a 0x4c0028315016e) (w 0x16451184811482 0x1d4447d88c7118a 0x3b457f850b03c6 0x1cdc09382571316)))) (q (q (q (w 0xb2c3eb80710e56 0x84008812d084e 0x265c499800f1296 0x1a5a002c079003a) (w 0x44091812d006a 0x12cc4c68005132e 0x192002c011025a 0x1400880710c4a)) (q (w 0x26340088611132e 0x23940a14005932a 0x65a009c091015e 0x7626d894b045a) (w 0x860e580af0045 0x3a6a011c1b5012d 0x1bdc643868d216e 0x443c984a9043a))) (w 0x29801e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,14430085273),(1,279805582297442755326731681824),(2,8523743318),(3,17114521721),(4,15101255881),(6,16979533911),(7,229),(8,1835135),(9,9482675916309374640168),(11,1581209),(12,86321931632785),(13,1607853793696514108),(14,14094024110882331222081),(15,118207768682620),(16,123705729687592),(17,136353804157049),(18,8892321549808724811816),(19,13872496543862459400265),(20,42540407629089212037155181532780945448),(22,5192920853160968408161230264041671),(23,1116998269026361408),(24,1121528811856535593),(25,720660063086329896),(26,1013428124329910312),(27,77380550699836787249061928),(28,77077913047234800574930984),(29,12617924756),(30,9445876986159327191198),(31,16643530777),(32,495234352140895683295094431769),(33,12953469085),(34,12617810068),(35,911193691796321792870916423720),(36,1085494514326503464),(37,1286293),(38,609136323133350488997291417640),(40,513166747193309631127456441388985651634201),(42,15101214877),(43,1010265462141191370202492960793),(47,109964116074536),(48,2535558722513623106095966696579104),(51,16644038775),(52,110510113611816),(53,1116976278793805848),(54,10268876933),(55,84121834528808),(56,100),(57,110510717607976),(58,84122371432488),(59,34156139364759488244080713),(61,110511187370024),(62,123709487816728),(64,15385147557460805148701),(65,1466515),(67,8855464081656862548032),(68,1343635),(70,12953354397),(71,77077913394052657503928360),(72,128103373414440),(73,1085478021786443816),(74,864778000343506977),(75,138555109851260),(76,1315075283132653572),(77,118208037330984),(78,9408879905323732836392),(79,140202833617041),(80,1532083),(81,1052280468710870499102741045273),(83,990902429208969257),(84,16980123837),(85,16644751484),(86,14765670553),(87,1253525),(89,12685000861),(91,12953559214),(92,14094467225),(94,136905707028520),(95,1026930678216949892),(96,2040039),(97,1121523864053293080),(98,69288544861295081010376518256036216861),(100,10671013912),(102,15235252388),(108,1020094027689450611955363815449),(109,309520072249192119220941848608),(111,9445872512250809188540),(112,871547570758171730546591981641),(113,1148555906574942356),(115,140204713058477),(117,120960709066909),(118,15302459539),(119,8486529200182671515712),(121,140204712886465),(123,1148557009711145153),(124,123708817088665),(125,77078097730852168477679749),(126,140203907358880),(129,1013428124195692584),(132,108314513014918),(135,59485508672314747789346716269643661385),(144,117658348617879),(145,132506252222623),(150,1843241),(151,2576175539736601690325922993635401),(152,12617564200),(159,14430052485),(160,9445872501804441862332),(161,14765711513),(163,70617793137013418224916100399491547209),(164,59485508672314747789378245865685745737),(166,16644014167),(173,14765670534),(177,1139547611097202752),(178,631424684080498632357886230676),(185,366468035024979071254777266264),(186,77380661434346623454306462),(187,4462669912998103529001676059066508),(188,9408979020803647176863),(189,15101255837),(191,9445818460806795747517),(199,12617924761),(200,8456708182),(201,1026936177184415876),(202,1117015861346697302),(206,1802387),(209,945840042776731741),(211,1121520015763841064),(217,96718234826099057001472017),(221,4605452375013297035367884728215198222227152934),(225,1148550409083936925),(232,117658347577367),(234,53802659772108899043024988),(235,1148541612990898216),(236,16845668500),(238,14161313940),(242,8523409194030191550609),(246,1026889992394014806),(247,115458653790277),(248,702630819223224348),(250,11611185192),(253,11074052136),(257,15101288601),(259,1802373),(260,12953559197),(262,140204712763585),(268,16845865108),(270,132506789158952),(274,8855486620552901754921),(277,103364361756712),(280,91820295004200),(282,123709488111736),(286,1013420427614298152),(288,1148524018523152424),(290,9408623191348745543720),(294,5172638442649035714316601402818702),(296,77077913376021765313503408),(297,1085495065156059176),(299,15101141078),(301,8560127016499953066024),(302,120959433736340),(304,524312),(306,16643334168),(308,13208377720165559361615),(309,34155475169369098644045873),(310,1157564208965673113),(311,77078319244936979655761960),(315,138546787582048),(317,8486515702028105990208),(323,20771540433842114880613154476613959702),(325,1148544363515273416),(329,1693419987123494985),(338,111225787599526599590420497),(340,126037490230686425585352805),(347,3579060206902842753046),(350,106114751766568),(353,136903627710504),(357,132504104607784),(358,132503030603816),(360,31435650370187261385031688),(366,106389051217824415411085329),(384,13872496543863264813144),(387,38388007003778938716274776),(392,905311496569036840),(425,77380661380308377942892584),(434,140200686117036),(435,1148541613528064160),(453,17114800252),(455,113945944534690003401089053),(460,309519165702428382435561971741),(467,5050877122662227348065446791544857),(479,15100510328),(498,2535581005434330242940914612355140),(511,309520072655047512089650978848),(513,136905708085288),(515,8892267502764704342056),(525,224306412503116),(531,12885893145),(553,132506789404712),(554,299616552525263439123412410385),(561,128108608430120),(567,106390084249004992301891615),(568,77380587633869427754631340),(571,80274080735272),(585,314474553079768619039928582175),(594,1711436585126035516),(597,138548934615101),(601,136905372737576),(626,108313439240333),(664,1153061707440529568),(668,140204444622888),(669,9408924972109150609448),(691,38388006967746293205024828),(743,126035977494082992298827836),(748,107599010140684363212816420),(749,16980582625),(765,7121298999745717608488),(766,68916151104795462822035496),(768,720660062952005672),(798,1085494517682479270),(824,107599010100150317097787465),(827,38388006967746293205024816),(831,140202699579596),(832,17114800369),(843,12886147193),(849,38085258954455229361668140),(868,118208238657683),(879,9408947495606993559729),(930,126035128889807458127020068),(959,126035128849273411609174061),(968,111225344855152482161401903),(981,1153061708313116862),(1006,15100780697),(1012,38388006967746293205008432),(1022,3547417),(1029,3350821),(1043,9445881521099398504638),(1045,111225344855152483302187025),(1056,3547457),(1058,3320765255824928448549),(1067,3514697),(1073,38388006967746293205008422),(1076,36574286151890077655572502),(1096,3514721),(1104,14698127508),(1105,9298194926832661831741),(1118,3481969),(1121,1135012671898640540),(1138,9482639885309171630216),(1154,1049454175321366676),(1212,968358042457407620),(1213,14832746653),(1217,14020088508101261893661),(1218,309521584181288440345229762577),(1252,138552827412601),(1277,8265105220903373578304),(1278,123159664599129),(1284,14093884498194169839678),(1289,3416421),(1291,12618009843414641926169),(1294,3383639),(1295,1121506265894813760),(1296,2089320948503085798949074168365064),(1297,3416445),(1312,3383679),(1314,1121531563320606913),(1315,87421443301508),(1327,1135030266232430748),(1346,1157494381789249600),(1347,871556941372119782221796794399),(1371,106113677393950),(1379,38388006967746293205090369),(1384,2454463750953809599533818548191264),(1402,132506252427473),(1403,3449209),(1406,3383655),(1416,119860861976724),(1417,3137893),(1423,118207768879236),(1438,21103786600412696970201225015555588135),(1464,131956697178221),(1474,633901471333153050184327233708),(1480,126035128889807458127282244),(1483,2292179711696774792755625400336416),(1498,86867257270295),(1519,140204713058509),(1535,812122821762932697843678519313),(1542,136904298913985),(1544,3121509),(1551,8322490455),(1553,9445881522749001294014),(1562,13134644792563942072388),(1570,9445881522746920943823),(1572,136904097628375),(1574,106389051190797869844267039),(1576,16644571177),(1587,16712007895),(1590,16643530793),(1591,117658348609669),(1606,1085495067304075400),(1620,131956697145449),(1622,125357748330601),(1624,138553766912117),(1631,2454463750954141690464541191045137),(1634,9445881516149313994911),(1637,126035128867289459990429732),(1650,106113676836880),(1664,1153061709319618748),(1674,14020097521898996146236),(1685,114861087508177387602452557),(1688,108203214755541699464142895),(1699,114861087508177387602190381),(1707,103370942566972344440119369),(1712,9298167939327006572692),(1715,1044945627757215825),(1719,871547570758171728896317431833),(1724,1026936177184374916),(1733,111225787599528250737033264),(1734,13872496542763149090889),(1758,140204444623080),(1760,112713432015001),(1765,2535600813381616266739538607964192),(1767,103366958002694580072947734),(1779,139104932864215),(1781,17114800353),(1793,17114800321),(1803,299617157098894243277373513760),(1808,111225344855152483302383633),(1832,136905371926630),(1833,106389051190802268360810527),(1840,14765711556),(1841,140204444410049),(1844,140204712665245),(1849,1842020078028251140),(1858,107598678099293235598630948),(1859,309520676712101926535528972310),(1891,140204444623049),(1900,135254830145734),(1941,17114800360),(1948,8560329696078257004680),(1965,17114833145),(1981,123709689569481),(1994,9445881516150320652447),(2013,5192923331761425220952177470046368),(2018,3320765255824928448516),(2024,2535581005434293326934769056317472),(2026,136354877857879),(2031,2535581005434293326926520235851801),(2038,4624919264543238402428341316157472),(2044,16644751479),(2058,14093884498193834369118),(2071,14020088509751603200059),(2072,14020088509751603241019),(2075,13577312604388730724423),(2090,1157565304919687264),(2091,8855473093258928529472),(2106,10201538625),(2111,77380661420849020725223623),(2134,125732085665565219805011990),(2143,1044949476249239621),(2152,9408965512752537133215),(2168,15436013655),(2186,9150666049822886010953),(2190,7121168344774290382871),(2208,1035953272043544681),(2213,16980353230)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2743052 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0xae48980171299 0x16648880171269 0x1ac4cc853d0049 0x80c01b405b8952) (w 0xb420340379252 0xdc83a820301f2 0x3c096821d0952 0x1ec4728024805b)) (q (w 0xb448c84a9015e 0xb6096805b0eea 0xa4a01bc03f0022 0x744c588eb15ee) (w 0x844cb800500e2 0xfc48c8011025a 0x4b42598005006e 0xf4014401d8022))) (q (q (w 0x1e4c3eb81230596 0x5c49440298022 0x114c5c240379352 0xc1c434868f1326) (w 0xf44c58cad0ada 0xb2c0148bb51296 0x109c28187d70246 0x4409684db0f26)) (q (w 0x1cbc4cb800f0eea 0x741308071029a 0x4409684b3000a 0x1b43004005932a) (w 0x763648033163e 0x282447d854f03c9 0x210452089930366 0xd6c47188d70ace)))) (q (q (q (w 0x24cc255894b1a2a 0x4401a80051322 0x1f400f800f0eea 0x7e0338011025a) (w 0x263400f90751251 0x1d5c0968012803f 0x4e00887470eb2 0x1433b837d0acd)) (q (w 0x7c00989188053 0x2c4c61a4013931a 0x9dc6f3803e803f 0x263417e80110b3a) (w 0xdec3f440338026 0x264c0148377006b 0xf600780051322 0xd600280350051))) (q (q (w 0xf601f80c10079 0xa601483770069 0x4e009803d0065 0x1f3c05482570281) (w 0xce00789891332 0x3c4ee8c0d1345 0xe7c00f9014806b 0x146248e610a9e)) (q (w 0x415c4ce812f0a3a 0x26a406082c304f6 0x4c01a872f0d82 0x7e11a80050022) (w 0xce00880130065 0x24cc285838f004d 0x98412b817b1316 0xcc009801100e2))))) (q (q (q (q (w 0xcc00f8737000a 0x4e4c68011025a 0x12ac249401f983e 0x264401087dd1296) (w 0x7c3ba8013000a 0x3c83a8011025a 0x10c39280548067 0x109c3a8838f1266)) (q (w 0x4c39f80110a06 0x1c430f801f0e52 0x7e0198261000a 0x4400f85db132d) (w 0x9dc01480708067 0x7c008859d0066 0x228c24989568053 0x30449287dd0042))) (q (q (w 0x167413b8013000a 0x265a01ac01f0022 0xa401a403d803e 0xfc0198071007a) (w 0x17646088d148053 0xec0f58609062a 0x1c940ee839f0eb2 0x12c02a84d90e2e)) (q (w 0xd600880050a7e 0x1fa45638b3d0acd 0xd4255899310c6 0xcc13b80290182) (w 0x4c00280110b3a 0x440968071003e 0x7c1df80108053 0x69c1d3898a803f)))) (q (q (q (w 0x14008898904c2 0xf4014801f0026 0x24b2002c011025a 0x642008c91f000e) (w 0x9b40ba4013800a 0x1d2c3b4867f0e4e 0x27cc49484c30002 0x172c1ba8013131a)) (q (w 0x53400780050bda 0x14008401f9332 0x63c11580be8023 0x5340644029801e) (w 0x161c0bc401f803e 0x39c662914b0846 0x7a019cbdf0f66 0x4fc4bc401f807e))) (q (q (w 0x271c494807b015e 0xa2c2a640358026 0xf6000809b0286 0x1dd42f6859d006a) (w 0x271c49489f3003e 0x41fa01ac0050026 0x3b6407184230b72 0x1d2c05780010286)) (q (w 0x74004828b0af2 0x271c01a81950206 0xdd400989f31252 0x601f80050bda) (w 0x422004c01b1869 0x101c20c816b07aa 0x22842118495004a 0x12c6e0831100f6)))))) (q (q (q (q (q (w 0x388447d401b843a 0x6c0e9899516e2 0x23ea00ec00f0622 0x26540a4803905ba) (w 0x96002894b1336 0x3846c5903104d5 0x94244866504d2 0x3134244810e804b)) (q (w 0x1472981ab08de 0x744c58671004a 0x288c57e8891117a 0x231446788cd1426) (w 0x263c4fe8751118e 0x7c39785c70fba 0x18342f68fd509b6 0x7683a800100e2))) (q (q (w 0x34ac049810f1315 0x284c5118afd1296 0x23144ca855b0aae 0x2b440b98dcb118e) (w 0x6dc294875101b6 0x1834057872f09f6 0x16e40564025800a 0x1a3c3d787ab0e2e)) (q (w 0xaac0d986d106aa 0x15f441d88b911f6 0x4ec21185cf03be 0x1ec07c899516e2) (w 0x3c101899b005a 0x355c588402d800a 0x19c4087844b0ad6 0x173c0408a1d15fa)))) (q (q (q (w 0xa4c46388c51426 0x252c016898b09fe 0x944c782030042 0x7449984ab01c6) (w 0xdd483a899b015e 0x3f5400f87750b8e 0x4038860d0bda 0x64cb803f000a)) (q (w 0x56a00ec0051335 0x224118863d12f6 0x12429d8073098e 0x252c22a88fa803f) (w 0x74c4ca8ca9131e 0x32c400f823d0382 0x2bc03d813b001a 0x252a00fc00f1232))) (q (q (w 0xa1c4ca855b0126 0x32c427d852902e6 0x4ec0cc8991001a 0x2bc03d8137020a) (w 0x3dec79c4021801e 0x263c07c82030846 0x7c49984ab0042 0x264c48c846300f6)) (q (w 0x26640038ff90002 0x7e00e8013001a 0x2bc024806f0bf9 0x1d40244021801e) (w 0xb7470b88fb132a 0x34658855b0356 0xa4c467889109fe 0x23ea012c00f1322))))) (q (q (q (q (w 0x9144ca809d054a 0x22f4012894b0042 0xa4c3ee88cd131e 0x264c48c898b1266) (w 0x1c7fc80011322 0x74009800d1332 0x1bc2010c00f003e 0x198c22986a5059a)) (q (w 0x129447d899508e6 0x6dc4c2839915a2 0x3c4c883250a52 0x2bd40bf8826804b) (w 0x173c4ca87bf08a6 0x944c782030052 0x13fc46380e31446 0x32b44c58293015e))) (q (q (w 0xc944c889931232 0x266400f802102ae 0xdd4009800d1962 0x740038ff90002) (w 0x64cb803f001e 0x263200fc0af026d 0x100c6f580c1007a 0x1aea010cf5b0e86)) (q (w 0x230c10387af14be 0x1d140a3402581c6 0x1846e7887310ee 0x262c27c82b71d0e) (w 0x64c25e81dd03d6 0x136c057810518de 0x142e380c121e2 0x61c012402d801e)))) (q (q (q (w 0x2bc0e08a47030a 0x18240168070804b 0x263c0cc83150eb2 0x1d0c6f58f5b004a) (w 0x844c983750182 0xa47ad813b1332 0x1d0c06080af0806 0x7c000801d0a72)) (q (w 0x7c0488758803f 0x7e000801d0e86 0x35e46b080fb1621 0x25ea010c165120a) (w 0x93c26b8025a1a2 0xec0fa87250142 0xb63a18219008a 0x960ec802504b9))) (q (q (w 0x2f200fc01f1231 0xd6000801d0e86 0x319c26187430041 0x8600780c10516) (w 0xe6000838b0039 0x135c3a284bd2159 0x3f44012851d03d6 0x39cc01683150166)) (q (w 0x106c4a5839f0746 0xffc03b855b07ca 0x844c680030782 0x182c49980610096) (w 0x2dc439783990b8e 0x141c4c88993132a 0x49c060859d037a 0x7429c8743003e))))))) (q (q (q (q (q (q (w 0xfbc01c87750002 0x263a001c00f006a 0x400e80031bd6 0x9a44228e848003) (w 0x3ba001c665186a 0x3fb416684ad011e 0x156c29481e90d1a 0x25449a813b191a)) (q (w 0x2bc00d8253129a 0x1c2ce807b0126 0x267410e84fb001a 0xbc34b800f0002) (w 0xd9200dc01d0002 0x4c41ca806904a6 0xb2c3e0821d04a2 0x6c010c98b003f))) (q (q (w 0x265400e8007131a 0x26a400f89b88037 0x7400089950036 0xc54392818e8037) (w 0x2bc0b985cf0346 0xc0446386c1010e 0x27ec34b800f1346 0x1674000899f005e)) (q (w 0x740038ff90036 0x960008260803f 0x7ac0b981ef0bb1 0x10c046804b0e4a) (w 0x5404c402d8c3e 0x2e444c18ccb1016 0x24cc0d8852900ae 0x284c5118891005a)))) (q (q (q (w 0xc0433288c7119e 0x272401280710c3e 0x7c009800d09f6 0x6c00e80071ff2) (w 0x44c44015932e 0x23cc0e6802a8037 0x3f42948985150e 0x2634282892700b2)) (q (w 0x22440208017000e 0x1c43128027119e 0x3400d89c900be 0x1c2828ff9131a) (w 0x265c1f7801d0002 0x14a40798096803f 0x1cac0d88ad10a3a 0x1c0f6801103e2))) (q (q (w 0x460078005002e 0x3401280411391 0x3fe400d805f0022 0x7400385050c56) (w 0x5400f848907de 0x139420f81768023 0x14742fd80eb0772 0x7ec0d28fdf06ca)) (q (w 0x20c05081eb03ea 0x23402589f112b6 0x39a412080430412 0xdc4ee83ef003a) (w 0x9e00780011352 0x27c40548c451a01 0x1426189a9150a 0x22f43c880c48057))))) (q (q (q (q (w 0x2e5c445888f0efe 0xb63328d6f0a52 0x9c4a181b10056 0x44544ee8489003a) (w 0x401b85070d82 0x11dc0264027801e 0x96c09081e70cb6 0xaf40fa836b019a)) (q (w 0x11c47dd8c230496 0x834680813101be 0x2a144f880a90ed2 0x3b44d4805f003a) (w 0x3c0008037024e 0x250c0d8802d000a 0x4454283802700be 0x444ee80371352))) (q (q (w 0xfbc00f86c10912 0x3c000859d002a 0x6740398c8c8023 0x15f42b985b10846) (w 0x1efc137821d0a62 0x8400089a1133a 0x26340068011132a 0x264a00ac01d000e)) (q (w 0x1d44130807100a2 0x3fe44c783532282 0x1c4c684ff07de 0x1400e90550002) (w 0x6c4e48995001e 0x26340068cb1002a 0x3c008801d000e 0x260c062400d932e)))) (q (q (q (w 0x7ac02240159446 0x284c2e78e85062a 0x57c2e7401f8cca 0x263a010c0d502e6) (w 0x263a013c01d03ae 0x359c023402b8022 0x674005807307b6 0x139a005c463040e)) (q (w 0x3f1425e856b206e 0xe7c28e852b09a2 0x5469886d6805b 0x30d4001802d090e) (w 0xe50980810cca 0x14742db90bf1721 0xc4c984630016 0x22f4094804f00a6))) (q (q (w 0x1ff40108a1d15fa 0x234446388c5119a 0x6b43a8911d156e 0x24cc47d850306ce) (w 0x1c430f82611316 0x27c05587290026 0x400d80270056 0x1c7fc800d0022)) (q (w 0xaa40144003803a 0xa4c4638697015e 0x44cf89a3005e 0x18ac1f7801d000e) (w 0x6007800d0006 0x1a8a005c31b205d 0x351c14f83c1077a 0x123465f8bff0d9e)))))) (q (q (q (q (q (w 0x263c005809f11f6 0x1c433280251266 0x284c5118857117a 0x363446388cf119a) (w 0x8c394801309fe 0xc3158001004e 0x4400e80071ff2 0x64cb8005001a)) (q (w 0x6c0008e030039 0x5c0188c508003 0x1449689bd13de 0x99400040038002) (w 0x2e34089b6800f 0x1c0058ec71329 0xbec00040038006 0x3617f80008017))) (q (q (w 0x4600082ff0005 0x26344cb8e631311 0x265a009c00105f2 0x444ca801d1d8e) (w 0xc17c8a1e802b 0x400a80111372 0xdd43408c508007 0x984008c01d0002)) (q (w 0x21dc24580a2802b 0xf0407e8a1719ca 0x39444c4894b0c12 0x428381571b7a) (w 0x2040a34017800a 0x288443988770742 0xf042ad82d1142e 0x26444a589330c12)))) (q (q (q (w 0x136c0e88dbd1ca2 0x1742838997002e 0x160078001000a 0x144cc80f702c5) (w 0x362002c9970e86 0x23ec1e081bb0916 0x624126820f1326 0xe5405b86ad1f2a)) (q (w 0x70c0e686090dbe 0x262407e8a4506d6 0x3043a187b921e2 0x4c0028033132e) (w 0x263c000800d0a0e 0x4400e8003002a 0x1606082248007 0x409680031329))) (q (q (w 0x26e400287588007 0x26e43a18001001e 0xe7c2558008800b 0x20c47d80b90032) (w 0x22e40ea882b0e4a 0x1994053801f0a3a 0x264c30480af0e5e 0x30c4c889191332)) (q (w 0x146288f5b0182 0xc360800b131e 0x3c000801d06ea 0x417c8001025a) (w 0x266368000800b 0x3041128f2b0039 0x141f786c10012 0xe00780010006))))) (w 0x265c00082ff000d 0x380c00189888003 0x1d0002 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h64 h91 h106 h108 h122
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u81 := (R (R Z3986 u27 27) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have good : Claims4 f s2743052 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3451,(R u1 Z3 1),(R u1 Z3 1)⟩,Z926,Z1843,Z2643⟩,⟨⟨Z190,Z3742,Z190,Z190⟩,(R u21 Z1144 21),Z2024,Z2794⟩,⟨⟨(R u106 Z505 106),Z3908,(R u106 Z505 106),(R u106 Z505 106)⟩,(R u28 (R Z1415 u27 27) 28),Z2232,(R u57 Z2920 57)⟩,⟨⟨Z748,Z4046,Z748,Z748⟩,Z1634,Z2418,(R Z3184 u64 64)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3545,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z984 u81 81) u91 91),(R u101 Z1895 101),Z2659⟩,⟨⟨Z336,Z3783,Z336,Z336⟩,Z1196,Z2049,(R Z2830 u53 53)⟩,⟨⟨(R Z561 u91 91),Z3931,(R Z561 u91 91),(R Z561 u91 91)⟩,Z1514,Z2333,(R u121 Z2942 121)⟩,⟨⟨Z781,Z4070,Z781,Z781⟩,Z1724,Z2439,Z3245⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3619,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1039 u92 92),(R u101 Z1937 101),Z2681⟩,⟨⟨(R u1 Z408 1),Z3835,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1221,(R u57 Z2080 57),Z2859⟩,⟨⟨(R Z643 u5 5),Z3957,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1540,Z2369,(R u57 Z3013 57)⟩,⟨⟨Z804,Z4125,Z804,Z804⟩,Z1773,Z2485,Z3299⟩⟩,⟨⟨⟨Z173,Z3668,Z173,Z173⟩,(R u85 Z1104 85),(R u101 Z1987 101),Z2698⟩,⟨⟨(R Z481 u42 42),Z3878,(R Z481 u42 42),(R Z481 u42 42)⟩,Z1313,Z2193,Z2898⟩,⟨⟨Z694,(R (R Z4018 u27 27) u91 91),Z694,Z694⟩,(R Z1574 u27 27),Z2392,(R u57 Z3111 57)⟩,⟨⟨Z822,Z4147,Z822,Z822⟩,Z1810,Z2586,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3491,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z930 u81 81),Z1854,Z2647⟩,⟨⟨Z285,Z3758,Z285,Z285⟩,(R u85 Z1158 85),Z2028,(R Z2802 u117 117)⟩,⟨⟨Z519,Z3914,Z519,Z519⟩,(R u85 Z1475 85),Z2242,(R u57 Z2924 57)⟩,⟨⟨Z759,(R (R Z4050 u27 27) u91 91),Z759,Z759⟩,Z1642,Z2425,(R Z3205 u122 122)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3568,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u28 Z991 28),(R u37 Z1907 37),Z2663⟩,⟨⟨(R Z348 u69 69),Z3789,(R Z348 u69 69),(R Z348 u69 69)⟩,Z1201,Z2054,Z2839⟩,⟨⟨Z587,Z3937,Z587,Z587⟩,Z1519,Z2345,(R u57 Z2947 57)⟩,⟨⟨Z786,Z4076,Z786,Z786⟩,(R u106 Z1749 106),(R Z2459 u64 64),Z3260⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3644,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1060 85),(R u101 Z1941 101),Z2685⟩,⟨⟨(R u65 Z440 65),Z3860,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1225,(R u121 Z2102 121),Z2869⟩,⟨⟨Z651,Z3964,Z651,Z651⟩,Z1544,(R u106 Z2373 106),(R u121 Z3036 121)⟩,⟨⟨Z809,Z4131,Z809,Z809⟩,Z1785,(R u121 Z2516 121),Z3303⟩⟩,⟨⟨⟨Z177,Z3680,Z177,Z177⟩,(R u85 Z1108 85),(R u101 Z1997 101),Z2766⟩,⟨⟨Z491,Z3882,Z491,Z491⟩,(R Z1339 u122 122),Z2214,Z2903⟩,⟨⟨Z709,Z4025,Z709,Z709⟩,Z1588,Z2399,(R u121 Z3132 121)⟩,⟨⟨Z827,Z4153,Z827,Z827⟩,(R Z1814 u97 97),(R Z2592 u122 122),Z3327⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3505,(R u1 Z40 1),(R u1 Z40 1)⟩,Z943,(R Z1866 u108 108),Z2651⟩,⟨⟨(R Z296 u69 69),Z3762,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1168 85),Z2034,Z2811⟩,⟨⟨Z539,Z3918,Z539,Z539⟩,(R u85 Z1488 85),(R u101 Z2310 101),(R u57 Z2929 57)⟩,⟨⟨Z771,(R (R Z4057 u27 27) u91 91),Z771,Z771⟩,Z1652,Z2429,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3598,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1018,(R u37 Z1913 37),Z2667⟩,⟨⟨Z365,Z3820,Z365,Z365⟩,Z1213,Z2058,Z2849⟩,⟨⟨(R Z612 u92 92),Z3944,(R Z612 u92 92),(R Z612 u92 92)⟩,Z1529,(R u106 Z2356 106),(R u57 Z2953 57)⟩,⟨⟨Z790,Z4105,Z790,Z790⟩,Z1754,Z2465,Z3291⟩⟩,⟨⟨⟨Z150,Z3653,Z150,Z150⟩,Z1076,(R u37 Z1961 37),Z2689⟩,⟨⟨(R u65 Z447 65),Z3864,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1231,(R (R (R u106 Z2164 106) u108 108) u122 122),(R Z2881 u64 64)⟩,⟨⟨(R Z668 u69 69),Z3971,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1550,Z2383,(R Z3073 u64 64)⟩,⟨⟨Z813,Z4137,Z813,Z813⟩,Z1796,Z2562,Z3307⟩⟩,⟨⟨⟨Z182,Z3716,Z182,Z182⟩,(R u85 Z1112 85),Z2009,Z2770⟩,⟨⟨Z497,Z3886,Z497,Z497⟩,(R u28 Z1407 28),(R Z2219 u108 108),Z2908⟩,⟨⟨Z718,Z4031,Z718,Z718⟩,(R Z1600 u91 91),Z2409,(R u121 Z3144 121)⟩,⟨⟨Z901,Z4165,Z901,Z901⟩,Z1819,Z2615,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3521,(R u65 Z63 65),(R u65 Z63 65)⟩,Z969,(R Z1870 u108 108),Z2655⟩,⟨⟨Z331,Z3776,Z331,Z331⟩,Z1180,Z2045,Z2815⟩,⟨⟨Z547,(R (R Z3924 u27 27) u91 91),Z547,Z547⟩,Z1507,(R u101 Z2317 101),(R u121 Z2938 121)⟩,⟨⟨Z777,(R (R Z4063 u27 27) u91 91),Z777,Z777⟩,Z1656,Z2433,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3614,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1031,(R u101 Z1933 101),Z2677⟩,⟨⟨Z402,Z3827,Z402,Z402⟩,Z1217,Z2062,(R Z2854 u117 117)⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z3951,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,Z1536,(R u106 Z2362 106),(R u57 Z3001 57)⟩,⟨⟨Z794,Z4111,Z794,Z794⟩,(R Z1761 u97 97),Z2477,Z3295⟩⟩,⟨⟨⟨Z159,Z3661,Z159,Z159⟩,(R u21 Z1081 21),(R u37 Z1974 37),Z2693⟩,⟨⟨Z462,Z3874,Z462,Z462⟩,(R u121 Z1268 121),(R (R (R u106 Z2169 106) u108 108) u122 122),Z2886⟩,⟨⟨Z674,Z3977,Z674,Z674⟩,Z1562,Z2388,(R (R (R Z3102 u92 92) u108 108) u122 122)⟩,⟨⟨Z817,Z4141,Z817,Z817⟩,Z1800,Z2567,Z3311⟩⟩,⟨⟨⟨Z186,Z3722,Z186,Z186⟩,(R u21 Z1131 21),Z2019,Z2790⟩,⟨⟨(R u106 Z501 106),Z3901,(R u106 Z501 106),(R u106 Z501 106)⟩,(R u28 Z1411 28),Z2228,(R u57 Z2915 57)⟩,⟨⟨Z723,Z4038,Z723,Z723⟩,Z1608,Z2414,(R Z3180 u64 64)⟩,⟨Z922,Z1839,Z2626,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3458,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z927,Z1844,Z2644⟩,⟨⟨Z261,Z3746,Z261,Z261⟩,(R u21 Z1145 21),Z2025,Z2796⟩,⟨⟨Z506,Z3909,Z506,Z506⟩,Z1447,Z2233,(R u57 Z2921 57)⟩,⟨⟨Z749,Z4047,Z749,Z749⟩,Z1635,Z2420,Z3193⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3546,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z988 u81 81) u91 91),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2660⟩,⟨⟨Z343,Z3784,Z343,Z343⟩,Z1197,Z2051,(R Z2832 u53 53)⟩,⟨⟨(R Z563 u91 91),Z3932,(R Z563 u91 91),(R Z563 u91 91)⟩,Z1515,Z2339,(R u121 Z2943 121)⟩,⟨⟨Z783,Z4071,Z783,Z783⟩,Z1728,(R Z2456 u64 64),Z3247⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3620,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1040 u92 92),(R u101 Z1938 101),Z2682⟩,⟨⟨(R u1 Z411 1),Z3854,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1222,(R u121 (R u106 Z2093 106) 121),Z2862⟩,⟨⟨Z645,Z3958,Z645,Z645⟩,Z1541,Z2370,(R u121 Z3026 121)⟩,⟨⟨Z805,Z4126,Z805,Z805⟩,Z1774,(R Z2486 u108 108),Z3300⟩⟩,⟨⟨⟨Z174,Z3670,Z174,Z174⟩,(R u85 Z1105 85),(R u101 Z1988 101),Z2753⟩,⟨⟨Z486,Z3879,Z486,Z486⟩,(R (R Z1336 u92 92) u122 122),Z2194,Z2899⟩,⟨⟨Z697,Z4019,Z697,Z697⟩,Z1582,Z2394,(R u57 Z3112 57)⟩,⟨⟨Z823,Z4150,Z823,Z823⟩,Z1811,(R Z2588 u122 122),Z3321⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3496,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R Z932 u81 81),Z1856,Z2648⟩,⟨⟨Z287,Z3759,Z287,Z287⟩,(R u85 Z1159 85),Z2029,(R Z2803 u117 117)⟩,⟨⟨Z521,Z3915,Z521,Z521⟩,(R u85 Z1481 85),Z2243,(R u57 Z2925 57)⟩,⟨⟨Z761,(R (R Z4053 u27 27) u91 91),Z761,Z761⟩,Z1646,Z2426,(R Z3206 u122 122)⟩⟩,⟨⟨⟨Z87,Z3569,Z87,Z87⟩,(R u28 Z994 28),(R u37 Z1908 37),Z2664⟩,⟨⟨(R Z350 u69 69),Z3791,(R Z350 u69 69),(R Z350 u69 69)⟩,Z1202,Z2055,Z2840⟩,⟨⟨Z592,Z3938,Z592,Z592⟩,Z1520,Z2349,(R u57 Z2948 57)⟩,⟨⟨Z787,Z4077,Z787,Z787⟩,Z1750,(R Z2460 u64 64),Z3261⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3645,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1062 85),Z1958,Z2686⟩,⟨⟨(R u65 Z441 65),Z3861,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1226,(R u121 Z2106 121),Z2872⟩,⟨⟨Z657,(R (R Z3965 u27 27) u91 91),Z657,Z657⟩,Z1545,(R u106 Z2374 106),(R u121 Z3037 121)⟩,⟨⟨Z810,Z4132,Z810,Z810⟩,(R Z1787 u33 33),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3304⟩⟩,⟨⟨⟨Z178,Z3686,Z178,Z178⟩,(R u85 Z1109 85),(R u101 Z1998 101),Z2767⟩,⟨⟨(R u106 Z492 106),Z3883,(R u106 Z492 106),(R u106 Z492 106)⟩,(R (R Z1340 u92 92) u122 122),Z2215,Z2905⟩,⟨⟨Z713,Z4026,Z713,Z713⟩,Z1589,Z2400,(R u121 Z3137 121)⟩,⟨⟨Z883,Z4162,Z883,Z883⟩,(R Z1815 u97 97),(R Z2593 u122 122),Z3328⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3506,(R u1 Z44 1),(R u1 Z44 1)⟩,Z946,Z1867,Z2652⟩,⟨⟨(R Z297 u69 69),Z3763,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1169 85),Z2042,Z2812⟩,⟨⟨Z542,Z3919,Z542,Z542⟩,Z1496,(R u101 Z2311 101),(R u121 Z2935 121)⟩,⟨⟨Z772,(R (R Z4058 u27 27) u91 91),Z772,Z772⟩,(R Z1653 u92 92),Z2430,Z3211⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3611,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1019,(R u37 Z1915 37),Z2674⟩,⟨⟨Z399,Z3823,Z399,Z399⟩,Z1214,Z2059,Z2850⟩,⟨⟨(R Z613 u108 108),(R (R Z3945 u27 27) u91 91),(R Z613 u108 108),(R Z613 u108 108)⟩,Z1530,Z2358,(R u57 Z2955 57)⟩,⟨⟨Z791,Z4106,Z791,Z791⟩,(R u106 Z1755 106),Z2471,Z3292⟩⟩,⟨⟨⟨Z152,Z3654,Z152,Z152⟩,(R u21 Z1077 21),(R u37 Z1969 37),Z2690⟩,⟨⟨Z455,Z3866,Z455,Z455⟩,Z1232,(R (R (R u106 Z2166 106) u108 108) u122 122),Z2882⟩,⟨⟨(R Z669 u69 69),Z3972,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1551,Z2385,(R (R Z3099 u108 108) u122 122)⟩,⟨⟨Z814,Z4138,Z814,Z814⟩,Z1797,Z2563,Z3308⟩⟩,⟨⟨⟨Z183,Z3718,Z183,Z183⟩,Z1128,Z2011,Z2771⟩,⟨⟨(R u106 Z498 106),Z3895,(R u106 Z498 106),(R u106 Z498 106)⟩,(R u28 Z1408 28),(R Z2220 u108 108),Z2909⟩,⟨⟨Z719,Z4033,Z719,Z719⟩,(R Z1605 u91 91),Z2411,(R u121 Z3150 121)⟩,⟨⟨(R Z904 u17 17),Z4166,(R Z904 u17 17),(R Z904 u17 17)⟩,Z1820,Z2616,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3524,(R u65 Z64 65),(R u65 Z64 65)⟩,Z972,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2656⟩,⟨⟨Z333,Z3778,Z333,Z333⟩,Z1182,Z2046,Z2823⟩,⟨⟨Z551,Z3925,Z551,Z551⟩,Z1510,Z2325,(R u121 Z2939 121)⟩,⟨⟨Z778,(R (R Z4064 u27 27) u91 91),Z778,Z778⟩,(R Z1657 u92 92),Z2434,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3615,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1036 u92 92),(R u101 Z1934 101),Z2678⟩,⟨⟨Z403,Z3828,Z403,Z403⟩,Z1218,Z2063,(R Z2855 u117 117)⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z3952,(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,Z1537,(R u106 Z2366 106),(R u57 Z3002 57)⟩,⟨⟨Z795,Z4112,Z795,Z795⟩,Z1765,(R Z2482 u108 108),Z3296⟩⟩,⟨⟨⟨Z160,Z3663,Z160,Z160⟩,(R u21 Z1085 21),Z1983,Z2694⟩,⟨⟨Z465,Z3875,Z465,Z465⟩,(R u121 Z1271 121),Z2170,Z2888⟩,⟨⟨Z676,Z3978,Z676,Z676⟩,Z1563,Z2389,(R (R (R Z3104 u92 92) u108 108) u122 122)⟩,⟨⟨Z819,Z4144,Z819,Z819⟩,Z1801,Z2579,Z3314⟩⟩,⟨⟨⟨Z187,Z3733,Z187,Z187⟩,(R u21 Z1133 21),Z2020,Z2791⟩,⟨⟨Z502,(R (R Z3902 u27 27) u91 91),Z502,Z502⟩,(R u28 Z1412 28),Z2229,(R u57 Z2916 57)⟩,⟨⟨Z724,Z4041,Z724,Z724⟩,(R u28 Z1611 28),Z2415,(R Z3181 u64 64)⟩,⟨Z923,Z1840,Z2630,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3460,(R u65 Z19 65),(R u65 Z19 65)⟩,Z928,Z1850,Z2645⟩,⟨⟨Z262,Z3749,Z262,Z262⟩,(R u85 Z1156 85),Z2026,Z2797⟩,⟨⟨Z512,Z3910,Z512,Z512⟩,(R u21 Z1449 21),Z2240,(R u57 Z2922 57)⟩,⟨⟨Z756,Z4048,Z756,Z756⟩,Z1636,Z2421,Z3200⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3563,(R u65 Z69 65),(R u65 Z69 65)⟩,Z989,Z1905,Z2661⟩,⟨⟨Z344,Z3786,Z344,Z344⟩,Z1199,Z2052,Z2837⟩,⟨⟨(R Z564 u91 91),Z3933,(R Z564 u91 91),(R Z564 u91 91)⟩,Z1516,Z2343,(R u121 Z2944 121)⟩,⟨⟨Z784,Z4072,Z784,Z784⟩,(R (R Z1734 u33 33) u42 42),Z2457,Z3258⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3632,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1041 u92 92),(R u101 Z1939 101),Z2683⟩,⟨⟨(R u65 Z434 65),Z3858,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1223,(R u121 (R u106 Z2096 106) 121),Z2863⟩,⟨⟨Z647,Z3959,Z647,Z647⟩,Z1542,Z2371,(R u121 Z3027 121)⟩,⟨⟨Z806,Z4129,Z806,Z806⟩,Z1775,(R Z2487 u108 108),Z3301⟩⟩,⟨⟨⟨Z175,Z3672,Z175,Z175⟩,(R u85 Z1106 85),(R u101 Z1995 101),Z2764⟩,⟨⟨Z488,Z3880,Z488,Z488⟩,(R (R Z1337 u92 92) u122 122),Z2195,Z2900⟩,⟨⟨Z698,Z4022,Z698,Z698⟩,Z1583,Z2395,(R u57 Z3117 57)⟩,⟨⟨Z824,Z4151,Z824,Z824⟩,(R Z1812 u97 97),(R Z2589 u122 122),Z3322⟩⟩⟩,⟨⟨⟨⟨Z35,Z3500,Z35,Z35⟩,(R Z934 u81 81),Z1860,Z2649⟩,⟨⟨Z288,Z3760,Z288,Z288⟩,(R u85 Z1166 85),Z2030,(R Z2804 u117 117)⟩,⟨⟨Z525,Z3916,Z525,Z525⟩,(R u85 Z1482 85),Z2299,(R u57 Z2926 57)⟩,⟨⟨Z763,(R (R Z4055 u27 27) u91 91),Z763,Z763⟩,Z1647,Z2427,(R Z3207 u122 122)⟩⟩,⟨⟨⟨Z88,Z3570,Z88,Z88⟩,(R u28 Z1007 28),(R u37 Z1910 37),Z2665⟩,⟨⟨(R Z352 u69 69),Z3810,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1203,Z2056,Z2841⟩,⟨⟨Z593,Z3939,Z593,Z593⟩,Z1521,(R Z2351 u42 42),(R u57 Z2950 57)⟩,⟨⟨Z788,Z4078,Z788,Z788⟩,(R u106 Z1752 106),(R Z2461 u64 64),Z3262⟩⟩,⟨⟨⟨Z139,Z3649,Z139,Z139⟩,(R u85 Z1066 85),(R u37 Z1959 37),Z2687⟩,⟨⟨(R u65 Z443 65),Z3862,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1227,(R u121 Z2109 121),Z2875⟩,⟨⟨(R Z665 u69 69),Z3966,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1546,Z2379,(R u121 Z3039 121)⟩,⟨⟨Z811,Z4133,Z811,Z811⟩,(R Z1788 u33 33),Z2541,Z3305⟩⟩,⟨⟨⟨Z179,Z3690,Z179,Z179⟩,(R u85 Z1110 85),(R u101 Z1999 101),Z2768⟩,⟨⟨(R u106 Z495 106),Z3884,(R u106 Z495 106),(R u106 Z495 106)⟩,(R u28 Z1405 28),(R Z2217 u108 108),Z2906⟩,⟨⟨Z715,Z4027,Z715,Z715⟩,Z1595,Z2401,(R u121 Z3138 121)⟩,⟨⟨Z896,Z4163,Z896,Z896⟩,(R Z1817 u97 97),Z2594,Z3331⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3517,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z957 u17 17) u27 27),(R Z1868 u108 108),Z2653⟩,⟨⟨(R Z298 u69 69),Z3764,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1170 85),Z2043,Z2813⟩,⟨⟨Z543,Z3922,Z543,Z543⟩,Z1500,(R u101 Z2313 101),(R u121 Z2936 121)⟩,⟨⟨Z773,(R (R Z4061 u27 27) u91 91),Z773,Z773⟩,(R Z1654 u92 92),Z2431,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3612,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1027,Z1931,Z2675⟩,⟨⟨Z400,Z3825,Z400,Z400⟩,Z1215,Z2060,Z2851⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z3946,(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,Z1532,Z2359,Z2999⟩,⟨⟨Z792,Z4107,Z792,Z792⟩,(R u106 Z1756 106),Z2475,Z3293⟩⟩,⟨⟨⟨Z154,Z3656,Z154,Z154⟩,(R u21 Z1078 21),(R u37 Z1970 37),Z2691⟩,⟨⟨Z459,Z3868,Z459,Z459⟩,(R u57 Z1242 57),(R (R (R u106 Z2167 106) u108 108) u122 122),(R Z2884 u64 64)⟩,⟨⟨(R Z670 u69 69),Z3973,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1553,Z2386,(R (R Z3100 u92 92) u122 122)⟩,⟨⟨Z815,Z4139,Z815,Z815⟩,Z1798,Z2565,Z3309⟩⟩,⟨⟨⟨Z184,Z3719,Z184,Z184⟩,Z1129,Z2016,(R Z2776 u53 53)⟩,⟨⟨Z499,Z3896,Z499,Z499⟩,(R u28 Z1409 28),(R Z2221 u108 108),Z2910⟩,⟨⟨Z720,(R (R Z4034 u27 27) u91 91),Z720,Z720⟩,Z1606,Z2412,Z3158⟩,⟨⟨Z920,Z4167,Z920,Z920⟩,Z1824,Z2618,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3525,(R u65 Z65 65),(R u65 Z65 65)⟩,Z981,(R u101 Z1889 101),Z2657⟩,⟨⟨Z334,Z3780,Z334,Z334⟩,Z1191,Z2047,Z2824⟩,⟨⟨Z556,Z3928,Z556,Z556⟩,Z1512,Z2329,(R u121 Z2940 121)⟩,⟨⟨Z779,Z4067,Z779,Z779⟩,(R Z1658 u92 92),Z2435,(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3617,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1037 u92 92),(R u101 Z1935 101),Z2679⟩,⟨⟨Z404,Z3829,Z404,Z404⟩,Z1219,Z2064,(R Z2856 u117 117)⟩,⟨⟨Z621,Z3953,Z621,Z621⟩,Z1538,(R u106 Z2367 106),(R u57 Z3010 57)⟩,⟨⟨Z796,Z4113,Z796,Z796⟩,Z1770,(R Z2483 u108 108),Z3297⟩⟩,⟨⟨⟨Z161,Z3665,Z161,Z161⟩,Z1102,(R u101 Z1985 101),Z2696⟩,⟨⟨Z473,Z3876,Z473,Z473⟩,Z1288,Z2191,Z2889⟩,⟨⟨Z678,Z3979,Z678,Z678⟩,Z1569,Z2390,Z3105⟩,⟨⟨Z820,Z4145,Z820,Z820⟩,Z1808,Z2580,Z3315⟩⟩,⟨⟨⟨Z188,Z3735,Z188,Z188⟩,(R u21 Z1140 21),Z2022,Z2792⟩,⟨⟨(R u106 Z503 106),Z3903,(R u106 Z503 106),(R u106 Z503 106)⟩,(R u28 Z1413 28),Z2230,(R u57 Z2917 57)⟩,⟨⟨Z730,Z4042,Z730,Z730⟩,(R u28 Z1617 28),Z2416,(R Z3182 u64 64)⟩,⟨Z924,Z1841,Z2641,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3467,(R u65 Z21 65),(R u65 Z21 65)⟩,Z929,Z1851,Z2646⟩,⟨⟨Z284,Z3756,Z284,Z284⟩,(R u85 Z1157 85),Z2027,Z2799⟩,⟨⟨Z516,Z3911,Z516,Z516⟩,(R u21 Z1462 21),Z2241,(R u57 Z2923 57)⟩,⟨⟨Z757,Z4049,Z757,Z757⟩,Z1640,Z2424,Z3204⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3564,(R u65 Z70 65),(R u65 Z70 65)⟩,Z990,(R u37 Z1906 37),Z2662⟩,⟨⟨Z346,Z3787,Z346,Z346⟩,Z1200,Z2053,Z2838⟩,⟨⟨Z565,Z3936,Z565,Z565⟩,Z1518,Z2344,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z785,Z4075,Z785,Z785⟩,(R (R Z1737 u33 33) u42 42),(R Z2458 u64 64),Z3259⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3635,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1940 101),Z2684⟩,⟨⟨(R u65 Z437 65),Z3859,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1224,(R u121 (R u106 Z2100 106) 121),Z2866⟩,⟨⟨Z648,Z3960,Z648,Z648⟩,Z1543,(R u106 Z2372 106),(R u121 Z3028 121)⟩,⟨⟨Z808,Z4130,Z808,Z808⟩,Z1782,(R u57 Z2490 57),Z3302⟩⟩,⟨⟨⟨Z176,Z3677,Z176,Z176⟩,(R u85 Z1107 85),(R u101 Z1996 101),Z2765⟩,⟨⟨(R u106 Z489 106),Z3881,(R u106 Z489 106),(R u106 Z489 106)⟩,(R (R Z1338 u92 92) u122 122),Z2196,Z2901⟩,⟨⟨Z703,Z4024,Z703,Z703⟩,Z1587,Z2398,(R u57 Z3118 57)⟩,⟨⟨Z825,Z4152,Z825,Z825⟩,(R Z1813 u97 97),(R Z2591 u122 122),Z3325⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3501,(R u1 Z39 1),(R u1 Z39 1)⟩,Z936,(R Z1865 u108 108),Z2650⟩,⟨⟨Z290,Z3761,Z290,Z290⟩,(R u85 Z1167 85),Z2031,Z2806⟩,⟨⟨Z530,Z3917,Z530,Z530⟩,(R u85 Z1487 85),(R u101 Z2304 101),(R u57 Z2928 57)⟩,⟨⟨Z768,(R (R Z4056 u27 27) u91 91),Z768,Z768⟩,Z1648,Z2428,(R Z3209 u122 122)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3587,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1016,(R u37 Z1911 37),Z2666⟩,⟨⟨Z359,Z3816,Z359,Z359⟩,Z1205,Z2057,Z2842⟩,⟨⟨Z602,Z3940,Z602,Z602⟩,Z1527,(R Z2354 u42 42),(R u57 Z2951 57)⟩,⟨⟨Z789,Z4104,Z789,Z789⟩,(R u106 Z1753 106),Z2464,Z3263⟩⟩,⟨⟨⟨Z141,Z3652,Z141,Z141⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1960 37),Z2688⟩,⟨⟨(R u65 Z446 65),Z3863,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1228,(R u106 Z2161 106),(R Z2880 u64 64)⟩,⟨⟨(R Z666 u69 69),Z3969,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1547,Z2382,Z3052⟩,⟨⟨Z812,Z4134,Z812,Z812⟩,(R Z1791 u33 33),Z2560,Z3306⟩⟩,⟨⟨⟨Z181,Z3694,Z181,Z181⟩,(R u85 Z1111 85),(R u101 Z2000 101),Z2769⟩,⟨⟨Z496,Z3885,Z496,Z496⟩,(R u28 Z1406 28),(R Z2218 u108 108),Z2907⟩,⟨⟨Z716,Z4030,Z716,Z716⟩,Z1599,Z2402,(R u121 Z3143 121)⟩,⟨⟨Z898,Z4164,Z898,Z898⟩,Z1818,Z2601,Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3519,(R u65 Z62 65),(R u65 Z62 65)⟩,Z968,(R Z1869 u108 108),Z2654⟩,⟨⟨(R Z323 u5 5),Z3775,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1171 85),Z2044,Z2814⟩,⟨⟨Z545,Z3923,Z545,Z545⟩,Z1504,(R u101 Z2316 101),(R u121 Z2937 121)⟩,⟨⟨Z775,(R (R Z4062 u27 27) u91 91),Z775,Z775⟩,(R Z1655 u92 92),Z2432,(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3613,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1028,(R u101 Z1932 101),Z2676⟩,⟨⟨Z401,Z3826,Z401,Z401⟩,Z1216,Z2061,Z2852⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z3949,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,Z1533,(R u106 Z2361 106),(R u57 Z3000 57)⟩,⟨⟨Z793,Z4110,Z793,Z793⟩,(R u106 Z1758 106),Z2476,Z3294⟩⟩,⟨⟨⟨Z156,Z3658,Z156,Z156⟩,(R u21 Z1080 21),(R u37 Z1971 37),Z2692⟩,⟨⟨Z460,Z3873,Z460,Z460⟩,(R u57 Z1245 57),(R (R u106 Z2168 106) u122 122),(R Z2885 u64 64)⟩,⟨⟨Z671,Z3974,Z671,Z671⟩,Z1557,Z2387,(R (R (R Z3101 u92 92) u108 108) u122 122)⟩,⟨⟨Z816,Z4140,Z816,Z816⟩,Z1799,Z2566,Z3310⟩⟩,⟨⟨⟨Z185,Z3721,Z185,Z185⟩,(R u21 Z1130 21),Z2017,(R Z2777 u53 53)⟩,⟨⟨(R u106 Z500 106),Z3897,(R u106 Z500 106),(R u106 Z500 106)⟩,(R u28 Z1410 28),Z2222,Z2911⟩,⟨⟨Z722,Z4035,Z722,Z722⟩,(R u28 Z1607 28),Z2413,(R Z3179 u64 64)⟩,⟨Z921,Z1829,Z2619,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3528,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R Z983 u81 81) u91 91),(R u101 Z1891 101),Z2658⟩,⟨⟨Z335,Z3782,Z335,Z335⟩,Z1192,Z2048,(R Z2829 u53 53)⟩,⟨⟨(R Z559 u91 91),Z3930,(R Z559 u91 91),(R Z559 u91 91)⟩,Z1513,Z2332,(R u121 Z2941 121)⟩,⟨⟨Z780,Z4069,Z780,Z780⟩,Z1712,Z2437,Z3237⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3618,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1038,(R u101 Z1936 101),Z2680⟩,⟨⟨Z405,Z3830,Z405,Z405⟩,Z1220,(R u57 Z2076 57),(R Z2858 u117 117)⟩,⟨⟨Z622,Z3954,Z622,Z622⟩,Z1539,(R u106 Z2368 106),(R u57 Z3011 57)⟩,⟨⟨Z797,Z4124,Z797,Z797⟩,Z1771,(R Z2484 u108 108),Z3298⟩⟩,⟨⟨⟨Z172,Z3666,Z172,Z172⟩,(R u85 Z1103 85),(R u101 Z1986 101),Z2697⟩,⟨⟨Z476,Z3877,Z476,Z476⟩,(R u28 Z1302 28),Z2192,Z2892⟩,⟨⟨Z690,Z3980,Z690,Z690⟩,Z1573,Z2391,(R u57 Z3106 57)⟩,⟨⟨Z821,Z4146,Z821,Z821⟩,Z1809,Z2583,Z3316⟩⟩,⟨⟨⟨Z189,Z3737,Z189,Z189⟩,(R u21 Z1142 21),Z2023,Z2793⟩,⟨⟨(R u106 Z504 106),Z3906,(R u106 Z504 106),(R u106 Z504 106)⟩,(R u28 Z1414 28),Z2231,(R u57 Z2919 57)⟩,⟨⟨Z747,Z4043,Z747,Z747⟩,(R Z1630 u64 64),Z2417,Z3183⟩,⟨Z925,Z1842,Z2642,Z3441⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
