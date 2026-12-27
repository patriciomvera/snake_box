import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s1881794 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 15101305037) (lf 1638472) (lf 141838207991812)) (node (lf 18144022470681) (lf 136905372803241) (lf 18144022470681) (lf 18144022470681)) (node (lf 16510279830) (lf 8255135803) (lf 16510279830) (lf 16510279830)) (node (lf 1695949) (lf 3457353) (lf 1695949) (lf 1695949))) (node (node (lf 40134926082057) (lf 122609976598687) (lf 125356405981236) (lf 40134926082057)) (node (lf 55528894275589) (lf 132507192107217) (lf 55528894275589) (lf 55528894275589)) (node (lf 68723570860085) (lf 991329) (lf 68723570860085) (lf 68723570860085)) (node (lf 16040845519) (lf 3457383) (lf 16040845519) (lf 16040845519))) (node (node (lf 30238247673875) (lf 15839568068) (lf 138552827412566) (lf 30238247673875)) (node (lf 7315267629) (lf 111830139851395718072385586) (lf 7315267629) (lf 7315267629)) (node (lf 12886466718) (lf 3547567) (lf 12886466718) (lf 12886466718)) (node (lf 14698602707) (lf 1179664) (lf 14698602707) (lf 14698602707))) (node (node (lf 84628054252200188107210772) (lf 66527500755017) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 3691405331) (lf 974903) (lf 3691405331) (lf 3691405331)) (node (lf 47834058006599) (lf 3244331) (lf 47834058006599) (lf 47834058006599)) (node (lf 1108003719927611542) (lf 105563585773596) (lf 1108003719927611542) (lf 1108003719927611542)))) (node (node (node (lf 4630683653) (lf 16980353229) (lf 1884262) (lf 4630683653)) (node (lf 53328528777241) (lf 139104396091621) (lf 53328528777241) (lf 53328528777241)) (node (lf 35737953558553) (lf 139105000063196) (lf 35737953558553) (lf 35737953558553)) (node (lf 7315497029) (lf 3359063) (lf 7315497029) (lf 7315497029))) (node (node (lf 9961593105863934074886) (lf 1013431976714698912) (lf 125356540198966) (lf 9961593105863934074886)) (node (lf 56628540137479) (lf 1085498367919390896) (lf 56628540137479) (lf 56628540137479)) (node (lf 68723570810909) (lf 794689) (lf 68723570810909) (lf 68723570810909)) (node (lf 123709085573321) (lf 3482023) (lf 123709085573321) (lf 123709085573321))) (node (node (lf 30238247673863) (lf 108203214755541699262988326) (lf 131956831289446) (lf 30238247673863)) (node (lf 7449485359) (lf 16779231442) (lf 7449485359) (lf 7449485359)) (node (lf 106115624304800) (lf 3408153) (lf 106115624304800) (lf 106115624304800)) (node (lf 120960373522580) (lf 92369177608216) (lf 120960373522580) (lf 120960373522580))) (node (node (lf 87971199107220) (lf 66527500738601) (lf 87971199107220) (lf 87971199107220)) (node (lf 93091568025198314593337364) (lf 16712130791) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 127008023060679) (lf 3391797) (lf 127008023060679) (lf 127008023060679)) (node (lf 53332287348761) (lf 131951865233436) (lf 53332287348761) (lf 53332287348761)))) (node (node (node (lf 4764917767) (lf 53332690001951) (lf 100066832859176) (lf 4764917767)) (node (lf 123705863954577) (lf 138554371768524) (lf 123705863954577) (lf 123705863954577)) (node (lf 31339638497305) (lf 909375) (lf 31339638497305) (lf 31339638497305)) (node (lf 14832738501) (lf 3514795) (lf 14832738501) (lf 14832738501))) (node (node (lf 29139004497941) (lf 123709823778976) (lf 117660629778496) (lf 29139004497941)) (node (lf 89464347826474012186542088) (lf 958547) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 138551351550108) (lf 3195139) (lf 138551351550108) (lf 138551351550108)) (node (lf 123709085556881) (lf 3408249) (lf 123709085556881) (lf 123709085556881))) (node (node (lf 47832446984199) (lf 130857454854342) (lf 47832446984199) (lf 47832446984199)) (node (lf 1450033) (lf 8389566517) (lf 1450033) (lf 1450033)) (node (lf 1613893) (lf 3490079) (lf 1613893) (lf 1613893)) (node (lf 103366625961301253300994070) (lf 125354526933016) (lf 103366625961301253300994070) (lf 103366625961301253300994070))) (node (node (lf 32437673631771) (lf 132506789404873) (lf 32437673631771) (lf 32437673631771)) (node (lf 1482900) (lf 16577650871) (lf 1482900) (lf 1482900)) (node (lf 1646665) (lf 3408183) (lf 1646665) (lf 1646665)) (node (lf 53332287234073) (lf 109961766567966) (lf 53332287234073) (lf 53332287234073)))) (node (node (node (lf 22541129293829) (lf 123710025162959) (lf 125355600674856) (lf 22541129293829)) (node (lf 123708011454617) (lf 13503521126143398363182) (lf 123708011454617) (lf 123708011454617)) (node (lf 66524279021593) (lf 1024113) (lf 66524279021593) (lf 66524279021593)) (node (lf 14027448519) (lf 3506533) (lf 14027448519) (lf 14027448519))) (node (node (lf 12147957909) (lf 107598678076773038304034852) (lf 131954281152576) (lf 12147957909)) (node (lf 127555161366664) (lf 1007699) (lf 127555161366664) (lf 127555161366664)) (node (lf 4228341815) (lf 3326211) (lf 4228341815) (lf 4228341815)) (node (lf 5839151123) (lf 3219847) (lf 5839151123) (lf 5839151123))) (node (node (lf 118209782210711) (lf 66527500755045) (lf 118209782210711) (lf 118209782210711)) (node (lf 132504104607889) (lf 8121147479) (lf 132504104607889) (lf 132504104607889)) (node (lf 13758963909) (lf 3457321) (lf 13758963909) (lf 13758963909)) (node (lf 135804653068487) (lf 86871887822876) (lf 135804653068487) (lf 135804653068487))) (node (node (lf 88521223397525) (lf 132506789388457) (lf 88521223397525) (lf 88521223397525)) (node (lf 93696104730989123407855638) (lf 16712122600) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 99135754527527676485877768) (lf 3227973) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 53332555816989) (lf 1376296) (lf 53332555816989) (lf 53332555816989))))) (node (node (node (node (lf 1409359877) (lf 16980386013) (lf 1753174) (lf 1409359877)) (node (lf 53328528793629) (lf 132506789159081) (lf 53328528793629) (lf 53328528793629)) (node (lf 31339772813353) (lf 16980599003) (lf 31339772813353) (lf 31339772813353)) (node (lf 1794253) (lf 3490121) (lf 1794253) (lf 1794253))) (node (node (lf 92919001391241) (lf 1843297) (lf 131953475846196) (lf 92919001391241)) (node (lf 30239724216359) (lf 132507057856689) (lf 30239724216359) (lf 30239724216359)) (node (lf 35738221977629) (lf 991297) (lf 35738221977629) (lf 35738221977629)) (node (lf 1712209) (lf 3506535) (lf 1712209) (lf 1712209))) (node (node (lf 47830433718291) (lf 1892455) (lf 131956428636256) (lf 47830433718291)) (node (lf 7315365933) (lf 2056439) (lf 7315365933) (lf 7315365933)) (node (lf 1581121) (lf 3383707) (lf 1581121) (lf 1581121)) (node (lf 14765670596) (lf 85772107743256) (lf 14765670596) (lf 14765670596))) (node (node (lf 84628054252196339615170568) (lf 66527500754985) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1482805) (lf 7986798679) (lf 1482805) (lf 1482805)) (node (lf 56630687899719) (lf 3309867) (lf 56630687899719) (lf 56630687899719)) (node (lf 1108007568553853078) (lf 109961632350236) (lf 1108007568553853078) (lf 1108007568553853078)))) (node (node (node (lf 4764803079) (lf 16980353181) (lf 1966192) (lf 4764803079)) (node (lf 53330676293657) (lf 139104396091597) (lf 53330676293657) (lf 53330676293657)) (node (lf 31339772715033) (lf 139105000063164) (lf 31339772715033) (lf 31339772715033)) (node (lf 14027432133) (lf 3473751) (lf 14027432133) (lf 14027432133))) (node (node (lf 1543675923) (lf 123709958095008) (lf 126456051843126) (lf 1543675923)) (node (lf 10847144907794660253702) (lf 1085498367650955440) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 139101174472885) (lf 8389599329) (lf 139101174472885) (lf 139101174472885)) (node (lf 132506252353743) (lf 3539315) (lf 132506252353743) (lf 132506252353743))) (node (node (lf 47832447000599) (lf 108203214782563847118569510) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228243495) (lf 8389599349) (lf 4228243495) (lf 4228243495)) (node (lf 869299194305052832) (lf 3473689) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1761367) (lf 100065759117336) (lf 1761367) (lf 1761367))) (node (node (lf 87971199107208) (lf 57731139051561) (lf 87971199107208) (lf 87971199107208)) (node (lf 93091568007182266614972436) (lf 16712130775) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 127008023109831) (lf 3506485) (lf 127008023109831) (lf 127008023109831)) (node (lf 48934106505241) (lf 1294366) (lf 48934106505241) (lf 48934106505241)))) (node (node (node (lf 4765048839) (lf 6510338079) (lf 105564391079976) (lf 4765048839)) (node (lf 123708011454623) (lf 7584211047) (lf 123708011454623) (lf 123708011454623)) (node (lf 66524279119913) (lf 7449862207) (lf 66524279119913) (lf 66524279119913)) (node (lf 15906480325) (lf 3539297) (lf 15906480325) (lf 15906480325))) (node (node (lf 29138736029701) (lf 6913040483) (lf 123158187999296) (lf 29138736029701)) (node (lf 89464347826477860678565896) (lf 958515) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 138551150149788) (lf 3227907) (lf 138551150149788) (lf 138551150149788)) (node (lf 132506252353737) (lf 3506553) (lf 132506252353737) (lf 132506252353737))) (node (node (lf 100615985504407) (lf 135255501365446) (lf 100615985504407) (lf 100615985504407)) (node (lf 91882494649641645491191824) (lf 7852564533) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 55530505183301) (lf 3309863) (lf 55530505183301) (lf 55530505183301)) (node (lf 103367511432038939215151126) (lf 126454038577176) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 10604478619) (lf 136904835915977) (lf 10604478619) (lf 10604478619)) (node (lf 1499191) (lf 2039929) (lf 1499191) (lf 1499191)) (node (lf 40136939708425) (lf 3473719) (lf 40136939708425) (lf 40136939708425)) (node (lf 66526963769369) (lf 117658348077086) (lf 66526963769369) (lf 66526963769369)))) (node (node (node (lf 22541666164741) (lf 123710025162911) (lf 126455112319016) (lf 22541666164741)) (node (lf 123708011454609) (lf 132507192058063) (lf 123708011454609) (lf 123708011454609)) (node (lf 4228358203) (lf 1024097) (lf 4228358203) (lf 4228358203)) (node (lf 14966989007) (lf 3539301) (lf 14966989007) (lf 14966989007))) (node (node (lf 12147990677) (lf 130307766132933) (lf 125357748158536) (lf 12147990677)) (node (lf 15570641032) (lf 811091) (lf 15570641032) (lf 15570641032)) (node (lf 4228309039) (lf 3350935) (lf 4228309039) (lf 4228309039)) (node (lf 6107586579) (lf 3416479) (lf 6107586579) (lf 6107586579))) (node (node (lf 100066162573463) (lf 57731273498697) (lf 100066162573463) (lf 100066162573463)) (node (lf 3691421747) (lf 8121147447) (lf 3691421747) (lf 3691421747)) (node (lf 15369576645) (lf 3522857) (lf 15369576645) (lf 15369576645)) (node (lf 1108007568553951430) (lf 1277980) (lf 1108007568553951430) (lf 1108007568553951430))) (node (node (lf 86441664369572614550798358) (lf 136904835899593) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 93696104703966975552176150) (lf 2040054) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 99135754527527676485861384) (lf 3293509) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15101305051) (lf 1474612) (lf 15101305051) (lf 15101305051))))) (node (node (node (node (lf 4630585349) (lf 15101304989) (lf 1835104) (lf 4630585349)) (node (lf 53328528793625) (lf 136904835670185) (lf 53328528793625) (lf 53328528793625)) (node (lf 31339772813337) (lf 16913490138) (lf 31339772813337) (lf 31339772813337)) (node (lf 1794255) (lf 3244363) (lf 1794255) (lf 1794255))) (node (node (lf 110512261243017) (lf 106389051217826615441096736) (lf 105565330604086) (lf 110512261243017)) (node (lf 30239321546759) (lf 132507057660081) (lf 30239321546759) (lf 30239321546759)) (node (lf 33538661785629) (lf 925793) (lf 33538661785629) (lf 33538661785629)) (node (lf 53331750363153) (lf 3539303) (lf 53331750363153) (lf 53331750363153))) (node (node (lf 30238650343447) (lf 108203214782563847118798918) (lf 126459138850916) (lf 30238650343447)) (node (lf 3288719399) (lf 2023635) (lf 3288719399) (lf 3288719399)) (node (lf 106115557105825) (lf 3211535) (lf 106115557105825) (lf 106115557105825)) (node (lf 14765670548) (lf 86871619387416) (lf 14765670548) (lf 14765670548))) (node (node (lf 84628054252200188107210760) (lf 57731273269289) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 93089501971846011145191444) (lf 7986798647) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 47833655336967) (lf 3178801) (lf 47833655336967) (lf 47833655336967)) (node (lf 53332287348809) (lf 125354795368476) (lf 53332287348809) (lf 53332287348809)))) (node (node (node (lf 4764852231) (lf 1826911) (lf 2031736) (lf 4764852231)) (node (lf 123705863954589) (lf 139104127590605) (lf 123705863954589) (lf 123705863954589)) (node (lf 66524279136297) (lf 139104999932092) (lf 66524279136297) (lf 66524279136297)) (node (lf 14832771277) (lf 3490135) (lf 14832771277) (lf 14832771277))) (node (node (lf 1220629) (lf 1013431976714698912) (lf 131953610063926) (lf 1220629)) (node (lf 1384489) (lf 1085497268139327664) (lf 1384489) (lf 1384489)) (node (lf 139101174472861) (lf 8389533761) (lf 139101174472861) (lf 139101174472861)) (node (lf 123709085556937) (lf 3252619) (lf 123709085556937) (lf 123709085556937))) (node (node (lf 47832446984211) (lf 1108016365787996358) (lf 47832446984211) (lf 47832446984211)) (node (lf 7449600047) (lf 8121131109) (lf 7449600047) (lf 7449600047)) (node (lf 106115624206496) (lf 3490073) (lf 106115624206496) (lf 106115624206496)) (node (lf 48934106488855) (lf 105563317338136) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 87971199090824) (lf 66528037642281) (lf 87971199090824) (lf 87971199090824)) (node (lf 93091568025198314593222676) (lf 16712130743) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 117661570236615) (lf 3522869) (lf 117661570236615) (lf 117661570236615)) (node (lf 66526426882073) (lf 92369580261406) (lf 66526426882073) (lf 66526426882073)))) (node (node (node (lf 1122313) (lf 6376054815) (lf 109962437656616) (lf 1122313)) (node (lf 106113677893785) (lf 7449927759) (lf 106113677893785) (lf 106113677893785)) (node (lf 66524279119897) (lf 14093861976347205419070) (lf 66524279119897) (lf 66524279119897)) (node (lf 7449731143) (lf 3375461) (lf 7449731143) (lf 7449731143))) (node (node (lf 29139004465157) (lf 107598678076773038304280612) (lf 125357211287616) (lf 29139004465157)) (node (lf 128104984289417) (lf 974931) (lf 128104984289417) (lf 128104984289417)) (node (lf 1564735) (lf 3252619) (lf 1564735) (lf 1564735)) (node (lf 132506252353681) (lf 3539321) (lf 132506252353681) (lf 132506252353681))) (node (node (lf 118208171548823) (lf 1908841) (lf 118208171548823) (lf 118208171548823)) (node (lf 106114751733905) (lf 2023543) (lf 106114751733905) (lf 106114751733905)) (node (lf 55530236715013) (lf 3375401) (lf 55530236715013) (lf 55530236715013)) (node (lf 103367511405016791359471638) (lf 131951596797976) (lf 103367511405016791359471638) (lf 103367511405016791359471638))) (node (node (lf 14631010459) (lf 136905372803301) (lf 14631010459) (lf 14631010459)) (node (lf 93694038668630720082395158) (lf 113643491687329514818043960) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 48933166948361) (lf 3506487) (lf 48933166948361) (lf 48933166948361)) (node (lf 14967087323) (lf 125354929586206) (lf 14967087323) (lf 14967087323)))) (node (node (node (lf 22541666230281) (lf 123710025097375) (lf 131952670539816) (lf 22541666230281)) (node (lf 29140078370853) (lf 16040902862) (lf 29140078370853) (lf 29140078370853)) (node (lf 1548349) (lf 1024065) (lf 1548349) (lf 1548349)) (node (lf 14966972615) (lf 3359079) (lf 14966972615) (lf 14966972615))) (node (node (lf 98966516727957) (lf 15839592677) (lf 126457259802696) (lf 98966516727957)) (node (lf 163831125229612) (lf 811059) (lf 163831125229612) (lf 163831125229612)) (node (lf 4228309023) (lf 3482023) (lf 4228309023) (lf 4228309023)) (node (lf 1761491) (lf 3383707) (lf 1761491) (lf 1761491))) (node (node (lf 117658348617879) (lf 57731273498665) (lf 117658348617879) (lf 117658348617879)) (node (lf 3959857203) (lf 974951) (lf 3959857203) (lf 3959857203)) (node (lf 15369609413) (lf 3162411) (lf 15369609413) (lf 15369609413)) (node (lf 999917328870719638) (lf 92369446043676) (lf 999917328870719638) (lf 999917328870719638))) (node (node (lf 86441664369572614550765582) (lf 136904835899561) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 93696104730989123407757334) (lf 16712122600) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 128106595147913) (lf 3342661) (lf 128106595147913) (lf 128106595147913)) (node (lf 139103322218715) (lf 1490998) (lf 139103322218715) (lf 139103322218715))))) (node (node (node (node (lf 2483200005) (lf 139103322218701) (lf 1867876) (lf 2483200005)) (node (lf 35736342732825) (lf 1941613) (lf 35736342732825) (lf 35736342732825)) (node (lf 66524279136309) (lf 2072701) (lf 66524279136309) (lf 66524279136309)) (node (lf 14631420108) (lf 3342667) (lf 14631420108) (lf 14631420108))) (node (node (lf 109961364504713) (lf 123709958095056) (lf 109963377180726) (lf 109961364504713)) (node (lf 56628540153895) (lf 1085498367919587536) (lf 56628540153895) (lf 56628540153895)) (node (lf 68723570810925) (lf 925761) (lf 68723570810925) (lf 68723570810925)) (node (lf 62127843385361) (lf 3211631) (lf 62127843385361) (lf 62127843385361))) (node (node (lf 47830836387863) (lf 108203214782563847118798886) (lf 131956697071716) (lf 47830836387863)) (node (lf 4228259887) (lf 2056403) (lf 4228259887) (lf 4228259887)) (node (lf 106115624304816) (lf 3375385) (lf 106115624304816) (lf 106115624304816)) (node (lf 14094467220) (lf 1245208) (lf 14094467220) (lf 14094467220))) (node (node (lf 84628054252200188107194376) (lf 66527500738633) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 93091568025198314593337380) (lf 7986667575) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 118211393167559) (lf 3375413) (lf 118211393167559) (lf 118211393167559)) (node (lf 66526963769431) (lf 126454307012636) (lf 66526963769431) (lf 66526963769431)))) (node (node (node (lf 2617434119) (lf 6510338135) (lf 2064508) (lf 2617434119)) (node (lf 106113677910169) (lf 131957302001868) (lf 106113677910169) (lf 106113677910169)) (node (lf 66524279136281) (lf 139104060407996) (lf 66524279136281) (lf 66524279136281)) (node (lf 15906513101) (lf 3318163) (lf 15906513101) (lf 15906513101))) (node (node (lf 29138736029715) (lf 123709957996704) (lf 109964048269376) (lf 29138736029715)) (node (lf 89464347826477860678582308) (lf 974965) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 139100905971869) (lf 8389402689) (lf 139100905971869) (lf 139100905971869)) (node (lf 132506252353741) (lf 3375481) (lf 132506252353741) (lf 132506252353741))) (node (node (lf 47832447049751) (lf 135255904026855) (lf 47832447049751) (lf 47832447049751)) (node (lf 7449468943) (lf 8121131061) (lf 7449468943) (lf 7449468943)) (node (lf 106115489988768) (lf 3522841) (lf 106115489988768) (lf 106115489988768)) (node (lf 103367511432038939215151174) (lf 109961363914776) (lf 103367511432038939215151174) (lf 103367511432038939215151174))) (node (node (lf 17044376608787) (lf 136905372803303) (lf 17044376608787) (lf 17044376608787)) (node (lf 1540277) (lf 16577781975) (lf 1540277) (lf 1540277)) (node (lf 126457663258823) (lf 3359031) (lf 126457663258823) (lf 126457663258823)) (node (lf 66526963769417) (lf 100066161770526) (lf 66526963769417) (lf 66526963769417)))) (node (node (node (lf 22541666164743) (lf 123710025195735) (lf 117659019165736) (lf 22541666164743)) (node (lf 123708011454621) (lf 7449927727) (lf 123708011454621) (lf 123708011454621)) (node (lf 35737953443865) (lf 1024121) (lf 35737953443865) (lf 35737953443865)) (node (lf 5302181903) (lf 3391845) (lf 5302181903) (lf 5302181903))) (node (node (lf 10537345173) (lf 107598678058756990325784612) (lf 126456722931776) (lf 10537345173)) (node (lf 15570698409) (lf 974899) (lf 15570698409) (lf 15570698409)) (node (lf 4362592311) (lf 3293443) (lf 4362592311) (lf 4362592311)) (node (lf 8855378520966094717072) (lf 3187075) (lf 8855378520966094717072) (lf 8855378520966094717072))) (node (node (lf 118209782161559) (lf 62129454243941) (lf 118209782161559) (lf 118209782161559)) (node (lf 132504104607913) (lf 8121147495) (lf 132504104607913) (lf 132504104607913)) (node (lf 1459208065542299652) (lf 3408169) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 103367511432038939215052822) (lf 136349643374616) (lf 103367511432038939215052822) (lf 103367511432038939215052822))) (node (node (lf 1286173) (lf 132506789388489) (lf 1286173) (lf 1286173)) (node (lf 93696104730989123407855654) (lf 16712122600) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 99135754527523827993837576) (lf 3522871) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 9224371956933029675162) (lf 126454441230366) (lf 9224371956933029675162) (lf 9224371956933029675162)))) (node (node (node (lf 40134926016521) (lf 122610245099679) (lf 109963242962996) (lf 40134926016521)) (node (lf 55528894308389) (lf 1974385) (lf 55528894308389) (lf 55528894308389)) (node (lf 33539064504349) (lf 991345) (lf 33539064504349) (lf 33539064504349)) (node (lf 13893165199) (lf 3408231) (lf 13893165199) (lf 13893165199))) (node (node (lf 1237015) (lf 15571132612) (lf 131954818023496) (lf 1237015)) (node (lf 4094042157) (lf 679987) (lf 4094042157) (lf 4094042157)) (node (lf 106115691372703) (lf 3514795) (lf 106115691372703) (lf 106115691372703)) (node (lf 1794259) (lf 3539327) (lf 1794259) (lf 1794259))) (node (node (lf 1253401) (lf 62129454243881) (lf 1253401) (lf 1253401)) (node (lf 3557187603) (lf 974935) (lf 3557187603) (lf 3557187603)) (node (lf 125358017413317) (lf 3195179) (lf 125358017413317) (lf 125358017413317)) (node (lf 1108007568553951382) (lf 100066027552796) (lf 1108007568553951382) (lf 1108007568553951382))) (node (node (lf 8191075032088930599054) (lf 136905372803273) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 16510337207) (lf 2040040) (lf 16510337207) (lf 16510337207)) (node (lf 181425459019852) (lf 3408201) (lf 181425459019852) (lf 181425459019852)) (node (lf 16980353243) (lf 1572928) (lf 16980353243) (lf 16980353243))))))
set_option maxRecDepth 65536 in
private def p1881794 : Prog := (q (q (q (q (q (q (q (q (w 0x112e0b181e5039d 0x7421cbc3bb072d 0xe240e8c1d7056a 0x75e03283470686) (w 0xe22108c21103d2 0xaf407d42b5877a 0xcfc1d083750492 0x7441c5838d067a)) (q (w 0xb9c0b18265014e 0xcfe1de836e867b 0xa240af4389868e 0x6fc18183090386) (w 0x1e603c8072889b 0x113e0e982b5068d 0x114615b82bf03a5 0x3e2229c2c70389))) (q (q (w 0x78a22ac04f01b6 0x59c0eec1dd058a 0x6cc11341e38432 0xba413982f688af) (w 0xe841d4838a84e7 0x116614282fe8717 0x70a22dc10701d5 0x9fc17f445d82b2)) (q (w 0x11861b780f688bf 0x116a231c1b30461 0xacc072445b81b6 0xa2418740e581da) (w 0xace17582fa81db 0xc32232c2ed05f5 0xeec1d844678256 0xaf411b446986d2)))) (q (q (q (w 0x4be097830c88d7 0xda2236c20b0389 0xe441b5446f8776 0x11c6143830e86d7) (w 0x2f21cec3bd0739 0x6440c3436386c6 0x8bc118819d03ea 0x100c02a83ea833b)) (q (w 0xff4178810080ab 0x8fe0ad823e83eb 0x41b083ad0665 0x11ce06d80e6877b) (w 0x73e16f820f039d 0xce207bc0db01ed 0xe441c643398676 0x7441c6c3750677))) (q (q (w 0x1156173845488eb 0x84223bc38d01f5 0xe441c14211808e 0xd3e1a0834e88f3) (w 0xcce19a83330001 0xd6a19ac34308c1 0xd041bb435b8682 0xd061a0836c86ef)) (q (w 0x2f21b6c3bd0179 0x840bb436186c2 0xe161c2817e82ef 0xda61b483bb0691) (w 0x3f21c0c3a90701 0xf821ddc2e1008a 0xeea045c08b0112 0xea41ac43bd827a))))) (q (q (q (q (w 0x7521f0c34b06b3 0x45c208446188ee 0x42c2094477884a 0x842084c4770212) (w 0xadc07a4211810a 0x9ac05840f581fa 0xdbc07d40fd813e 0xdac07443438686)) (q (w 0x105a157c2af069a 0xb9c230436b841e 0x105e012806c86df 0x8d2230c1bd038d) (w 0x91223bc0eb057a 0x5e223dc1d50576 0x9bc17c447d834e 0xba417d447f85d2))) (q (q (w 0x70410b81da8903 0x121615d82488907 0x103a01cc03901e1 0x6b411844878632) (w 0xe441cc41ad840e 0xe66143830a840f 0x7d21d0c3a90741 0x80c187405780ae)) (q (w 0xe441c1817883eb 0xce619c80008707 0x91a1d4c01f02f5 0x8cc12444898466) (w 0xd32245c2e302c6 0x4241e64207840e 0x15e07980568213 0x1034079c46507f9)))) (q (q (q (w 0xf1c08c810b091b 0x80c0e241198072 0x124623283ca891f 0xfec08981030919) (w 0xbac17b41198232 0x116e167845a891b 0x112a245c25b0915 0xcdc000444b85c6)) (q (w 0x61988000866f 0x2f2198c35d0179 0xe1c0bf40bd86be 0xb061d582c082ff) (w 0xd421a6c3910699 0xedc19843518722 0x61dc80008663 0xde205ec3b90179))) (q (q (w 0xe3c1bd435d875a 0xcde1c7833686bf 0x11da1bcc1830899 0x27c11c437b813e) (w 0x27c23580e68473 0xe1e169846f072e 0xc221c7c46901d1 0xb3c2104391851e)) (q (w 0x5440e443ab859a 0xede0208332875b 0x8cc14980a7048d 0xee60538488848f) (w 0x1172123c2e1048d 0x29407d42e18412 0x8cc14982448843 0xede02483b6848b)))))) (q (q (q (q (q (w 0x34e069833106c9 0xcc60ab833906f9 0x4412443658012 0x32406284888023) (w 0x3e00780108193 0x3ba008c34f0769 0x1c058437d8256 0x19c1f080b2800f)) (q (w 0xa61a280288167 0x70a1a2c2e50771 0xc8420643e1858e 0xee40ca8248889b) (w 0x29c172823304ba 0x1941c483bc832b 0x6440af4045808a 0x10ba0e3c1c5038e))) (q (q (w 0xacc22643898652 0xef61bb83a48773 0xe6219ac33506a9 0xca42184399823a) (w 0xdf4220446b8772 0xee623583b90636 0x3ea220c19302bd 0xd8419b83b70152)) (q (w 0x8ba054c2e506c6 0x121422543b78352 0xbe613a82f88897 0x922151c2a3028d) (w 0x6f40e1446b8716 0x56e0ad81c288ef 0x11ee15a839d08f5 0x6a610c81a9044d)))) (q (q (q (w 0xeba0eac04b03a9 0xc40304485867e 0x124e04780688913 0xc3224ac12d061d) (w 0xd041cd4497825a 0x126e17581de8933 0x8f224ec35106e9 0xa2c0af449f8512)) (q (w 0x6f417044a18512 0x11b601b846c85c3 0x3e2251c12901d1 0xbd203dc07b093a) (w 0x43616d810d04d2 0x63c0e182c70611 0x12320c6c18d0316 0x5bc0ed449d84fe))) (q (q (w 0x7060e081de894b 0xbf2253c3b105e9 0x80c0e144a984fe 0x12b6012806a8957) (w 0x44e0898397094d 0x5b2253c45101f5 0x12be127825105de 0x12c608a82cf05e9)) (q (w 0xb9c259c45101f1 0x12d615a833f0096 0x1172244c0810911 0x4417a445d8402) (w 0x58c108401180c2 0x16408042118042 0x121624280fa80b3 0x12ba25bc2b103a5))))) (q (q (q (q (w 0x8c20ccc2510332 0x12be0d98205012e 0x11c225cc10705e9 0x66c1184471823a) (w 0x12ee140848c8337 0xab614581af0559 0x126a25ec1b5045d 0xba4127449b837a)) (q (w 0x436166810c897f 0x91a1bcc1ff06f1 0x95c122424784be 0x8e61698238848b) (w 0x11ea0eac2e703a9 0xb4c1bd425785c6 0x11ee17384a686f7 0x9121a2c25d0689))) (q (q (w 0xb4c11b424585ba 0x4ba253c233013e 0x4be105803b08a6 0xb5c12c8113094d) (w 0x12c408a838e8227 0x3c1b642d7859e 0x39c063811b0056 0x3dc07d80af01d6)) (q (w 0x36c1bb835b0682 0x39a063c0a705ca 0xd0406380af017e 0x31e05380db06b6) (w 0x3240668335015d 0xd1405382e504ba 0x3c01583368193 0x3ac11b80fb0012)))) (q (q (q (w 0xd542378397067e 0x8cc06d82d306ae 0x29c12e809f05ca 0x31c00180ea8013) (w 0x55a007c0db0682 0x8d400281730312 0x2c4007839b046e 0xb4c1b1835f0012)) (q (w 0xb94053825d0492 0x27c06d80c90466 0xc040dd82c0800b 0xe141ae81568013) (w 0x24198402b8312 0x62406080050056 0xe6c11b823502e6 0x2bc0ca82d3001e))) (q (q (w 0x97412480b10016 0x2611982e5014e 0xc3a005c0a101d5 0xacc218402b8326) (w 0x89c0d181788143 0xcf41d1820d08f2 0x58c053804b0916 0x119421240c78042)) (q (w 0x31e10180c70193 0x83c0eb804b0191 0x4bc06384330116 0x2840b1843504aa) (w 0x84137843704ea 0xa04209827f085e 0x22c23281088117 0xf340f58281079a))))))) (q (q (q (q (q (q (w 0x9fc21780a10072 0xad423d408b85fe 0x126411b40a1867e 0x18a063c2d301d6) (w 0x3ea031c10f0096 0xb9c24580c9877a 0x13407080fa819b 0x84c10783f2809b)) (q (w 0x426190840481c3 0x120a08dc19b0455 0x3d2097c2ef02d2 0x10aa0abc13d009e) (w 0xd4c055417385d2 0xca422140ab866e 0xce40bf4195864e 0xae0c8802a82ff))) (q (q (w 0x12e20c8c09f01d5 0x264118419b85b6 0x41402580f88347 0xbd20ddc0db05ce) (w 0x29c06641d783da 0x83605380f6819b 0x1292109c0a70775 0xbfa11bc2eb037a)) (q (w 0x30c00242c184f6 0x36c10680e70272 0xe7419f846f05ba 0xd5c1cb823506aa) (w 0x30e12e8233013e 0x2ba16ec34d0911 0x26c11840af8186 0xc3e02581d08603)))) (q (q (q (w 0x12aa08cc11907f1 0xb4c0574327837a 0x2be12e80a7013e 0xad41ce81630895) (w 0xcd601b80688663 0xcde04f82d301cd 0x8a2187c20f061d 0xcca102c2050436)) (q (w 0xaa2052c361014a 0x3c0584229836a 0xcd2007c09f0466 0xc0034095812a) (w 0x27405f80e48007 0xf7c0968424800f 0xcd61448240817f 0xce604e812501c9))) (q (q (w 0x12f2125c0a70495 0x8cc11a409b8136 0x17602e8100867b 0x421a2c0470911) (w 0xb6408a80470102 0x20614382348023 0x91208ac1ab0459 0x11ac0ea422d8716)) (q (w 0x87610e811483ab 0x9e614482790479 0x9121a6c28105fd 0x5940bf424582c6) (w 0x5fe1b4806082cb 0x2213cc2790815 0x6941d44353873a 0xe541ad835286ab))))) (q (q (q (q (w 0x8cc04f82350736 0x4441fc423581b6 0x394238837a8223 0xaae14d82aa86a7) (w 0xfe4134849f080d 0x9405d435784aa 0x102a012c3c70802 0x2b613680ad06ae)) (q (w 0x39209fc13f01fd 0xa6c0c340e586d2 0x9b61458303097e 0x127a19ec25d0679) (w 0x9cc21f435784ea 0xd7e232842c86bb 0xe421b1c38d03a5 0x39a0c7c309031e))) (q (q (w 0x14c1fe409d813a 0x39e12e84a680a7 0x66a026c2e70099 0x234102419b859e) (w 0x44e1668112811b 0x18a005c2d30015 0x42c109406383da 0x836172820c840b)) (q (w 0x92a057c103015d 0x7a4187421385ca 0x9b6137826c8497 0xcc2002c1030009) (w 0x40c061430f85c6 0x4601880108187 0x2211ac25d0469 0x117c1474009813e)))) (q (q (q (w 0x64c17f823b02be 0x80c18482c50386 0x83211dc2fb0586 0xb4c061420d8206) (w 0x460f680108187 0x2211ac2d30469 0x73410940098206 0x29c1b8839f01f6)) (q (w 0x3d40e682488427 0x3d61718371073e 0xd1a0e6c3bd0491 0xaf41b742498686) (w 0x75602582e703aa 0x854027836302ad 0x2b41fc428f85ce 0x101c12c8408815b))) (q (q (w 0x9c417b840c84b3 0xbde17b83d68663 0x27c237839706a5 0xd4e22780608687) (w 0x37c021817f01d5 0x6e4021835281bf 0x3ae10584948087 0x9021a9c20b07b5)) (q (w 0x712146c28d02ba 0x9b418641c5807a 0xd8e0c5815e84db 0x2aa1b6c13f00b9) (w 0x2840e9813b0372 0x12c17382b5096a 0x64616981908157 0x5920aec15d030d)))))) (q (q (q (q (q (w 0x54e0bd817902a6 0x28405580130495 0x4e107804b056a 0x82c096826d0929) (w 0x5961a380648157 0x4ee09d80a301ed 0x61a028c0510841 0x8c408d8379035e)) (q (w 0xeb20bdc20308c6 0x6be1a18387005a 0xd72125c15f0955 0x79c192840d08fe) (w 0xc4407a426d83ca 0x8cc19b846f0426 0x3d605380db04ba 0x10720f3c1e70819))) (q (q (w 0x832188c459064a 0x51c1d2813506ee 0x47c068811d000a 0x1605780f5024a) (w 0xb04236844707d2 0x10e408182fb058a 0xc941af844907aa 0x79c188826d05be)) (q (w 0x3d6111819503d2 0x51e14383970679 0x3d60f3845f01e9 0x10ec081800507c5) (w 0xb141ab841508da 0x109c17182fb069a 0xc941c4843f08ca 0x79c07a843d079e)))) (q (q (q (w 0x160f281e904da 0x3d601c83250845 0x3d607a832507a9 0x65622f8039083d) (w 0x3d40ca845f079d 0x7a40f2800503ce 0x7fc0df81c2800b 0x65605380a081eb)) (q (w 0x36c053824900c1 0xd400441c38096 0x11bc1ac83a10322 0x40c06d837106e6) (w 0x29c24284b083cf 0x7a608380db04c6 0x11bc15a84b701d1 0xc40308349068e))) (q (q (w 0x36c02581050112 0x114415880e883ff 0xd1c23782b503a6 0x54a111c0610692) (w 0x8940aa816103f2 0x7c0d2835502f2 0xd419c401f84d6 0xa641d38001017a)) (q (w 0x3415c8315019e 0x1f40e881d3032e 0x11bc1a8833b077e 0xdd41bb806f00e2) (w 0x40c22a807b06e2 0x3606d813d009e 0xdd201ac04f0329 0x13c0dd810505ba))))) (q (q (q (q (w 0xc404481c280df 0xd40b1841480e3 0xd615a804f03a2 0x4f4027847508a9) (w 0x83c041800c80f7 0xcdc1878366801b 0x20e12d80db014e 0xebc1bb82b50965)) (q (w 0x2f616c82f5076a 0x1f414b82950051 0xd441df83150002 0x6e400d8017003a) (w 0x1141ba83770572 0x42c0538205051e 0xcda000c047027a 0x11040e4401786ce))) (q (q (w 0xf740ff83c88053 0xf640ff83c4808b 0xf9c0ff83d280fb 0x41608183f8819f) (w 0xaba0a9c4b502c9 0x5561118061056e 0x12c1f280a1002d 0x36c02281ff014e)) (q (w 0x1ee0b1807a802f 0x58608283ed082a 0x20c1b3803507e1 0xd608280db066e) (w 0xfdc1f3800d0835 0x1ec21d408385aa 0xa8c185407b87ea 0x58401a807a82cb)))) (q (q (q (w 0x72c07081050106 0x59408e83fd006b 0xdc20b2c2c3053e 0xb4c04f830b028e) (w 0x58403d811d041a 0xb0c0828083006a 0x4d407981cb01c2 0x119423f829f02ca)) (q (w 0xbec162846d05fe 0x2bc204403588be 0x34606883f9080e 0x101c20481e70419) (w 0x53409a83db07f2 0xd404783fd01a2 0x1194162835708da 0x55a01ac2fb08fe))) (q (q (w 0xf0c1e880d183ce 0x11403e8017014e 0x38408e812d019e 0x1ba00bc1050396) (w 0xc0c8406f827a 0xcf41cd835b0682 0xb4c12e809f046a 0x1ec001c0a701b6)) (q (w 0xa1c041845f02c2 0x5c186830b0416 0x72c070829f020a 0x5e17482d50586) (w 0x47405f803102a9 0xcf4103848880f7 0xc2c105828707be 0xb4c04f807b061a)))))))) (q (q (q (q (q (q (q (w 0x104402380850222 0xfbc1e584290856 0xb0c17682e9002e 0x5e0e580e10286) (w 0xf2203dc00d07c9 0x1be1f683dd00de 0x29c1e280d10785 0x6042800080fb)) (q (w 0x72c070807107b2 0x1f41e8408385ce 0x341f3407d8106 0xf0a041c2e707ee) (w 0x3617383c5001a 0x122405fc3690321 0x840a940cf8062 0x21406783e3027a))) (q (q (w 0x192042c04b01b6 0x840188089017e 0x38404283f107b2 0x19602580db0396) (w 0x34032807b07e9 0x1bc03e808304e6 0xf42006c10505ce 0x38400183f50002)) (q (w 0xfe420482e70396 0x82c0558495050e 0x614f8105001a 0x1142006c2bf039d) (w 0x11c1a380cf056a 0x117c1f14047868a 0x642032c211008e 0xd1c23782b5001a)))) (q (q (q (w 0x58c01080670692 0x22425483f1001b 0x38403283d90062 0x12a421d40658396) (w 0xf1c03283f50422 0x1be08883c680cb 0x19600b83f900ca 0xf9a03dc47f07a5)) (q (w 0x11e23f83f7008e 0x11c03ec47f0889 0xfe4032807b0222 0x109a023c1cb01c2) (w 0x17421583ef0422 0xfe41e381110952 0x5c00080470156 0x601a83570396))) (q (q (w 0x2c06580a90025 0x11bc19f80a1096a 0x10c0308349068e 0x224092811f0096) (w 0x10641e480450062 0xb9c0e5836b07ba 0xcca005c10501b6 0x4e41b080d30032)) (q (w 0x134028813b0182 0x79c00180f70162 0x29c06180af04ba 0x4e04f80db05ce) (w 0xf4c13782e905ed 0xbcc1e183d10026 0x22009c143053e 0x9741d080b10036))))) (q (q (q (q (w 0xf941b980c3013e 0xb9c053807101f6 0x642004c04b01b6 0xf9c018808902fe) (w 0x12c004847f088a 0x41406d800b0026 0x101c00184088013 0x2ac24a828707f2)) (q (w 0x2608280090416 0x109a005c2ed07f9 0x4fc0448031001a 0xfe400583db0952) (w 0x2e0048491080e 0x34a006c2ed02e5 0x2c400f80dd018a 0xe041c98191000e))) (q (q (w 0xd2c1a7846f06b2 0x8403380b30692 0x37c213820f04d6 0x27c16980890062) (w 0x50c14f81cb06da 0xf9a003c00d00f6 0x1c03e401388fe 0x2c00684a90026)) (q (w 0x1e037800907f2 0xc341fe82c306d9 0x24003820b025a 0xd5c01a80010396) (w 0x6226800507f6 0x36c0018399066d 0x419483fe800b 0xc407280668003)))) (q (q (q (w 0x82c24b40078246 0x11341a680008013 0x3ec15d81cc8003 0xc94205400b86de) (w 0x2a000c001001b 0x22a009c1d5057e 0xdf421c401786fa 0x11341948325002e)) (q (w 0x2640bd40018002 0x7240a88238802f 0xc2200cc2c7050e 0xcdc16382bd0102) (w 0x27c1cb8203035e 0x7d400c830c8037 0xd0c016801b023a 0x101200cc3970406))) (q (q (w 0xd0400c401b8002 0xf1c0eb83b50762 0xeac08c80ad080e 0xfe4206801705be) (w 0xaa200cc01b07f6 0x7e0d581150342 0xf6c1e3801107d5 0xb3c00f80930023)) (q (w 0x51410e8010803f 0x10341fd82cf003e 0x8f412a824102ba 0x5c0fa83090606) (w 0xa2407584050406 0xffa000c0010032 0x6620680118646 0x29c24540018002)))))) (q (q (q (q (q (w 0x85409e80bc803f 0xdf40004035809e 0xd2000c40d0022 0xc41ed4043820e) (w 0x52c08e812d05ae 0x6ec1f581350126 0xed41bb804301b6 0xc616c81ed0962)) (q (w 0x24184803d0051 0x2dc16182c50506 0x5c06b820306da 0x12bc0df81c48013) (w 0x99c1568401030e 0x241fe803104aa 0xb3406b820307f6 0x72c00b83c7080e))) (q (q (w 0x95415582588053 0xa41fe81ab0062 0xb341be83fb0012 0x35c0e58407078e) (w 0x103400d80170002 0xa7c00082790032 0x58c02580128003 0xc7c2054009814e)) (q (w 0x1a000c40d0002 0x1e0438117013e 0x6000823b0035 0x9940f582e70011) (w 0xd6c053800e8013 0x4e1f0830c801f 0x5da00cc0ef07f5 0x914200401b82c6)))) (q (q (q (w 0xa6c12640298816 0x10e05180a48063 0x77c0f0822102dd 0x6141bc81b6808b) (w 0x56c0c740478306 0x7f418180470366 0x8ac0488227037e 0x1e40fb404783fa)) (q (w 0x7f418181bf091e 0x85c02381fd0456 0x1360008402808f 0x59c0ed4051808e) (w 0x6f401e848e80bb 0xac08d818680c3 0x184101812d012e 0x1441be8403064e))) (q (q (w 0x86402e402b8002 0x17610c83b680a3 0xac00080570805 0x1860d881868057) (w 0x1840bd818d036d 0x68c115811b042e 0x61a030c0990406 0x18402e8047035a)) (q (w 0x24c02d40618132 0xac0c3805d03c6 0xae170804700c2 0x2da023c1270139) (w 0xac207405d81ae 0xc8c18b840507fe 0xcb4205402b8642 0x19e18e83fe80cb))))) (q (q (q (q (w 0x7e10683bd003d 0x7c037c34d07f1 0x14c0a0401f826e 0xff417680ff0202) (w 0x1c622f840080a7 0x100c1ff8053003e 0x7e01c83fb0566 0x102420682e90661)) (q (w 0x94c127829b02da 0x7c20482e904de 0x103a00fc40d0566 0x9d411e8289063a) (w 0x10341ff801f080e 0x14e000840e803f 0xacc201801f00ca 0x7e1ff83c7081a))) (q (q (w 0x954130823f0801 0x7e008801e80cb 0x784110817d02dd 0xbac17e849b00d6) (w 0x96203cc1bd011e 0x1fa032c24300ca 0x5bc0c2819f00ea 0x8840c3407583b2)) (q (w 0x5f411f407b843e 0x1ec0ee81df00ea 0x3a4094840f051a 0x1a403583db005a) (w 0x6f400f808f012a 0x9dc11f407b878e 0x90c06d807a80fb 0x77410d810880f7)))) (q (q (q (w 0x12b404a804500ea 0x1ec203800f07f2 0xed41d78341073a 0x6f404782e505ea) (w 0x90c03c840d00ca 0xb3c08383c7003e 0x100c02a8079081a 0xfac121801f078e)) (q (w 0x11625183da801f 0x7c2498095005a 0x420780db078e 0x19417a83b50682) (w 0xdc022405585ca 0x1541f54037805a 0x15618d8052808b 0x2d419f820d07f1))) (q (q (w 0x5240a78367026a 0xbfc2078133006e 0x1ac02a84050476 0x114206809500d2) (w 0xfac04780db01c6 0x32022c01f078e 0x8ec17f840504ea 0xb442068407081e)) (q (w 0xe8a006c2cf05a6 0x102c01481a70706 0x95413e8281080e 0xf0417f840102c6) (w 0x12b403580150046 0x1140838105081a 0x7c1e383eb011e 0x8ec2434023801a))))))) (q (q (q (q (q (q (w 0x11619284050053 0x103417f82810816 0x71a02ac107020a 0xbec13e8037058a) (w 0xd9c11d83f9081e 0x2c12b8405014e 0xb940b88163064a 0xa4c12a800d01b6)) (q (w 0x324123400b878e 0xa1420383f9014e 0xb94005840104f6 0x334200400b81b6) (w 0xa0413f840707f2 0x36c005840b04ea 0x95c18981d08017 0xfe420b840102c6))) (q (q (w 0x3e407d8037014e 0xebc1bb8341056a 0x417a840f076a 0x36c172800b081a) (w 0x8c01f8055001a 0xf1c1f5808f001e 0xf0201bc255003e 0x35400a840b08fa)) (q (w 0x2dc05d805d02c6 0x3ec05383f9004a 0xed41d9837708f2 0xb9400f806505ea) (w 0x1a417f840c80d3 0x8c01f8055006e 0x3600780db001a 0x3e0b882850049)))) (q (q (q (w 0x100c027800b05fd 0x742005c1050566 0x58c203840b045a 0x9f4140804f042a) (w 0x100415982ff0806 0x2e006800b001e 0x41c03280350805 0x1840844023859e)) (q (w 0xf1c00f8317081e 0x2c206800d0046 0x7bc01584008017 0x42018061080a) (w 0x103a006c01f078e 0x2c0068023862e 0x117c18c840a801b 0xa6014840a804b))) (q (q (w 0x5d4063802d00d9 0x30c07e809f002a 0x41420380a70466 0xa4140827507f2) (w 0x103c12a80250802 0x36c11d82ff0132 0x100a00ac3c7003e 0xa60f280258566)) (q (w 0xae00a831b0809 0x101c109846f0009 0xbec16084030586 0x97c015840f0566) (w 0x41422f840b0526 0xa4200800f07f2 0x36c1728015080a 0x16005800d081a))))) (q (q (q (q (w 0x3cc20680010045 0x141fe80570806 0xe41fd4005878e 0xfec09580188017) (w 0xf1c002800a801b 0x3c401d8130800b 0x614182400f8032 0x6f417582370592)) (q (w 0x5410b8304802b 0x5617581bd0592 0x1032007c00f07f5 0x61a00cc045063e) (w 0xc02014c20103f6 0x64205402b836a 0xc60b580308033 0x10a01ac2ed05f1))) (q (q (w 0x11c01780330242 0xd0407d845b08e6 0x36c08782cb06ee 0xce10b81c0805f) (w 0xa9a00dc1eb0035 0xbbc0184037853a 0xe606c82288063 0x6201dc3170819)) (q (w 0x1f400c403f866a 0x11602e80188087 0x22001c1030005 0x99400d40098216) (w 0x11e17281e88037 0x13e177816904a5 0x6202ac12b07f5 0x1c400c405d88be)))) (q (q (q (w 0xb6c04f802e80c3 0x1960de845c805f 0x115a034c0f107f5 0x1440c38029042e) (w 0x6241b2406b837a 0x1c60d0825080db 0xfea01ec0e30079 0x119c1fd40758772)) (q (w 0xbc4035801880f3 0x4bc204406b80ca 0x6f422e81a9030e 0x1f622b801880f7) (w 0x14402d8033030d 0x61c10b81f68067 0xb0c02d81e300e6 0x19403581bd0066))) (q (q (w 0x14410d807c80a3 0x1ec02f800480a3 0x1034257801080b7 0x16c02882eb0032) (w 0x640d9808c80e7 0x16c02880730066 0xce032806b037a 0x103401982030045)) (q (w 0xc9a011c019093a 0xce01181f50942 0x1460cd846908b5 0x103202dc0230099) (w 0x4b401e40658566 0x5c0de8033091e 0x5e00c80010806 0x16c14580ed0495)))))) (q (q (q (q (q (w 0x1e4163805503ea 0x5e00c80170406 0x1204002c0050811 0x50407f403380be) (w 0x104024806c80ab 0xc023811300a2 0x9a403a81f3013e 0xc01184048007)) (q (w 0xf1c0b881cb0812 0x6424e840d080e 0x9c4027400387f2 0x8f2001c0190006) (w 0x64001828904ee 0x5624080148007 0x2420484810075 0xa2020c3f90802))) (q (q (w 0xb403440478342 0x11c015404980c6 0xf0400780390136 0xd3c0178049003a) (w 0x101c148810d076a 0x640f6804302b2 0x104025830707f2 0x184206401d8806)) (q (w 0x100c0208171003a 0xc1c00a803a803b 0xc8c20640158046 0x103c00b83ff0566) (w 0xa041534015802a 0x1204002829d003a 0xff401d80150032 0x103c0c9818b0302)))) (q (q (q (w 0x8e00a84030002 0x8c18b84650819 0x542018001081e 0xc5c01a840c8047) (w 0x2e400ec01d07fa 0x664002805f004e 0x5411e82a1054a 0x6cc0af8017081e)) (q (w 0x9e00c81b50046 0x9c015c2750075 0x8c00c81b302be 0x62013c017081e) (w 0x7400c402b8056 0x11400a8017081e 0x7600b840f0056 0x8bc0ce80710051))) (q (q (w 0xf1c00280990462 0x5c207802b003a 0x18401d401d804e 0x103c00e815f02e2) (w 0x14c0338023002e 0x42400ac0150806 0x8e2018065003b 0x1034000832b081d)) (q (w 0x10141e38033004f 0x9a014c023002a 0x8c00a840500c2 0xdb4007402782e2) (w 0xff41cb82ed01ce 0x102400d800906fe 0x72c20381510902 0x3e014805f0046))))) (q (q (q (q (w 0x103c007832b0819 0x101401384010002 0xda007c023002a 0x57c1b184410302) (w 0x3c1fc80190502 0x17400e840d0902 0xfe2007c01d081a 0xd402283fd0012)) (q (w 0x1234201832f07fe 0x5420280430802 0x103c2408409000a 0x640078275093e) (w 0x3c00e840c801f 0x1c1a98476801f 0x101403a81f10042 0x7c0e583ff064e))) (q (q (w 0x1e007803f080e 0xff4178805900a9 0x17c00384010006 0x103c02683f9003e) (w 0x4425d840c8007 0x103c02680030032 0x113414080448007 0xc00b84050032)) (q (w 0xf42304007881e 0x3402f8077001e 0x142000c0010806 0x15c1fe8461005a) (w 0x1034200804d03de 0x2c0198271013e 0x95400083c7000a 0x3c01f84070032)))) (q (q (w 0x2e1fc8017080a 0x13401880f5030d 0x160078019000a 0xf6c1a9812d0025) (w 0x2e007800b001b 0x3c1e380010019 0x82423b804c8003 0x2c000805f000a)) (q (w 0xc207800f000e 0xcc2064001862e 0x2403740038002 0xf1c00c805d0802) (w 0x3cc24084090006 0x42068025081a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1881794 : (runProg 5 (evenMask 217) (s1881794,get4 s1881794 0) p1881794).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  intro h64 h81 h92 h106 h108 h122 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u17 := (R u81 Z830 81)
  have u21 := Z1042
  have u85 := Z1043
  have u86 := (R u85 (R u81 Z1061 81) 85)
  have u87 := (R u85 (R u81 Z1065 81) 85)
  have u93 := (R u85 (R u81 Z1069 81) 85)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u33 := (R u81 Z3991 81)
  have u97 := (R u81 Z3992 81)
  have u53 := (R u81 Z4007 81)
  have u117 := (R u81 Z4008 81)
  have u63 := (R (R u81 Z4016 81) u127 127)
  have u82 := (R u85 (R u81 (R u65 Z862 65) 81) 85)
  have u83 := (R u85 (R u81 (R u65 Z868 65) 81) 85)
  have u89 := (R u85 (R u81 (R u65 Z873 65) 81) 85)
  have u113 := (R u85 (R u81 (R u65 Z875 65) 81) 85)
  have good : Claims4 f s1881794 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u106 Z2366 106),(R u81 Z3994 81),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z778,Z2691,Z778,Z778⟩,⟨(R (R (R Z1391 u83 83) u89 89) u92 92),(R u57 Z3124 57),(R (R (R Z1391 u83 83) u89 89) u92 92),(R (R (R Z1391 u83 83) u89 89) u92 92)⟩,⟨(R u101 Z1889 101),Z3656,(R u101 Z1889 101),(R u101 Z1889 101)⟩⟩,⟨⟨Z161,Z2426,Z4042,Z161⟩,⟨Z903,Z2888,Z903,Z903⟩,⟨Z1507,(R u64 (R u63 Z3270 63) 64),Z1507,Z1507⟩,⟨(R u101 Z1998 101),Z3789,(R u101 Z1998 101),(R u101 Z1998 101)⟩⟩,⟨⟨Z515,(R (R (R Z2592 u82 82) u113 113) u122 122),Z4131,Z515⟩,⟨(R u21 Z1080 21),(R u57 Z2929 57),(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),Z3339,(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨(R u121 Z2102 121),(R u81 Z3899 81),(R u121 Z2102 121),(R u121 Z2102 121)⟩⟩,⟨⟨Z588,Z2655,Z588,Z588⟩,⟨(R u57 Z1251 57),(R u63 (R u57 Z3012 57) 63),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z1770,Z3521,Z1770,Z1770⟩,⟨(R Z2220 u108 108),Z3946,(R Z2220 u108 108),(R Z2220 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u106 Z2372 106),(R u81 Z4004 81),(R u1 Z44 1)⟩,⟨Z790,Z2790,Z790,Z790⟩,⟨Z1400,(R (R Z3205 u122 122) u128 128),Z1400,Z1400⟩,⟨(R u37 Z1911 37),Z3716,(R u37 Z1911 37),(R u37 Z1911 37)⟩⟩,⟨⟨(R Z323 u5 5),(R Z2483 u108 108),Z4057,(R Z323 u5 5)⟩,⟨Z956,(R Z2909 u128 128),Z956,Z956⟩,⟨Z1519,(R u64 (R u63 Z3274 63) 64),Z1519,Z1519⟩,⟨Z2042,Z3830,Z2042,Z2042⟩⟩,⟨⟨Z520,Z2618,Z4150,Z520⟩,⟨(R u21 Z1133 21),(R (R u121 (R (R Z2945 u89 89) u113 113) 121) u122 122),(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨(R (R Z1655 u92 92) u128 128),Z3433,(R (R Z1655 u92 92) u128 128),(R (R Z1655 u92 92) u128 128)⟩,⟨(R (R u106 Z2168 106) u122 122),Z3922,(R (R u106 Z2168 106) u122 122),(R (R u106 Z2168 106) u122 122)⟩⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z2662,(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨Z1311,(R u121 Z3027 121),Z1311,Z1311⟩,⟨Z1799,Z3564,Z1799,Z1799⟩,⟨Z2230,Z3957,Z2230,Z2230⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z2389,Z4018,(R u1 Z103 1)⟩,⟨Z812,(R (R Z2804 u86 86) u117 117),Z812,Z812⟩,⟨Z1408,(R u64 (R u63 Z3220 63) 64),Z1408,Z1408⟩,⟨(R u101 Z1936 101),Z3763,(R u101 Z1936 101),(R u101 Z1936 101)⟩⟩,⟨⟨Z471,(R (R Z2487 u108 108) u128 128),Z4069,Z471⟩,⟨Z1013,(R u57 Z2917 57),Z1013,Z1013⟩,⟨(R (R Z1550 u86 86) u93 93),Z3319,(R (R Z1550 u86 86) u93 93),(R (R Z1550 u86 86) u93 93)⟩,⟨Z2052,Z3859,Z2052,Z2052⟩⟩,⟨⟨Z532,(R (R Z2643 u83 83) u113 113),Z532,Z532⟩,⟨Z1182,(R u57 Z2953 57),Z1182,Z1182⟩,⟨Z1712,Z3465,Z1712,Z1712⟩,⟨Z2192,Z3932,Z2192,Z2192⟩⟩,⟨⟨Z621,Z2679,Z621,Z621⟩,⟨(R (R (R (R Z1338 u82 82) u89 89) u92 92) u122 122),(R u121 Z3041 121),(R (R (R (R Z1338 u82 82) u89 89) u92 92) u122 122),(R (R (R (R Z1338 u82 82) u89 89) u92 92) u122 122)⟩,⟨Z1818,Z3574,Z1818,Z1818⟩,⟨Z2241,Z3969,Z2241,Z2241⟩⟩⟩,⟨⟨⟨Z153,Z2413,Z4026,Z153⟩,⟨Z822,(R Z2829 u53 53),Z822,Z822⟩,⟨Z1414,(R u64 (R u63 Z3266 63) 64),Z1414,Z1414⟩,⟨(R u101 Z1985 101),Z3782,(R u101 Z1985 101),(R u101 Z1985 101)⟩⟩,⟨⟨(R u106 Z501 106),Z2567,Z4075,(R u106 Z501 106)⟩,⟨(R (R Z1038 u82 82) u83 83),(R u57 Z2924 57),(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,⟨(R u63 Z1566 63),Z3327,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u57 Z2080 57),Z3868,(R u57 Z2080 57),(R u57 Z2080 57)⟩⟩,⟨⟨Z557,Z2649,Z557,Z557⟩,⟨Z1228,(R u57 Z3002 57),Z1228,Z1228⟩,⟨(R u106 Z1749 106),Z3512,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2213,Z3940,Z2213,Z2213⟩⟩,⟨⟨Z698,Z2686,Z698,Z698⟩,⟨Z1364,(R (R (R Z3100 u92 92) u122 122) u128 128),Z1364,Z1364⟩,⟨Z1843,Z3635,Z1843,Z1843⟩,⟨Z2333,(R u81 Z3982 81),Z2333,Z2333⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u106 Z2367 106),(R u81 Z3998 81),(R u1 Z37 1)⟩,⟨Z781,Z2692,Z781,Z781⟩,⟨Z1396,(R u121 Z3137 121),Z1396,Z1396⟩,⟨(R u101 Z1891 101),Z3658,(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩,⟨⟨Z184,Z2435,Z4046,Z184⟩,⟨Z941,Z2898,Z941,Z941⟩,⟨Z1512,(R u64 (R u63 Z3271 63) 64),Z1512,Z1512⟩,⟨Z2011,Z3791,Z2011,Z2011⟩⟩,⟨⟨Z516,Z2594,Z4137,Z516⟩,⟨(R u21 Z1085 21),(R u121 Z2935 121),(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨Z1606,Z3341,Z1606,Z1606⟩,⟨(R (R (R u106 Z2164 106) u108 108) u122 122),Z3918,(R (R (R u106 Z2164 106) u108 108) u122 122),(R (R (R u106 Z2164 106) u108 108) u122 122)⟩⟩,⟨⟨Z589,Z2656,Z589,Z589⟩,⟨Z1288,(R u57 Z3013 57),Z1288,Z1288⟩,⟨Z1773,Z3524,Z1773,Z1773⟩,⟨(R Z2221 u108 108),Z3949,(R Z2221 u108 108),(R Z2221 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u106 Z2374 106),(R u81 Z4010 81),(R u1 Z92 1)⟩,⟨Z796,Z2793,Z796,Z796⟩,⟨Z1402,(R (R Z3206 u122 122) u128 128),Z1402,Z1402⟩,⟨(R u101 Z1932 101),Z3721,(R u101 Z1932 101),(R u101 Z1932 101)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z2484 u108 108) u128 128),Z4058,(R u1 Z408 1)⟩,⟨(R Z959 u17 17),(R Z2910 u128 128),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨Z1539,(R u64 Z3276 64),Z1539,Z1539⟩,⟨Z2045,Z3841,Z2045,Z2045⟩⟩,⟨⟨Z522,Z2619,Z522,Z522⟩,⟨(R u21 Z1140 21),(R u57 Z2947 57),(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨(R Z1656 u128 128),Z3436,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2170,Z3924,Z2170,Z2170⟩⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z2663,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨Z1312,(R u121 Z3028 121),Z1312,Z1312⟩,⟨Z1808,Z3569,Z1808,Z1808⟩,⟨Z2232,(R u81 Z3962 81),Z2232,Z2232⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u63 Z2392 63),Z4019,(R u1 Z104 1)⟩,⟨Z813,(R u63 Z2811 63),Z813,Z813⟩,⟨Z1409,(R u63 Z3231 63),Z1409,Z1409⟩,⟨(R u101 Z1937 101),Z3764,(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩,⟨⟨Z473,(R u57 Z2490 57),Z4070,Z473⟩,⟨Z1015,(R u57 Z2918 57),Z1015,Z1015⟩,⟨(R (R Z1551 u86 86) u93 93),Z3321,(R (R Z1551 u86 86) u93 93),(R (R Z1551 u86 86) u93 93)⟩,⟨Z2054,Z3863,Z2054,Z2054⟩⟩,⟨⟨Z544,(R (R Z2644 u83 83) u113 113),Z544,Z544⟩,⟨Z1206,(R u57 Z2955 57),Z1206,Z1206⟩,⟨Z1724,Z3505,Z1724,Z1724⟩,⟨Z2193,Z3933,Z2193,Z2193⟩⟩,⟨⟨(R (R (R Z665 u69 69) u73 73) u93 93),Z2681,(R (R (R Z665 u69 69) u73 73) u93 93),(R (R (R Z665 u69 69) u73 73) u93 93)⟩,⟨Z1341,Z3052,Z1341,Z1341⟩,⟨Z1822,Z3577,Z1822,Z1822⟩,⟨Z2242,Z3971,Z2242,Z2242⟩⟩⟩,⟨⟨⟨Z155,Z2415,Z4027,Z155⟩,⟨Z823,Z2838,Z823,Z823⟩,⟨(R u21 Z1449 21),(R u64 (R u63 Z3267 63) 64),(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u101 Z1986 101),Z3783,(R u101 Z1986 101),(R u101 Z1986 101)⟩⟩,⟨⟨(R u106 Z504 106),Z2579,Z4106,(R u106 Z504 106)⟩,⟨(R (R (R Z1039 u82 82) u83 83) u92 92),(R u57 Z2926 57),(R (R (R Z1039 u82 82) u83 83) u92 92),(R (R (R Z1039 u82 82) u83 83) u92 92)⟩,⟨(R u63 Z1571 63),Z3328,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u57 Z2083 57),Z3875,(R u57 Z2083 57),(R u57 Z2083 57)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z2650,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u57 Z1239 57),(R u57 Z3003 57),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u106 Z1752 106),Z3515,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R Z2217 u108 108),(R u81 Z3942 81),(R Z2217 u108 108),(R Z2217 u108 108)⟩⟩,⟨⟨Z747,Z2687,Z747,Z747⟩,⟨Z1365,(R (R (R (R Z3101 u92 92) u108 108) u122 122) u128 128),Z1365,Z1365⟩,⟨Z1844,Z3639,Z1844,Z1844⟩,⟨(R u106 Z2356 106),(R u81 Z3984 81),(R u106 Z2356 106),(R u106 Z2356 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R u106 Z2368 106),(R u81 Z4000 81),(R u1 Z39 1)⟩,⟨Z784,Z2693,Z784,Z784⟩,⟨Z1397,(R (R (R Z3155 u93 93) u117 117) u127 127),Z1397,Z1397⟩,⟨(R u101 Z1895 101),Z3665,(R u101 Z1895 101),(R u101 Z1895 101)⟩⟩,⟨⟨Z187,Z2457,Z4050,Z187⟩,⟨Z944,Z2901,Z944,Z944⟩,⟨Z1517,(R u64 (R u63 Z3272 63) 64),Z1517,Z1517⟩,⟨Z2029,Z3792,Z2029,Z2029⟩⟩,⟨⟨Z518,Z2615,Z4141,Z518⟩,⟨(R u21 Z1130 21),(R u121 Z2937 121),(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨Z1646,Z3384,Z1646,Z1646⟩,⟨(R (R (R u106 Z2166 106) u108 108) u122 122),Z3919,(R (R (R u106 Z2166 106) u108 108) u122 122),(R (R (R u106 Z2166 106) u108 108) u122 122)⟩⟩,⟨⟨Z590,Z2657,Z590,Z590⟩,⟨Z1309,(R u57 Z3014 57),Z1309,Z1309⟩,⟨Z1774,Z3545,Z1774,Z1774⟩,⟨Z2228,Z3953,Z2228,Z2228⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z2382,(R u81 Z4012 81),(R u1 Z101 1)⟩,⟨Z807,Z2796,Z807,Z807⟩,⟨Z1403,(R (R Z3207 u122 122) u128 128),Z1403,Z1403⟩,⟨(R u101 Z1933 101),Z3722,(R u101 Z1933 101),(R u101 Z1933 101)⟩⟩,⟨⟨Z459,(R Z2485 u128 128),Z4061,Z459⟩,⟨Z989,(R Z2911 u128 128),Z989,Z989⟩,⟨Z1542,(R u64 Z3279 64),Z1542,Z1542⟩,⟨Z2048,Z3854,Z2048,Z2048⟩⟩,⟨⟨Z528,(R Z2641 u113 113),Z528,Z528⟩,⟨(R u21 Z1144 21),(R u57 Z2948 57),(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨(R (R Z1657 u92 92) u128 128),Z3437,(R (R Z1657 u92 92) u128 128),(R (R Z1657 u92 92) u128 128)⟩,⟨Z2179,Z3925,Z2179,Z2179⟩⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z2665,(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,⟨Z1314,(R u121 Z3029 121),Z1314,Z1314⟩,⟨(R (R Z1813 u67 67) u97 97),Z3570,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨Z2233,Z3963,Z2233,Z2233⟩⟩⟩,⟨⟨⟨Z141,(R u63 Z2401 63),Z4022,Z141⟩,⟨Z815,(R u63 Z2823 63),Z815,Z815⟩,⟨Z1410,(R u63 Z3237 63),Z1410,Z1410⟩,⟨(R u37 Z1970 37),Z3775,(R u37 Z1970 37),(R u37 Z1970 37)⟩⟩,⟨⟨Z476,Z2563,Z4071,Z476⟩,⟨Z1034,(R u57 Z2921 57),Z1034,Z1034⟩,⟨Z1553,Z3322,Z1553,Z1553⟩,⟨Z2057,Z3864,Z2057,Z2057⟩⟩,⟨⟨Z545,Z2647,Z545,Z545⟩,⟨Z1225,Z2999,Z1225,Z1225⟩,⟨Z1728,Z3508,Z1728,Z1728⟩,⟨Z2194,Z3936,Z2194,Z2194⟩⟩,⟨⟨(R (R (R Z669 u69 69) u73 73) u93 93),Z2684,(R (R (R Z669 u69 69) u73 73) u93 93),(R (R (R Z669 u69 69) u73 73) u93 93)⟩,⟨Z1362,Z3076,Z1362,Z1362⟩,⟨Z1833,Z3578,Z1833,Z1833⟩,⟨(R u101 Z2304 101),Z3973,(R u101 Z2304 101),(R u101 Z2304 101)⟩⟩⟩,⟨⟨⟨Z158,Z2417,Z4030,Z158⟩,⟨Z894,(R (R (R Z2858 u87 87) u117 117) u127 127),Z894,Z894⟩,⟨Z1500,(R u64 (R u63 Z3268 63) 64),Z1500,Z1500⟩,⟨(R u101 Z1995 101),Z3784,(R u101 Z1995 101),(R u101 Z1995 101)⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),(R (R (R Z2589 u82 82) u113 113) u122 122),Z4107,(R (R Z506 u66 66) u73 73)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u57 Z2927 57),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u63 Z1572 63),Z3335,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R u121 (R u106 Z2093 106) 121),Z3881,(R u121 (R u106 Z2093 106) 121),(R u121 (R u106 Z2093 106) 121)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z2651,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u57 Z1242 57),(R u63 (R u57 Z3010 57) 63),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z1755 106),Z3517,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R Z2218 u108 108),Z3943,(R Z2218 u108 108),(R Z2218 u108 108)⟩⟩,⟨⟨Z749,Z2688,Z749,Z749⟩,⟨Z1366,(R (R (R Z3102 u92 92) u108 108) u122 122),Z1366,Z1366⟩,⟨Z1854,Z3641,Z1854,Z1854⟩,⟨Z2358,(R u81 Z3986 81),Z2358,Z2358⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z2369,(R u81 Z4002 81),(R u1 Z43 1)⟩,⟨Z789,Z2753,Z789,Z789⟩,⟨Z1398,Z3158,Z1398,Z1398⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3670,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩⟩,⟨⟨(R (R Z189 u66 66) u67 67),(R (R Z2482 u108 108) u128 128),Z4053,(R (R Z189 u66 66) u67 67)⟩,⟨Z945,(R Z2906 u128 128),Z945,Z945⟩,⟨Z1518,(R u64 (R u63 Z3273 63) 64),Z1518,Z1518⟩,⟨Z2030,Z3820,Z2030,Z2030⟩⟩,⟨⟨Z519,Z2616,Z4144,Z519⟩,⟨(R u21 Z1131 21),(R u121 Z2940 121),(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨(R (R Z1654 u92 92) u128 128),Z3432,(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,⟨(R (R (R u106 Z2167 106) u108 108) u122 122),(R u81 Z3921 81),(R (R (R u106 Z2167 106) u108 108) u122 122),(R (R (R u106 Z2167 106) u108 108) u122 122)⟩⟩,⟨⟨Z591,Z2661,Z591,Z591⟩,⟨Z1310,(R u57 Z3015 57),Z1310,Z1310⟩,⟨Z1796,Z3563,Z1796,Z1796⟩,⟨Z2229,Z3954,Z2229,Z2229⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u63 Z2388 63),(R u81 Z4014 81),(R u1 Z102 1)⟩,⟨Z809,(R (R Z2802 u86 86) u117 117),Z809,Z809⟩,⟨Z1404,(R (R Z3210 u122 122) u128 128),Z1404,Z1404⟩,⟨(R u101 Z1934 101),Z3756,(R u101 Z1934 101),(R u101 Z1934 101)⟩⟩,⟨⟨Z462,(R (R Z2486 u108 108) u128 128),Z4067,Z462⟩,⟨Z1011,(R u57 Z2914 57),Z1011,Z1011⟩,⟨Z1545,(R u64 Z3280 64),Z1545,Z1545⟩,⟨Z2051,Z3858,Z2051,Z2051⟩⟩,⟨⟨Z531,(R (R Z2642 u83 83) u113 113),Z531,Z531⟩,⟨(R u21 Z1145 21),(R u57 Z2950 57),(R u21 Z1145 21),(R u21 Z1145 21)⟩,⟨(R (R Z1658 u92 92) u128 128),Z3439,(R (R Z1658 u92 92) u128 128),(R (R Z1658 u92 92) u128 128)⟩,⟨Z2191,Z3928,Z2191,Z2191⟩⟩,⟨⟨Z619,Z2678,Z619,Z619⟩,⟨(R (R (R (R Z1336 u82 82) u89 89) u92 92) u122 122),(R u121 Z3039 121),(R (R (R (R Z1336 u82 82) u89 89) u92 92) u122 122),(R (R (R (R Z1336 u82 82) u89 89) u92 92) u122 122)⟩,⟨(R (R Z1814 u67 67) u97 97),Z3572,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨Z2240,Z3965,Z2240,Z2240⟩⟩⟩,⟨⟨⟨Z149,Z2409,Z4024,Z149⟩,⟨Z819,(R u63 Z2824 63),Z819,Z819⟩,⟨Z1411,(R u64 (R u63 Z3265 63) 64),Z1411,Z1411⟩,⟨(R u37 Z1971 37),Z3776,(R u37 Z1971 37),(R u37 Z1971 37)⟩⟩,⟨⟨(R u106 Z498 106),Z2565,Z4072,(R u106 Z498 106)⟩,⟨(R (R (R Z1037 u82 82) u83 83) u92 92),(R u57 Z2922 57),(R (R (R Z1037 u82 82) u83 83) u92 92),(R (R (R Z1037 u82 82) u83 83) u92 92)⟩,⟨(R u63 Z1560 63),Z3325,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2060,Z3866,Z2060,Z2060⟩⟩,⟨⟨Z548,Z2648,Z548,Z548⟩,⟨Z1226,(R u57 Z3001 57),Z1226,Z1226⟩,⟨(R (R Z1734 u33 33) u42 42),Z3509,(R (R Z1734 u33 33) u42 42),(R (R Z1734 u33 33) u42 42)⟩,⟨Z2195,Z3937,Z2195,Z2195⟩⟩,⟨⟨Z671,Z2685,Z671,Z671⟩,⟨Z1363,(R (R (R Z3099 u108 108) u122 122) u128 128),Z1363,Z1363⟩,⟨Z1842,Z3579,Z1842,Z1842⟩,⟨Z2325,Z3974,Z2325,Z2325⟩⟩⟩,⟨⟨⟨Z160,Z2421,Z4038,Z160⟩,⟨Z898,Z2859,Z898,Z898⟩,⟨Z1506,(R u64 (R u63 Z3269 63) 64),Z1506,Z1506⟩,⟨(R u101 Z1997 101),Z3786,(R u101 Z1997 101),(R u101 Z1997 101)⟩⟩,⟨⟨Z512,(R (R (R Z2591 u82 82) u113 113) u122 122),Z4110,Z512⟩,⟨(R u21 Z1078 21),(R u57 Z2928 57),(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨Z1585,Z3337,Z1585,Z1585⟩,⟨(R u121 (R u106 Z2096 106) 121),Z3886,(R u121 (R u106 Z2096 106) 121),(R u121 (R u106 Z2096 106) 121)⟩⟩,⟨⟨Z565,Z2654,Z565,Z565⟩,⟨(R u57 Z1245 57),(R u63 (R u57 Z3011 57) 63),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z1761 u66 66) u97 97),Z3519,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R Z2219 u108 108),Z3945,(R Z2219 u108 108),(R Z2219 u108 108)⟩⟩,⟨⟨Z772,Z2690,Z772,Z772⟩,⟨(R (R (R Z1389 u83 83) u89 89) u92 92),(R (R (R (R Z3104 u92 92) u108 108) u122 122) u128 128),(R (R (R Z1389 u83 83) u89 89) u92 92),(R (R (R Z1389 u83 83) u89 89) u92 92)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3653,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53)⟩,⟨(R u106 Z2361 106),(R u81 Z3988 81),(R u106 Z2361 106),(R u106 Z2361 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1881794 ok1881794)
