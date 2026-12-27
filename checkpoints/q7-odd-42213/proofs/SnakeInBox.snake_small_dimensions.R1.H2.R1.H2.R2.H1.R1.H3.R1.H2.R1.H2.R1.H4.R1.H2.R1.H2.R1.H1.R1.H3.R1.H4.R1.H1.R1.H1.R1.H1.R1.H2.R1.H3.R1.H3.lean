import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2713732 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 14227767331) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1925293) (lf 6241755149) (lf 2056371)) (node (node (lf 95118293082253) (lf 116561118134336) (lf 95118293082253) (lf 95118293082253)) (lf 103915996995749) (lf 9076798002144061571222) (lf 2072825)) (node (node (lf 119307280507017) (lf 138553766936676) (lf 119307280507017) (lf 119307280507017)) (lf 139100906021045) (lf 69825364418639) (lf 3490135)) (node (lf 1351843) (lf 125907840311429) (lf 16712016103) (lf 105563317338136))) (node (node (node (lf 11074084997) (lf 17046683683) (lf 11074084997) (lf 11074084997)) (lf 1433647) (lf 14027448463) (lf 16712130791)) (node (node (lf 927837191354310790) (lf 15033172035) (lf 927837191354310790) (lf 927837191354310790)) (lf 135802102669463) (lf 123709622493337) (lf 3252619)) (node (lf 981886983952629915) (lf 69823350956079) (lf 9371954918371161194654) (lf 3211631)) (node (lf 6641602578041397330052) (lf 127007083520135) (lf 9150634525732254580904) (lf 10940022812))) (node (node (node (lf 13355901063) (lf 139649252048936) (lf 13355901063) (lf 13355901063)) (lf 1450033) (lf 14027448465) (lf 16980599003)) (node (node (lf 83418980732527781374738436) (lf 123158724870216) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 136901614297241) (lf 14832853147) (lf 3522857)) (node (lf 1302559) (lf 140200551833775) (lf 1044961022799544484) (lf 3383707)) (node (lf 127005875364007) (lf 114912455614661) (lf 9298226494919463764140) (lf 139648446742556))) (node (node (node (lf 110512261111943) (lf 105565330604086) (lf 110512261111943) (lf 110512261111943)) (lf 11879686289) (lf 1744981) (lf 210015244632158)) (node (node (lf 118207768879239) (lf 125358687682646) (lf 118207768879239) (lf 118207768879239)) (lf 12685107379) (lf 121510733455517) (lf 3522881)) (node (lf 4362330129) (lf 581699) (lf 1908841) (lf 116557896908816)) (node (lf 101716705222823) (lf 745551) (lf 16040960177) (lf 136350046027806)))) (node (node (node (node (lf 1597573) (lf 15033172003) (lf 1597573) (lf 1597573)) (lf 1532067) (lf 15906480325) (lf 1126035161941164210)) (node (node (lf 918828891648401540) (lf 126456722931776) (lf 918828891648401540) (lf 918828891648401540)) (lf 101167217918116) (lf 123709622509781) (lf 2072769)) (node (node (lf 118757524684936) (lf 138553901154406) (lf 118757524684936) (lf 118757524684936)) (lf 139101174472885) (lf 123710025162959) (lf 3277149)) (node (lf 1351717) (lf 8412670172895966150788) (lf 136904835915945) (lf 116558433779736))) (node (node (node (lf 13221798021) (lf 105564391079976) (lf 13221798021) (lf 13221798021)) (lf 7449468967) (lf 16040845519) (lf 17114783959)) (node (node (lf 936828446616682632) (lf 15435874371) (lf 936828446616682632) (lf 936828446616682632)) (lf 9076653869361651925158) (lf 136904298930377) (lf 3449251)) (node (lf 6241361941) (lf 106115691405495) (lf 6510338129) (lf 3482023)) (node (lf 56628003282983) (lf 127008023044231) (lf 1958123) (lf 105563585773596))) (node (node (node (lf 40134925950983) (lf 13087703092) (lf 40134925950983) (lf 40134925950983)) (lf 11215908654132681342992) (lf 123709085556881) (lf 16846119099)) (node (node (lf 47832447000599) (lf 136352864600136) (lf 47832447000599) (lf 47832447000599)) (lf 101716973658265) (lf 14698569883) (lf 3326251)) (node (lf 122608365592731) (lf 9371810785588751548590) (lf 61029808136231) (lf 3539327)) (node (lf 8486322024707362447522) (lf 128107132035269) (lf 17114718439) (lf 98966650126366))) (node (node (node (lf 92919001325701) (lf 116560447045686) (lf 92919001325701) (lf 92919001325701)) (lf 7084346957107568115856) (lf 120960776315090) (lf 17114816703)) (node (node (lf 118209782145171) (lf 138552827412566) (lf 118209782145171) (lf 118209782145171)) (lf 16845889723) (lf 123709890928797) (lf 3293511)) (node (lf 6509797401) (lf 1859779) (lf 66527500755017) (lf 126453501706256)) (node (lf 101716168319113) (lf 1794253) (lf 1941713) (lf 11275624488)))) (node (node (node (node (lf 1335443) (lf 15435874339) (lf 1335443) (lf 1335443)) (lf 90673421238059478307602444) (lf 15906480269) (lf 991285)) (node (node (lf 96217938927759) (lf 138551351017536) (lf 96217938927759) (lf 96217938927759)) (lf 34638307581975) (lf 123709622509769) (lf 16711950529)) (node (node (lf 118759605084296) (lf 16912449643) (lf 118759605084296) (lf 118759605084296)) (lf 139100905971869) (lf 140202699612375) (lf 3490145)) (node (lf 99517413531813) (lf 47833655336967) (lf 15638241449) (lf 126454038577176))) (node (node (node (lf 4765048839) (lf 116559507521576) (lf 4765048839) (lf 4765048839)) (lf 16040468655) (lf 1712209) (lf 16577650871)) (node (node (lf 936845489248239752) (lf 16643981379) (lf 936845489248239752) (lf 936845489248239752)) (lf 9076653868811560468630) (lf 9150593986187843240136) (lf 3383707)) (node (lf 121508719730843) (lf 106115691372703) (lf 15504023779) (lf 3449251)) (node (lf 88859811120685952352403462) (lf 8486466157489704943750) (lf 16980484325) (lf 116558702215196))) (node (node (node (lf 40133852274697) (lf 123157382692916) (lf 40133852274697) (lf 40133852274697)) (lf 106114751783057) (lf 15101206673) (lf 16980599005)) (node (node (lf 84022336846697872777953286) (lf 123159530176596) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 136902151184553) (lf 53332555816989) (lf 3522869)) (node (lf 999903581552459926) (lf 4362592317) (lf 127008828350631) (lf 9663963152)) (node (lf 26940786663433) (lf 128107668906121) (lf 17114718383) (lf 13087522846))) (node (node (node (lf 110511187435657) (lf 126456051843126) (lf 110511187435657) (lf 110511187435657)) (lf 12550856883) (lf 1761367) (lf 17114833145)) (node (node (lf 118209782145159) (lf 15033262176) (lf 118209782145159) (lf 118209782145159)) (lf 1548349) (lf 139103053717661) (lf 3162443)) (node (lf 4362280977) (lf 117111747322053) (lf 66527500738601) (lf 139647641436176)) (node (lf 8560081976655523119240) (lf 1925327) (lf 1712305) (lf 12215148598)))) (node (node (node (node (lf 1409359877) (lf 16643981347) (lf 1409359877) (lf 1409359877)) (lf 11611185293) (lf 7449731143) (lf 827477)) (node (node (lf 113810124955783) (lf 14227767363) (lf 113810124955783) (lf 113810124955783)) (lf 1396149973036613654) (lf 119311441666201) (lf 3187075)) (node (node (lf 120407194837147) (lf 138555109113976) (lf 120407194837147) (lf 120407194837147)) (lf 1564735) (lf 122609976598687) (lf 3457383)) (node (lf 125905424130181) (lf 127007486189767) (lf 16712016073) (lf 138548666662936))) (node (node (node (lf 10134610055) (lf 126455112319016) (lf 10134610055) (lf 10134610055)) (lf 12819226767) (lf 14027448521) (lf 16712130777)) (node (node (lf 12013723795) (lf 17046683715) (lf 12013723795) (lf 12013723795)) (lf 136901614297269) (lf 1558297154291458074) (lf 3326247)) (node (lf 120958896808090) (lf 105015911309471) (lf 128108474179749) (lf 3187075)) (node (lf 100616656707719) (lf 12101424440460528091144) (lf 16980484269) (lf 126454307012636))) (node (node (node (lf 92918464454791) (lf 15772057652) (lf 92918464454791) (lf 92918464454791)) (lf 97318390276241) (lf 14698602707) (lf 16980353213)) (node (node (lf 87421443301511) (lf 136353669906516) (lf 87421443301511) (lf 87421443301511)) (lf 9150449853405433594024) (lf 105181121517887267174711324) (lf 3506487)) (node (lf 4362330141) (lf 12953526449) (lf 8781695141208057757862) (lf 100065222246416)) (node (lf 10920940892388331929608) (lf 8560262138234951729288) (lf 131407143362735) (lf 123155906297886))) (node (node (node (lf 7379454313395251101828) (lf 139650191573046) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1482805) (lf 1540282755446259734) (lf 2089209)) (node (node (lf 7896026205551489900678) (lf 139653010145376) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 68723839311925) (lf 69825498701911) (lf 3342667)) (node (lf 10625612833327407104016) (lf 117111478853765) (lf 15638257893) (lf 10939990040)) (node (lf 10994736881380318609442) (lf 5436448837) (lf 2023635) (lf 1335363))))) (node (node (node (node (node (lf 1106053) (lf 14228414548) (lf 1106053) (lf 1106053)) (lf 1433763) (lf 14027432133) (lf 1859795)) (node (node (lf 112710479126669) (lf 117660629778496) (lf 112710479126669) (lf 112710479126669)) (lf 103916265447589) (lf 9076770979996205891734) (lf 16980582625)) (node (node (lf 119309428007063) (lf 139653278580836) (lf 119309428007063) (lf 119309428007063)) (lf 139100906021021) (lf 69825364418591) (lf 3539287)) (node (lf 1368227) (lf 125908377182341) (lf 15638257865) (lf 10201096216))) (node (node (node (lf 13221568645) (lf 17046986878) (lf 13221568645) (lf 13221568645)) (lf 3288719399) (lf 14966972615) (lf 16712130775)) (node (node (lf 1187857) (lf 15033983072) (lf 1187857) (lf 1187857)) (lf 105015642742935) (lf 136903762026697) (lf 3293443)) (node (lf 981886983818403986) (lf 69823350956063) (lf 9371954918371161129118) (lf 3285391)) (node (lf 8412490009117514285188) (lf 127008023109831) (lf 1925227) (lf 92369446043676))) (node (node (node (lf 13356032135) (lf 100067638165556) (lf 13356032135) (lf 13356032135)) (lf 35737416622121) (lf 123709085556937) (lf 16980598971)) (node (node (lf 1237015) (lf 125357748158536) (lf 1237015) (lf 1237015)) (lf 106115288703145) (lf 14967070931) (lf 3162411)) (node (lf 87421577519247) (lf 140200551833759) (lf 1062975421309026468) (lf 3441023)) (node (lf 127005338427527) (lf 119310502125765) (lf 1957999) (lf 10603487262))) (node (node (node (lf 84122371432581) (lf 12214362166) (lf 84122371432581) (lf 84122371432581)) (lf 12953460905) (lf 121510330785989) (lf 210015244632126)) (node (node (lf 118209782161559) (lf 126458199326806) (lf 118209782161559) (lf 118209782161559)) (lf 12685107355) (lf 139103053766813) (lf 3547567)) (node (lf 6509813777) (lf 1614019) (lf 66527500755045) (lf 117657408552976)) (node (lf 97318121824393) (lf 12175328519692063703106) (lf 1958121) (lf 138549069316126)))) (node (node (node (node (lf 1204359) (lf 15033720928) (lf 1204359) (lf 1204359)) (lf 1925307) (lf 13758931085) (lf 1024121)) (node (node (lf 918828892453707908) (lf 12885778496) (lf 918828892453707908) (lf 918828892453707908)) (lf 103366241173668) (lf 119311441764553) (lf 16980385985)) (node (node (lf 118759605084310) (lf 139653412798566) (lf 118759605084310) (lf 118759605084310)) (lf 139101174472861) (lf 140202833862871) (lf 3318163)) (node (lf 29140078370853) (lf 1630279) (lf 128108608430249) (lf 117657945423896))) (node (node (node (lf 882795696314450053) (lf 11274838056) (lf 882795696314450053) (lf 882795696314450053)) (lf 7449600047) (lf 14966972559) (lf 17114783927)) (node (node (lf 7674638247921714299016) (lf 15436636262) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 9076653869361651925142) (lf 123709622395033) (lf 3482023)) (node (lf 6241624093) (lf 106115691405471) (lf 1585320401457348688) (lf 3252619)) (node (lf 56628540153895) (lf 7896134315035445444742) (lf 1925347) (lf 10469531676))) (node (node (node (lf 22541666164741) (lf 109963242962996) (lf 22541666164741) (lf 22541666164741)) (lf 106114751783081) (lf 14027432081) (lf 9372081034554964132026)) (node (node (lf 47832446984211) (lf 138551887888456) (lf 47832446984211) (lf 47832446984211)) (lf 136901614280873) (lf 9224371956933029675162) (lf 3440941)) (node (lf 122606218043535) (lf 9371810785588751483038) (lf 1612349146718330918) (lf 83572547584016)) (node (lf 8486285992611741450374) (lf 128107668906181) (lf 16040911055) (lf 100066161770526))) (node (node (node (lf 110511187370117) (lf 117659958689846) (lf 110511187370117) (lf 110511187370117)) (lf 12282405043) (lf 118761551708356) (lf 17114718431)) (node (node (lf 100615985488007) (lf 139652339056726) (lf 100615985488007) (lf 100615985488007)) (lf 12550824091) (lf 123709890863261) (lf 3375433)) (node (lf 4362313745) (lf 1613893) (lf 66527500754985) (lf 15771762704)) (node (lf 128104447385737) (lf 1925325) (lf 1941681) (lf 12080021539)))) (node (node (node (node (lf 1597587) (lf 15436374118) (lf 1597587) (lf 1597587)) (lf 11879686309) (lf 8707854109071898083468) (lf 1024101)) (node (node (lf 113810124972175) (lf 139650862661696) (lf 113810124972175) (lf 113810124972175)) (lf 170428463505446) (lf 136904298930391) (lf 1843393)) (node (node (lf 1269787) (lf 16913358972) (lf 1269787) (lf 1269787)) (lf 139100905906333) (lf 122610245099679) (lf 3514795)) (node (lf 125905692598437) (lf 98531217785703672605851654) (lf 136904835899593) (lf 10201423896))) (node (node (node (lf 10134560903) (lf 117659019165736) (lf 10134560903) (lf 10134560903)) (lf 12819226791) (lf 53331750412361) (lf 2039929)) (node (node (lf 1204243) (lf 16644595832) (lf 1204243) (lf 1204243)) (lf 106115288719541) (lf 8265118743802991411352) (lf 3178773)) (node (lf 121508719730829) (lf 140200686117047) (lf 1876069) (lf 3473785)) (node (lf 100617059377319) (lf 1646665) (lf 15906676941) (lf 117658213859356))) (node (node (node (lf 40134926016521) (lf 125356405981236) (lf 40134926016521) (lf 40134926016521)) (lf 12953460911) (lf 14430150867) (lf 16980598973)) (node (node (lf 87421443301523) (lf 125358553464916) (lf 87421443301523) (lf 87421443301523)) (lf 136902151184537) (lf 68725987057741) (lf 3359031)) (node (lf 999903581552459918) (lf 4362592305) (lf 131407143297191) (lf 10939924496)) (node (lf 57727649128487) (lf 8560262142083443769540) (lf 16040714415) (lf 109961766567966))) (node (node (node (lf 110512261177481) (lf 15772074038) (lf 110512261177481) (lf 110512261177481)) (lf 12282388627) (lf 188022797295686) (lf 2089213)) (node (node (lf 6715326495144419672198) (lf 15772418144) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 35738222026781) (lf 139103053652125) (lf 3195211)) (node (lf 6509764625) (lf 125907840344261) (lf 57731139051561) (lf 85772107743256)) (node (lf 8560118005452542083208) (lf 1794243) (lf 1071986469257216176) (lf 12885426211)))) (node (node (node (node (lf 2483200005) (lf 16644333688) (lf 2483200005) (lf 2483200005)) (lf 15906218149) (lf 14027448519) (lf 827445)) (node (node (lf 113811198828687) (lf 14228676692) (lf 113811198828687) (lf 113811198828687)) (lf 1396149973036613654) (lf 136903762043033) (lf 3195139)) (node (node (lf 120407060603027) (lf 139654620758136) (lf 120407060603027) (lf 120407060603027)) (lf 69823350956091) (lf 140202699579551) (lf 3539303)) (node (lf 99517413499013) (lf 113812943986823) (lf 16712016041) (lf 139648178307096))) (node (node (node (lf 11208351879) (lf 15771959336) (lf 11208351879) (lf 11208351879)) (lf 16040583343) (lf 114912858284177) (lf 16711884985)) (node (node (lf 14161207443) (lf 17047249022) (lf 14161207443) (lf 14161207443)) (lf 106115288719513) (lf 14967087323) (lf 3375401)) (node (lf 990895282651873420) (lf 140200551866551) (lf 130307497435301) (lf 3219847)) (node (lf 127005875314855) (lf 12101532526851584983048) (lf 139104127590605) (lf 15771861020))) (node (node (node (lf 110510650499207) (lf 136351522422836) (lf 110510650499207) (lf 110510650499207)) (lf 11879686313) (lf 14430134419) (lf 139104127525053)) (node (node (lf 100615985504407) (lf 138552693194836) (lf 100615985504407) (lf 100615985504407)) (lf 9150449853405433495704) (lf 123709890978005) (lf 3522871)) (node (lf 6509813789) (lf 869299194305118384) (lf 9076843046387410583718) (lf 105562780467216)) (node (lf 10920940892388331913224) (lf 8560262142083443769480) (lf 140203773255855) (lf 125354929586206))) (node (node (node (lf 7379454317793297612932) (lf 12885450816) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1387141674136010772) (lf 1540282755446259734) (lf 17114800353)) (node (node (lf 7896026205551422750854) (lf 126459138850916) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 35738221912093) (lf 53332690001951) (lf 3359063)) (node (lf 1335331) (lf 125907571875973) (lf 136904835916005) (lf 92369177608216)) (node (lf 1433773) (lf 6241787981) (lf 2023603) (lf 1597603))))) (node (node (node (node (node (lf 1204357) (lf 14362001443) (lf 1204357) (lf 1204357)) (lf 1532079) (lf 14832771277) (lf 1859763)) (node (node (lf 95118293049477) (lf 123158187999296) (lf 95118293049477) (lf 95118293049477)) (lf 846777897163571364) (lf 9076798002144061472918) (lf 16980582593)) (node (node (lf 119309428007049) (lf 15772467302) (lf 119309428007049) (lf 119309428007049)) (lf 106115557138605) (lf 123710025195735) (lf 3440987)) (node (lf 1466531) (lf 7822338331541218279556) (lf 15638257833) (lf 13087473688))) (node (node (node (lf 11074117765) (lf 98967321215016) (lf 11074117765) (lf 11074117765)) (lf 4228259887) (lf 16040714439) (lf 16712130743)) (node (node (lf 97316510998665) (lf 15301640259) (lf 97316510998665) (lf 97316510998665)) (lf 135801968320663) (lf 119311307448473) (lf 3326211)) (node (lf 981886983952621714) (lf 69823216705591) (lf 9371954918370892693662) (lf 3309935)) (node (lf 1368103) (lf 118211393151111) (lf 909419) (lf 98966515908636))) (node (node (node (lf 7305658333200028598407) (lf 105565196386356) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 35737416605737) (lf 14027432137) (lf 17114816731)) (node (node (lf 30238650343447) (lf 126457259802696) (lf 30238650343447) (lf 30238650343447)) (lf 106115288703129) (lf 16846151899) (lf 3244331)) (node (lf 122606218076311) (lf 140200551768223) (lf 1062977070777794724) (lf 3473791)) (node (lf 127005875298439) (lf 110514274869385) (lf 69826438291535) (lf 10940039198))) (node (node (node (lf 92918464454789) (lf 13087719478) (lf 92918464454789) (lf 92918464454789)) (lf 11879653521) (lf 121510599237829) (lf 210015244501054)) (node (node (lf 100615985488019) (lf 15772336214) (lf 100615985488019) (lf 100615985488019)) (lf 16845873339) (lf 123709890928845) (lf 3178821)) (node (lf 6510092319) (lf 1630403) (lf 57731273498697) (lf 123154966773776)) (node (lf 128104984289447) (lf 1695949) (lf 1958097) (lf 139648580960286)))) (node (node (node (node (lf 1335431) (lf 15301640227) (lf 1335431) (lf 1335431)) (lf 1053944579064430754) (lf 15906611405) (lf 991333)) (node (node (lf 87420906365063) (lf 15772155968) (lf 87420906365063) (lf 87420906365063)) (lf 103366442524836) (lf 136903762043093) (lf 2040033)) (node (node (lf 972878684850667656) (lf 16643981419) (lf 972878684850667656) (lf 972878684850667656)) (lf 103915996946589) (lf 123710025162911) (lf 3375457)) (node (lf 24741763391493) (lf 47834058006599) (lf 16712016101) (lf 123155503644696))) (node (node (node (lf 1105927) (lf 13087604776) (lf 1105927) (lf 1105927)) (lf 11879702695) (lf 16040714383) (lf 16577781975)) (node (node (lf 936845489248256140) (lf 1925187) (lf 936845489248256140) (lf 936845489248256140)) (lf 9076626847213796245654) (lf 136904298930329) (lf 3514795)) (node (lf 103914386186381) (lf 140200686117051) (lf 15101321437) (lf 3375481)) (node (lf 56628540203047) (lf 8486430125394151096454) (lf 2056427) (lf 13087506460))) (node (node (node (lf 40134925950981) (lf 116560312827956) (lf 40134925950981) (lf 40134925950981)) (lf 97318524493969) (lf 15101206729) (lf 2072701)) (node (node (lf 47832447049751) (lf 139651399532616) (lf 47832447049751) (lf 47832447049751)) (lf 136901614280857) (lf 1810525) (lf 3178801)) (node (lf 855771350710796430) (lf 9371806279240076607646) (lf 1612345848116068390) (lf 85771570872336)) (node (lf 8486322024707295297670) (lf 119310502109321) (lf 16040911023) (lf 105563719991326))) (node (node (node (lf 110512261111941) (lf 123157516910646) (lf 110512261111941) (lf 110512261111941)) (lf 12550840499) (lf 120960574963908) (lf 17114587327)) (node (node (lf 118208171532423) (lf 125359358771296) (lf 118208171532423) (lf 118208171532423)) (lf 16845856923) (lf 139103053717709) (lf 3457353)) (node (lf 6509797393) (lf 55531042054213) (lf 57731273269289) (lf 136349106503696)) (node (lf 6789194545579406164104) (lf 1695939) (lf 1908945) (lf 12080930868)))) (node (node (node (node (lf 873787397950718084) (lf 1925155) (lf 873787397950718084) (lf 873787397950718084)) (lf 12685025453) (lf 1695823) (lf 1024085)) (node (node (lf 113811198713999) (lf 13422362691) (lf 113811198713999) (lf 113811198713999)) (lf 170428463505430) (lf 123709622509721) (lf 1144052860462039232)) (node (node (lf 87421711769747) (lf 17046683755) (lf 87421711769747) (lf 87421711769747)) (lf 9298023808194401697964) (lf 140202699612319) (lf 3359079)) (node (lf 99517145063557) (lf 98531217821735768159698950) (lf 136904835899561) (lf 15771828248))) (node (node (node (lf 11208302727) (lf 123156577386536) (lf 11208302727) (lf 11208302727)) (lf 11745419407) (lf 53331750395977) (lf 25233924200)) (node (node (lf 1543675923) (lf 16912449603) (lf 1543675923) (lf 1543675923)) (lf 101717107974313) (lf 9150593986187843141784) (lf 3211543)) (node (lf 103364630364300) (lf 106115691307167) (lf 130307497681061) (lf 3506553)) (node (lf 96218610196615) (lf 44535120453641) (lf 15906676909) (lf 123155772080156))) (node (node (node (lf 40134926082057) (lf 126455917625396) (lf 40134926082057) (lf 40134926082057)) (lf 11879702673) (lf 14698586323) (lf 16980484317)) (node (node (lf 100615582834835) (lf 126458065109076) (lf 100615582834835) (lf 100615582834835)) (lf 136901614182553) (lf 53332555702301) (lf 3424567)) (node (lf 999903581552427150) (lf 1441187619047702576) (lf 9076870068535266394310) (lf 92368640737296)) (node (lf 10920940892388331929636) (lf 7969930299079227113608) (lf 140203773452495) (lf 116558836432926))) (node (node (node (lf 110512261243017) (lf 136351656640566) (lf 110512261243017) (lf 110512261243017)) (lf 12550824083) (lf 188022797295638) (lf 17114833121)) (node (node (lf 7895918115861830975622) (lf 136354475212896) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 35738221977645) (lf 9298167940976811278492) (lf 3260747)) (node (lf 6510092313) (lf 112713432342661) (lf 66527500509225) (lf 86871619387416)) (node (lf 8560118009301034123400) (lf 1925339) (lf 2056439) (lf 12886237248)))) (node (node (node (node (lf 4630814725) (lf 16912449571) (lf 4630814725) (lf 4630814725)) (lf 12684992653) (lf 14966989007) (lf 696373)) (node (node (lf 783713206245908614) (lf 14362001475) (lf 783713206245908614) (lf 783713206245908614)) (lf 105015777091751) (lf 123709622493385) (lf 3219847)) (node (node (lf 102815008776339) (lf 139654889193596) (lf 102815008776339) (lf 102815008776339)) (lf 35738356211743) (lf 140202699514015) (lf 3342697)) (node (lf 125906229502117) (lf 127008023060679) (lf 15638012073) (lf 86871887822876))) (node (node (node (lf 13355835527) (lf 136350717116456) (lf 13355835527) (lf 13355835527)) (lf 16040452239) (lf 15101206735) (lf 1121531562716496056)) (node (node (lf 14161240211) (lf 116561655005256) (lf 14161240211) (lf 14161240211)) (lf 101717107875993) (lf 14832853203) (lf 3457321)) (node (lf 990895282651873420) (lf 140200551866527) (lf 1062977070778040516) (lf 3375485)) (node (lf 127004935774343) (lf 12101532530700077023240) (lf 139104127590573) (lf 136349911810076))) (node (node (node (lf 92919001325703) (lf 138550545711156) (lf 92919001325703) (lf 92919001325703)) (lf 106114751766673) (lf 14698569875) (lf 1139548160517701820)) (node (node (lf 118208171548823) (lf 139652204838996) (lf 118208171548823) (lf 118208171548823)) (lf 9150449853405299277976) (lf 123709890977949) (lf 3350935)) (node (lf 4362330137) (lf 1597507) (lf 9076870068535266164902) (lf 13087408144)) (node (lf 97318121824421) (lf 8560262142083443753096) (lf 9372022478413690945710) (lf 126454441230366))) (node (node (node (lf 86321394720901) (lf 13087801408) (lf 86321394720901) (lf 86321394720901)) (lf 103916265447603) (lf 9076798002144061571270) (lf 2089185)) (node (node (lf 1253401) (lf 15772450916) (lf 1253401) (lf 1253401)) (lf 106115557187765) (lf 69825498701855) (lf 3424599)) (node (lf 303139) (lf 125908377247941) (lf 128108608659657) (lf 98966247473176)) (node (lf 1417379) (lf 6241755205) (lf 2056419) (lf 13422362659))))) (node (node (node (node (node (lf 1335429) (lf 14362632278) (lf 1335429) (lf 1335429)) (lf 1925295) (lf 14832738501) (lf 1728691)) (node (node (lf 774704907479523460) (lf 125357211287616) (lf 774704907479523460) (lf 774704907479523460)) (lf 103366442524850) (lf 9076798001593970114710) (lf 2072801)) (node (node (lf 101165338640520) (lf 136354877866086) (lf 101165338640520) (lf 101165338640520)) (lf 106115557138589) (lf 123710025195679) (lf 3178845)) (node (lf 1859747) (lf 8412634141899923931268) (lf 136904835915977) (lf 109961363914776))) (node (node (node (lf 13221601413) (lf 100066832859176) (lf 13221601413) (lf 13221601413)) (lf 7449485359) (lf 13893165199) (lf 17114783975)) (node (node (lf 792713258540826760) (lf 15302418532) (lf 792713258540826760) (lf 792713258540826760)) (lf 7010591510958326464662) (lf 136903762026649) (lf 3350935)) (node (lf 1286173) (lf 69823216672799) (lf 1843297) (lf 3342703)) (node (lf 30239724216359) (lf 127007486173319) (lf 1941739) (lf 100066027552796))) (node (node (node (lf 1122313) (lf 12080144436) (lf 1122313) (lf 1122313)) (lf 35737416572945) (lf 114912724066449) (lf 17114816699)) (node (node (lf 47830836387863) (lf 15772221512) (lf 47830836387863) (lf 47830836387863)) (lf 136902151184565) (lf 14967070875) (lf 3309867)) (node (lf 105014032031887) (lf 7084410014100092207262) (lf 1892455) (lf 3506559)) (node (lf 6715398561535624495238) (lf 119310502125705) (lf 13503516619794991923246) (lf 92369580261406))) (node (node (node (lf 110510650499205) (lf 109963377180726) (lf 110510650499205) (lf 110510650499205)) (lf 12953460881) (lf 990910679573217476) (lf 1720444884026638398)) (node (node (lf 118208171532435) (lf 136353804124246) (lf 118208171532435) (lf 118208171532435)) (lf 12819325083) (lf 139103322218709) (lf 3227975)) (node (lf 4362313753) (lf 1728707) (lf 57731273498665) (lf 125353990062096)) (node (lf 97318121808009) (lf 1679555) (lf 1958065) (lf 11274616867)))) (node (node (node (node (lf 1597575) (lf 15302156388) (lf 1597575) (lf 1597575)) (lf 3288703013) (lf 14832738445) (lf 991317)) (node (node (lf 113809185431687) (lf 136352327729216) (lf 113809185431687) (lf 113809185431687)) (lf 1499191) (lf 119311441764505) (lf 2040001)) (node (node (lf 972878684850667656) (lf 16644923512) (lf 972878684850667656) (lf 972878684850667656)) (lf 139100905971885) (lf 123710025097375) (lf 3440993)) (node (lf 55528894308389) (lf 56630687899719) (lf 15638241481) (lf 125354526933016))) (node (node (node (lf 4764917767) (lf 109962437656616) (lf 4764917767) (lf 4764917767)) (lf 12819243183) (lf 8781650092566125265038) (lf 16577781943)) (node (node (lf 936845489248256136) (lf 1925315) (lf 936845489248256136) (lf 936845489248256136)) (lf 9076653869361651826838) (lf 136903761928345) (lf 3547567)) (node (lf 121506572230797) (lf 106115691372719) (lf 1013431976714764496) (lf 3424633)) (node (lf 88859811084653856798556166) (lf 8486466154191170060422) (lf 1941613) (lf 109961632350236))) (node (node (node (lf 22541666230281) (lf 117659824472116) (lf 22541666230281) (lf 22541666230281)) (lf 11879702697) (lf 14027399313) (lf 1711436585126035516)) (node (node (lf 47832446984199) (lf 117661971955796) (lf 47832446984199) (lf 47832446984199)) (lf 106115288604825) (lf 68725987057755) (lf 3375413)) (node (lf 999886538786652302) (lf 1581121) (lf 128108608413863) (lf 86871082516496)) (node (lf 1384489) (lf 128106595131529) (lf 17114718415) (lf 10603749406))) (node (node (node (lf 92919001391241) (lf 125356540198966) (lf 92919001391241) (lf 92919001391241)) (lf 12148170899) (lf 120960776315076) (lf 9408965512754617893054)) (node (node (lf 118209782210711) (lf 126458870415456) (lf 118209782210711) (lf 118209782210711)) (lf 9224227824150620029082) (lf 121510330736797) (lf 3490121)) (node (lf 6510092317) (lf 97926681115943859833552900) (lf 66527500738633) (lf 138548129792016)) (node (lf 8560118009301034123428) (lf 1794255) (lf 1908913) (lf 12214255651)))) (node (node (node (node (lf 1089541) (lf 1925283) (lf 1089541) (lf 1089541)) (lf 12684992677) (lf 5436465223) (lf 1024053)) (node (node (lf 96217938911367) (lf 13423370312) (lf 96217938911367) (lf 96217938911367)) (lf 170427993604118) (lf 136903762043081) (lf 3162371)) (node (node (lf 102815008792731) (lf 17047576702) (lf 102815008792731) (lf 102815008792731)) (lf 9298023808194401632412) (lf 140202699579599) (lf 3424615)) (node (lf 125906229469349) (lf 118211393167559) (lf 128108474212521) (lf 136349643374616))) (node (node (node (lf 13355786375) (lf 125355600674856) (lf 13355786375) (lf 13355786375)) (lf 16040452263) (lf 53331750363153) (lf 16712130793)) (node (node (lf 10403111059) (lf 16913031292) (lf 10403111059) (lf 10403111059)) (lf 101717107974297) (lf 1794139) (lf 3244321)) (node (lf 120956816408716) (lf 140200686117039) (lf 125909316706469) (lf 3539321)) (node (lf 127005338443943) (lf 12101532530700077023300) (lf 16980484301) (lf 125354795368476))) (node (node (node (lf 84122371432583) (lf 12080472116) (lf 84122371432583) (lf 84122371432583)) (lf 106114751766697) (lf 14295916691) (lf 16980484285)) (node (node (lf 118207768879251) (lf 15772319828) (lf 118207768879251) (lf 118207768879251)) (lf 7084382990303170461848) (lf 105180088500219139439820828) (lf 3473719)) (node (lf 2080612377) (lf 12953559225) (lf 9076870068535266394278) (lf 98965710602256)) (node (lf 10920940888539839889416) (lf 8560226109437932765320) (lf 140203773452463) (lf 117658348077086))) (node (node (node (lf 6198790635083801870468) (lf 138550679928886) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 6863008549520194945170) (lf 188022327394326) (lf 17114833089)) (node (node (lf 7896026205551489900690) (lf 138553498501216) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 35738221977629) (lf 1826911) (lf 3293515)) (node (lf 6510092305) (lf 125908377215173) (lf 13282196222757368004648) (lf 10200834072)) (node (lf 8560118009301034107016) (lf 1053962173398220994) (lf 2023651) (lf 1597475)))) (node (node (node (node (lf 9463472261) (lf 16912769148) (lf 9463472261) (lf 9463472261)) (lf 15906349229) (lf 16040730831) (lf 17114800375)) (node (node (lf 927837190414786694) (lf 14362894422) (lf 927837190414786694) (lf 927837190414786694)) (lf 101717107859607) (lf 136904298930389) (lf 3227907)) (node (lf 120407194820755) (lf 69823350956087) (lf 9371954918371161194702) (lf 3162479)) (node (lf 125906229436549) (lf 118210990497927) (lf 136904835670185) (lf 10469269532))) (node (node (node (lf 11208417415) (lf 138549740404776) (lf 11208417415) (lf 11208417415)) (lf 8781505959783715618958) (lf 123709085573265) (lf 17114833147)) (node (node (lf 945853788618670227) (lf 117661166649416) (lf 945853788618670227) (lf 945853788618670227)) (lf 136901614297257) (lf 16846135515) (lf 3506473)) (node (lf 120958896808076) (lf 105015642808479) (lf 1062977070778040484) (lf 3359103)) (node (lf 100617059360903) (lf 12101532530700077006856) (lf 130307497500845) (lf 138548935098396))) (node (node (node (lf 110511187370119) (lf 139650057355316) (lf 110511187370119) (lf 110511187370119)) (lf 12953460909) (lf 8043744303020015894674) (lf 2089087)) (node (node (lf 100615582834823) (lf 123159664394326) (lf 100615582834823) (lf 100615582834823)) (lf 12819341499) (lf 139103053766869) (lf 3440961)) (node (lf 6509813785) (lf 565315) (lf 9076870067985174806694) (lf 109960827043856)) (node (lf 92919941079177) (lf 647245) (lf 1958125) (lf 15771877406))) (node (node (node (lf 112709673787525) (lf 109964048269376) (lf 112709673787525) (lf 112709673787525)) (lf 101716973740197) (lf 8191327264458147414166) (lf 2089153)) (node (node (lf 101715094462601) (lf 136354743648356) (lf 101715094462601) (lf 101715094462601)) (lf 103916399665309) (lf 69825364451415) (lf 3473751)) (node (lf 319523) (lf 117111747289221) (lf 128108608659625) (lf 100065759117336)) (node (lf 1532077) (lf 7315628109) (lf 2056403) (lf 13423108168))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x5248fc38f08e5 0xaba490c05700c6 0xa32153c2a70bf6 0xaaa157c19b061a) (w 0x654146492384d6 0x249e1938664924b 0xcb619683370419 0xa1a044c40b0111)) (q (w 0x24a61838337858a 0x24ae314851708f9 0x1bac496c7410df5 0x15b41dd8479125f) (w 0x1c642a64931871e 0x11e4355c6ff0d56 0x24ce1c7856d0356 0x249a49ac7410da5))) (q (q (w 0x101c09e492789fa 0x18142ab413d8816 0x1d0c33249378bf6 0x11a249cc6fd0d52) (w 0x33414a493b8bfe 0x24fe3148480927b 0x18b41d6494181ba 0x1cfa4a1c47f0902)) (q (w 0x45409a473f8e82 0x34c06c8014928b 0x252649c8474928f 0x12124a5c0cd0a06) (w 0xe5c23fc47f0bf2 0xde423544858a12 0x21742d88852929b 0xb241628828929f)))) (q (q (q (w 0xcac19a820c92a3 0x21fc251888092a7 0x12bc45e4955911e 0x129446c4957894e) (w 0x1e224abc9571192 0x255c3cb87870946 0xddc0cb854492af 0x12bc25688c092b3)) (q (w 0x23d425588c892b7 0xb3441e495b92b6 0xe7c022495d8592 0x18ac1a182aa92bf) (w 0x258e2d8853c92c3 0x1294440496586ee 0xaf4430496790fe 0xb3c41349699052))) (q (q (w 0x1c4215dc9690576 0xe7424147118e26 0x1dec161878092d3 0xdc4233495192a2) (w 0x209416a885a92d7 0x23f4106495d92ba 0x25b60c08191032e 0x19924b7c39f08fd)) (q (w 0x6f40224971863e 0x34635a80d092e7 0xa1a35ac1910419 0x95c10649758bf6) (w 0x235c19688dc84af 0x188c47549779006 0x189431e49798c3e 0x16a42e8820c92f7))))) (q (q (q (q (w 0x25fe0dc82ac92fb 0x18f24c0c26f050d 0xe7c00a49838b3e 0x7e435386c8930b) (w 0x261e22984688d93 0x25024c4c62b0555 0x13c423449418a36 0x138427783f69317)) (q (w 0x209415e8842931b 0xb2415b8826931f 0x100c1ed498f931e 0x84c106499187b2) (w 0x206c45980149327 0x126425788e69167 0x232424d88be932b 0xe7c2414995932a))) (q (q (w 0xdc4277846e932f 0x266e13980149333 0xa9a4cec311050d 0xcec106499f8366) (w 0x2686303846c8677 0x7ca4c2c3651309 0x1cba4d1c1810306 0x1d0438a472f8e62)) (q (w 0x17e430382ac8e2b 0x269631582ac8e83 0xab2363c6c703f1 0x6ec31783a11336) (w 0x12ec20383f69337 0x1ac437d8474934f 0x38406b80149353 0x1f143e880149357)))) (q (q (q (w 0x37407080d70fa3 0x227c4a387d6935b 0x26724a3c9ad100e 0x98c0fa49af84d6) (w 0x263423449b18b3a 0xf74010828a931b 0x11bc2768405062e 0x115c1fb801506e2)) (q (w 0x18224d9c60708aa 0x541fb826f097e 0x11ac234837906e2 0x26641fb49b39366) (w 0x17ca4dac98d08aa 0x1c408449b78b82 0x26ee038810e9373 0x26341bf84bf09e9))) (q (q (w 0x11a24dec46b08d2 0x24824d3c46b134e 0x81c4d34921822a 0x2706309878e937f) (w 0x39c00a846b0706 0x1dcc4a181590eea 0x1e24229898d137e 0x23724a1c2070f32)) (q (w 0x269c24049bf8cf2 0xb3442649c388a6 0x26f44d549c58f12 0x19e43cd49ab88a6) (w 0x1df415c877e937b 0xb041668842938f 0x185c3cc49c7938e 0x9dc32886089393)))))) (q (q (q (q (q (w 0x114c4e180d708d2 0x272e18f829284ef 0xd6a4e6c68f1101 0x147a4e7c233045a) (w 0x53421189d1898e 0x194423449d382aa 0x1abc38146518c12 0x1502381c6db08f6)) (q (w 0x192430449d586ee 0x276622283dc93af 0x7ec10289b51365 0x1a044e449b3838e) (w 0xb2c15c89b2936b 0x128c31e8183058e 0x26d64da877c9367 0x18841b283991366))) (q (q (w 0x1e542a8854f0086 0x2776340879893b7 0x11ca4efc1650ee9 0x278636c86ad0e02) (w 0x278e18f84f90526 0x1d0c4f2c7310df9 0x250a4f4c47313cf 0x278c3c583a30d02)) (q (w 0x1e040e386790f36 0xb1c16582b9138e 0xd9431e89b504f2 0x6940c186210716) (w 0x276c230854f0086 0x1ac437d84729287 0x1d0c39886d48df7 0x19944f5c2930dab)))) (q (q (q (w 0x27be029874a93db 0x11b24f8c30f0419 0xc044f849f38cb2 0x12e4089815293e3) (w 0x1a7437983e3099e 0xc842e387750e42 0x199433083190646 0x1e0c3c987050e86)) (q (w 0x1bf4239411389f2 0x10d408984b98d52 0x44c269852a8d3b 0xe2c25c84f90e1e) (w 0xe2c34e879909f2 0x108c21384150f0e 0x13e402183650756 0x1a043c087990f16))) (q (q (w 0x250c24685470d1e 0x1ad4144411393b6 0x1a7613582888973 0x11ca089c1131379) (w 0x18543cc46a989f2 0x44c34087890d6b 0x46427184ca8227 0x1c16136820c8de7)) (q (w 0xc0e18183130419 0x5540a782e70691 0x1a9635386a48e1f 0x7da353c26f017d) (w 0xb2c0cb853f0bd6 0xce410b820c8f27 0x9ac4918289050e 0x26f613886089287))))) (q (q (q (q (w 0x1c024edc7110a55 0x27de36c89f58e26 0x27e649289810029 0x27b24fdc2710419) (w 0x190430449fd863e 0x280630e878893ff 0x27b2501c6150f11 0xa4a502c4fd064e)) (q (w 0x1ab638086ad0db2 0x71a380c5b30a79 0x832503c22d03c2 0x27dc14b4a098c8e) (w 0x1bbe38986ee9417 0x7641de86bf8d7e 0x1a8434f80008e27 0x1a8608b81508d3f))) (q (q (w 0x1c9a506c45913ad 0x27ec1554a0f8d92 0xa124fdc1830382 0x1abc3604a1184d6) (w 0x1b6e35786da8d83 0x6dc1064a138526 0x285e3478844942b 0x2842357c6af0da1)) (q (w 0xae434e46d1833a 0x286e34788929433 0x28760c4836b0a81 0x9d632382750c11) (w 0x7e250fc67910bd 0xbf410646c58d8a 0xc3417f820c9443 0x289616589f91447)))) (q (q (q (w 0x289e4468a230f51 0x16b430082e50971 0x28a630c89008973 0x28ae48086711205) (w 0x19e4516c6811239 0x28c608c84ca945f 0x14fa322c6450a2a 0x8403d4a338b62)) (q (w 0x28de10b8286946b 0x4fa376c7290dd9 0xae45084a3980fa 0x28f615c89229477) (w 0xa6251fc5bd0a7d 0x5a43d44a41818a 0x2522c1751487 0x217234bc6990d2e))) (q (q (w 0x1a3c44846998c3a 0x2902524c175148f 0x1a045244a4b864e 0x293e0898615149b) (w 0xa1a528ca0b08ed 0x9ac15c8a539446 0x295e135828694ab 0x287a35ec7290d79)) (q (w 0x16b45044a5993c6 0x296e28a866e9413 0x29560c181c114a9 0x28960c18a25038d) (w 0x283a503c183140d 0x199411585c70636 0xe644d94a0f8cc2 0x153c021862106ca))))))) (q (q (q (q (q (q (w 0x128c31e49b38aa2 0x11b4011801494bb 0xa240fb860704de 0x297e4fc8191042a) (w 0x18240ca84570029 0x13d452f87050512 0xf941f783f1144a 0x12e424684a30756)) (q (w 0x6dc16589f90c7a 0x15442a786210376 0x12e61b281830086 0x1a04382c6790c95) (w 0x10c1b283ab07de 0x297e1c18540944b 0x115c530c015136e 0x9f41418a250c12))) (q (q (w 0x15442a9854f0c42 0x8140fd86810306 0xeac20d83e5045a 0x10c10389b306ca) (w 0x28961378a6084fb 0xeac20d83e50512 0x67c4db4a6186ca 0x115c531c015136f)) (q (w 0xeac20d83e50c12 0x9f4530828106ca 0x7ec103822d1366 0x153c2a985510d02) (w 0x1c1431081830086 0xeac1f782050d02 0x10c10389b306ca 0x18f4163831684fb)))) (q (q (q (w 0xe8c2468453131a 0x153c310836504fa 0x81c10281fb0d02 0x18f41638a4484fb) (w 0x1234229898d0e0b 0x44c2a786210746 0x298a4c6c20706ca 0x2986143828d04de)) (q (w 0x17ca512c27f1449 0x115c2358a638a76 0xa2c4db80150346 0x153c530863b144a) (w 0x12e40c185510aa6 0x8b40fd85270d02 0xeac20d83e504fa 0x81c4d98365131a))) (q (q (w 0xbf4522427d8086 0xeac1f88a55041a 0xa1c10b848d0946 0xae41358a190c7a) (w 0xd9425c827d038e 0x10c0c185270c42 0x9f634081130a9e 0x44a25cc61311a5)) (q (w 0x9f44e6811382ea 0x1b4c14b427d949e 0x185c52346b18d62 0x263608a81388da7) (w 0x2b24d9c617145d 0x1a0436949b784c2 0x28961c1846e8da7 0x17ca527c61b1201))))) (q (q (q (q (w 0x9cc3044a558482 0x45405f4a6588ae 0x115c534c27314cf 0x44c3698a1694d7) (w 0x2964422411384fa 0x285e0ba884484fb 0x278c42783a304ed 0x2114338820510be)) (q (w 0xb4c42e8859038e 0xb044e382cd05aa 0x60c0d284a70c7a 0x10c1b2838b0c42) (w 0x44c07e85510a9e 0x2966340885c84ef 0x2242536c113059a 0x21dc517868f13c6))) (q (q (w 0x117a537c38b034a 0xb94491860901aa 0xa1c10b820d05be 0x29bc13581c11432) (w 0xfbc52c868111d2 0x126c25783ab07e2 0x18840c18a6d0c7a 0x15442a7804306ca)) (q (w 0x2a213bc2770226 0x187413b455180c6 0x29b634088da84ef 0x129c31e427784ee) (w 0x29c6257863c94df 0x9da539c49b0c79 0x153c31082c114de 0x1bc05742778226)))) (q (q (q (w 0x252e193894a94eb 0x42253bc1190271 0x1dbc06e814d1242 0x60c0b281770fc6) (w 0xe2c4f188e906ca 0x8cc0b787bf034a 0x18f416a81c7046a 0x22444f188e90936)) (q (w 0xe2c0c181a50d1e 0x188451788770086 0x9dc34081130a9e 0x9da490c61504ef) (w 0xb545374a798c2e 0x29f6229848094f7 0x270e1b283a31385 0xbae17682eb0c11))) (q (q (w 0x1d0c39886fd0d51 0x1bf611a80a685db 0xc5253fc07d0aa1 0x27dc23b431585c6) (w 0x26ac337429b8536 0x81c11989c3134e 0x114c16082d5038e 0xd94310818314de)) (q (w 0x149c2a9854f0086 0x44c24d82770c9a 0xb3431e49a78746 0x37450287c89357) (w 0x269c4e189c710be 0x216430a884d14de 0x18840d2849b1356 0x9dc08980fd0a9e)))))) (q (q (q (q (q (w 0x9f442749a794f2 0x6944e382cd05a6 0x29e408980fd0716 0x2484426427d934e) (w 0x153c089827d14de 0x28824e1ca790c42 0x85c18b4a05860a 0x29bc49089cc9443)) (q (w 0x44c310854f04fa 0x21a44f189be9243 0x1ec24dfc1a50382 0x26fc5118a7982de) (w 0xeac1f8838b0306 0x233c490804306ca 0x12bc13e8a6f134e 0x18842a789c31356))) (q (q (w 0x8b453049218226 0x9ac00a81c70336 0x27e4146828704de 0x185449049bf8306) (w 0xfc41f2841b137e 0x269c4d584af0756 0x193413e89c30226 0xd94021854f0aa6)) (q (w 0x29d2089c2770c42 0x102429f427784ca 0x1afc1dd427d8a82 0x1afe27487c08a9f) (w 0x44c490c68d11f1 0x26fe229846a934f 0x19924d3c679134d 0x29ba4e1c5030646)))) (q (q (q (w 0x123431e49f985a6 0x28611a80a094c3 0x54a53ac05503b1 0x244057409b8136) (w 0x2a0e39887429503 0x18842bd85310ab5 0x1400180f4950b 0x2a1e2eb820c81eb)) (q (w 0x26fa544c50908f9 0x141423e4a8b8912 0x116c2414a8d88b2 0x1d7a547c63101d2) (w 0x2812548c055009e 0x18f2549c3091226 0x11341ee4a958b26 0x2a6649783ba952f))) (q (q (w 0x18f254dc5310aad 0x8cc0e54a9d8b0e 0x2a7e30387410556 0xa22550c035021d) (w 0x1c5a551c1110042 0x1ca438c4a839506 0x8b406f81ca8e33 0x1ca615482ab0306)) (q (w 0x18f2552c38b0abd 0x2882553c6210af6 0x2886144828705be 0xaa211fc091047d) (w 0xe2c2a64aa98382 0x2ab608b82ee9557 0xaa24f3c9e708e9 0x29f2557c62b0666))))) (q (q (q (q (w 0x841464ab18912 0x2ad608b81389567 0x2ade2ba856b1189 0x182c55cc60f11b5) (w 0x264e11789929577 0xa1255ec0370ab5 0x17242af4abf8c0a 0x2b0e30282889583)) (q (w 0x155a352c6a50001 0x18b42ad4ac58c4e 0xefa563c5310af2 0xd41564ac980a6) (w 0x2b3604881549597 0xd2a567c08d015d 0xd0419d434b85be 0x2b460cf82888677))) (q (q (w 0xab2569c2370551 0x2b5613589230466 0x248a56bc62f1551 0x2b541a54ad98c5e) (w 0x28dc144434b9246 0x2b6e285893e946f 0x3ea56ec5b10a85 0x224256fc0050006)) (q (w 0xb943044ae18d0e 0x1b8637186e095c7 0xcfc153823502a9 0x2b9619d89228dc7) (w 0x1532573c025027d 0x279c4e14ae9871e 0x250c1a549e78a06 0xd2e135828715aa)))) (q (q (q (w 0x248a572c62b15c9 0x68a199c3330c56 0x2bae144846b06ee 0x2bb601a803b014d) (w 0x3de07c800b01ed 0xaa207cc6190f1d 0x1cc438b4aef807e 0x1cc627384688e2f)) (q (w 0x2bc62d983730a79 0x11aa579c5310aa9 0xcc41534af58046 0x2bde06d810a8663) (w 0x2be613580db12c1 0x2bee3f180cd10ed 0x2bf63ee80cd10e1 0x2bfe135826f01f5))) (q (q (w 0x2c0601282190345 0x282044c0270111 0x60458040a18076 0x7260c181c89603) (w 0x1772325c5ad0c95 0xd941d845dd8b52 0xeb61b283ac8763 0x117a1d5c3650755)) (q (w 0xd8c1c4445f86ce 0xe161b183848713 0x12121c3c363070d 0x60c0e344858922) (w 0x7360c181cc838f 0xeba0e5c1830395 0x169c2e043af86ca 0x68e0c081a28b83)))))))) (q (q (q (q (q (q (q (w 0x28f20d0c1810341 0x188c5304a3d8c4a 0xcce159833294c3 0x26fa57cc2b715f1) (w 0x6044c94b03891e 0x6c60bf81b09327 0xdba0d7c17f035d 0xd841ca435f86be)) (q (w 0xe4e1b0839286df 0x289a1cac5a50b8d 0x159457445c78fea 0x27ee31789fa8acb) (w 0x266a513c5f9153d 0x2b544a1499b86ca 0x1a8e35180009287 0x7e2000c69b0001))) (q (q (w 0x1b2c10841f98d86 0x1a6e37883e28423 0xf8a361c6f507c5 0x1be41f146cb8dee) (w 0x1bc639c871e87c7 0x1a6a0fcc73903f1 0x1cec000469b8e72 0x1b9e39586e68003)) (q (w 0x1ba2361c7230d85 0x1c2c35146e98e16 0x1b2e38586ca8d47 0x5235cc6dd0d71) (w 0xfb400a46dd915e 0xd9e1b3801487db 0x521b1c3630029 0xd7400a46f58fee)))) (q (q (q (w 0xd961b2801486bb 0x521b4c3690029 0xfcc00a43e787ce 0x1bde416801487e7) (w 0x5237cc8a70029 0x226c00a470b912e 0x1c8e43e80148e3f 0x52395c8b70029)) (q (w 0x227c00a47399176 0x1fde43280148e77 0x52416c8ab0029 0x228c00a47858f0a) (w 0x2126424801490cb 0x523aec75d0029 0x4c1fb40158f5a 0x1eb63fd83f68027))) (q (q (w 0xfda004c00907ed 0x205c3d6400f801e 0x1b7640b86dc87ef 0xd7237ac17b0de9) (w 0x61c1b4435d8ff2 0x1bde3f486f686d3 0x1c2a37cc80f0df1 0x200c38f470b8ffe)) (q (w 0x1c8e3fa87228e3f 0x1ce2395c81f0e55 0x201c39d47399046 0x1eb63f887f68e77) (w 0x1e123fbc8131059 0x202c43247858ef2 0x205e3f688488ff7 0x523a9c7530eb9))))) (q (q (q (q (w 0x27ec15340158f42 0x1e4e2ca87928ebb 0x1e862ba85711185 0x20b62c7837707b9) (w 0x840d14849889a 0x22ca432c289146e 0x243c004800f0026 0x37c06a836290fb)) (q (w 0x37c06a88b2912f 0x227e18e893c9137 0x6ec451c62f0ab5 0x22ae36d8294914f) (w 0x16d418b48af8e92 0xa34144853f04da 0x22de2c881971586 0xa2245dc3271279))) (q (q (w 0x26224fdc19704de 0x16741ed49898676 0x18344694a9f889a 0xe3c42a4b058c1e) (w 0x6541444b079096 0x2402585c26b1613 0x2c3e3058b0d8c1a 0x11a4588c45706c5)) (q (w 0x18444294b1388de 0x214a58bc60d162b 0x205a58cc84b0ade 0xab258dc0df01aa) (w 0x2bb631880f115da 0x29a58ec48b08d5 0x4fa58fc22f0472 0x832590c28d1602)))) (q (q (q (w 0x152a12ec25d04a2 0x9b45564b238356 0x5fc0be81d4964b 0x144c22c86f2964f) (w 0x39c05f46f38c82 0x2ca608a826f08b6 0x206c487825d0ed9 0x2cb635e87329657)) (q (w 0x21f2597c2b31421 0x102c04545118a22 0x2cce0d5854c9663 0x25aa495c3971255) (w 0x144c43e4b3589da 0x4c3914b378a32 0x1ce259cc009001e 0x2cee48b8009001e))) (q (q (w 0x2cf603e80670161 0x29a567c05b159d 0xaaa59fc08d0102 0x2c040584b418566) (w 0x31606282949687 0x19924b7c0ed12dd 0x9c1c34b458e7e 0x4fc236840b168f)) (q (w 0x2d2e24584689693 0x11fa4cbc0ed132d 0x18a43374b4d8a32 0x2cf456788b2969f) (w 0x2cf6270887c959f 0x2d4607380ed1165 0x2d4e11282270cc5 0x89611282270ccd)))))) (q (q (q (q (q (w 0xa34145826b05b5 0x9240fc86cc96ab 0x926192829283f3 0x1b3613582b3050d) (w 0x2d5e229848b0901 0x1caa11fc33f047d 0x17ca5acc0f101d2 0xc1c3df4b5b8b06)) (q (w 0xc243664b5d8612 0x247428d87e296bf 0x2d8e02a81d696c3 0x2d9615983091421) (w 0x21dc5b3c68910c1 0x22d4344887a96d3 0x2d2e2298b4a96d7 0x19922d2c5a50cc1))) (q (q (w 0x1a24449431b8636 0x19fc48e4b6d8ce6 0x15525b6cb6d1122 0x17242c18b6f873a) (w 0x2dce229846c96e3 0x2d025bac0550779 0x10cc1de4b4184d6 0x2de6014836296ef)) (q (w 0x221a5bdc437077d 0x3c37c4b7d8d12 0x2c3a5bfc0090026 0x18340ba88870d12) (w 0x2e0e2e4866e9703 0x2e16229848b12d1 0x1af635e87330c69 0x1cce31a8b2d03b5)))) (q (q (q (w 0x2a4a596c6ef0e69 0x2de2549c309103e 0x3bc1584b798302 0x2e2627b847e970f) (w 0x2e2259cc88d1671 0x99c3b84b898716 0x11ac20384f49717 0x2e3e203802a971b)) (q (w 0x11040a7812f0159 0x3b4046800f0a32 0x24c22080ac825f 0x2e4e00983649723) (w 0x121a5cac7270729 0x1b1a5cbc66f0546 0x2d525ccc243048a 0x7042ab4b558622))) (q (q (w 0x3c39d4b9b8b9a 0x2e7647280130012 0x19ba5cfc60d11c1 0x184c47f4ba18bfa) (w 0x9bc51b8aea9747 0x186446c4aeb929a 0x2e9e3398918974b 0x2ea627984e310f9)) (q (w 0xa525d5c6430cb9 0x13bc5a44bad926a 0x19fc48d4baf860e 0x2ece18386cc9763) (w 0xe525dac1ab03ad 0x170c3304bb78e4a 0x160c1ce83da9773 0x2ef636a89269777))))) (q (q (q (q (w 0x2ebc59e4a4b9496 0x2cf618384531692 0x11041f6807d0159 0x2ebc270812f0126) (w 0x206c2298b49167a 0x99c5948307121e 0x2b3a097c8ff174a 0x2ca4133812f089e)) (q (w 0x1ef444787e10eda 0x5a40ba815f02e6 0xe1a097cb8111ce 0x2cf6234846b080e) (w 0x11040544b81800a 0x184c46d4ba58126 0x1f8c27e891c975f 0x2f062e6855c977f))) (q (q (w 0x1a045e1c6151201 0x2f1e0078b78978b 0x101c5e4c009070d 0xa525e5c46908d6) (w 0x1b6c38d4bcd863e 0x245c0098b3a8e37 0x2f3e34089009677 0x11aa5e2c6191789)) (q (w 0x2f4e2298bd1891a 0x2f56229848d08d1 0x2f5e28985191671 0x8325ecc4250cdd) (w 0xa1212fc25f04a6 0x234a5edc1850302 0xea42414baf975e 0x24c20d80a897bb)))) (q (q (q (w 0x2ce423e807d0046 0x101c2708bd7070e 0x114c246846b17aa 0x18644404bd78c46) (w 0x221c3e6875b17ae 0x5cc0af8175148a 0x2e4a5ebc12f0d1e 0x4d25c9c397073e)) (q (w 0x2b25efc28b1602 0x184c4814be184aa 0x22425f2ca2f17c7 0x25325f3c8870c26) (w 0x146423e4be988a6 0xdc45c94beb872e 0x11ac5ab8483098e 0x114c13780e7017e))) (q (q (w 0x9b41454b5797d2 0x2fbe02d83da97db 0x11ac1b883f706c5 0x11f4241851301ce) (w 0x2fc62298beb17d2 0x541b284e107ed 0x2ca43dd8b5697e7 0xdc45f94b578022)) (q (w 0x2fa45f8846b17aa 0x125c5ab845317d6 0xc7c5d64b578c46 0x113c03383da97d3) (w 0x155411b81c697d7 0x184c4894bf18ab6 0x171c5f6820c97e7 0xf7404882610052))))))) (q (q (q (q (q (q (w 0x19c03e80a90162 0x22343ad87a9089e 0x113c1ed45c7800e 0x8c1e94bed80b6) (w 0xe241e94bf587b6 0x2fe625f864a97ef 0x1c8a5fdc45b06cd 0x2ca43ad8beb17da)) (q (w 0xe7c2e3836497d7 0x2ca43fa849717d6 0x5a452287cd0b32 0x171e0b9815f02ea) (w 0x188c229899716ad 0x1a3c2e34997892e 0x4fa2e3c12f17ae 0x2440564b578106))) (q (q (w 0xcfc5544bd784aa 0x2fae30988e09553 0x1a044744bfd8b8e 0x171c0978bfd17ff) (w 0x2c04303828a825f 0x2dee0288b7a8b8f 0x2ff6057801f0159 0x2dc2600c1b30551)) (q (w 0x269c2ab4b718c52 0x187c32f8555134f 0x19a4174864a9807 0x30161bb81a28cd3) (w 0x2b4057801f0115 0x301e21383b0803f 0x442604c4230761 0x36437b4c0b80d6)))) (q (q (q (w 0x139c2374c0d81a6 0x304601b83ac981f 0xab255ec0351579 0x6fc1534c139542) (w 0x305e0318110982b 0x18f260cc58d0c79 0x17c1b34c1b8b02 0x120421183ac983b)) (q (w 0x20bc2b48838983f 0x308e34488289843 0x309601485390345 0x442613c58d14dd) (w 0x442614c10b0066 0xde46024c2b8046 0x30b65618540980b 0x30be1448a370345))) (q (q (w 0x11b2618c0810161 0x67429f4c3388aa 0x44c2ab4c358b6a 0x14c429f4c378aaa) (w 0x30ee03181069873 0x15ec61ec5310a79 0x24411680a6987f 0x2b4a621c1c71883)) (q (w 0x114c2414ad38476 0x311e602846e988b 0x2bbc51e4c498946 0x72a577c26b0c4a) (w 0x6941534c4b807e 0x15ec2988c36989b 0x16645304c4f8c42 0x125c1ce83d298a3))))) (q (q (q (q (w 0x3156229846698a7 0x29a54ec4971539 0xddc2334c57804a 0x12746234c59893a) (w 0x316e2448986988f 0x72a623cc470511 0x2a0c3314c5d845a 0x1b4618686d09507)) (q (w 0x11da0a2c145026d 0x14c43044c5f8192 0x1a0430a88b498c3 0x1a40884c639132) (w 0x319e33c88b898cb 0x2de2634c17510f5 0x31ae146828704de 0xc7c49c4c6d88da))) (q (q (w 0x185c4234c6f89f2 0x31ce11e815498e3 0x226263ac6111161 0x31e62508c778c1e) (w 0x22d263dc4a108d1 0x18444234c7d8c16 0x32061bc846e98ff 0x320e45283771129)) (q (w 0x2e0a642c60d1149 0x19cc45c4b838c4e 0x32261cc8554990f 0xb24645c1970519) (w 0x1aa427c8938991b 0x123c4a04c8f86c2 0x123c63b494188a6 0x324e59683ba9923)))) (q (q (q (w 0x68264ac62d0905 0x1d40864c978436 0x326e2ea855e9933 0x2cca4b4c62d12d1) (w 0xb0c1464c9d86c2 0x2cb431a4c9f832e 0x32861bb846a965b 0x2fda651c4f10cb9)) (q (w 0x164452f4bf797ea 0x32161c18c84994b 0x120a653c61b108d 0x1202654c4810846) (w 0xa1a655c623091a 0x1bc0834cad859a 0x32c634088b0995f 0x32ce234840708d5))) (q (q (w 0x17ca5c6cb8d08d1 0x15b464e4cb58b9a 0xc744f0893c993b 0x278634688b0927b) (w 0x11ba65bc3270189 0x1042404cb989ca 0xe9423f4cbb88fa 0x32ea65fc0ed197b)) (q (w 0x32ee3118453091a 0x330631189ab18e1 0x11fc20e8459001d 0x125c1ed89910906) (w 0x330e01a803f0c46 0x120a662c3850a81 0x16fc0d04cc7807e 0x33264b8887a8b7f)))))) (q (q (q (q (q (w 0x3322601c5c91805 0x1aa44fa87470d1e 0x2274633836109f2 0xc7c0d589ec98cf) (w 0x332e1bb853c9993 0x323a666c1ab13c5 0x6ac5284ccf863e 0x334e27c897099a3)) (q (w 0x19e434788b910f6 0x17416781f499ab 0x33663058b6a99af 0x11bc3038659050d) (w 0x2c7266dc4a508d6 0x2cd258ec37708a6 0x22c266ec4530916 0x123c4c54cdf8c1e))) (q (q (w 0x254c1ad4ce188a6 0x339621c83dc99c7 0x14aa673c72d0c69 0x31f44584ce98862) (w 0x25be286896e99d7 0x33b61d481bd158d 0x31f2221c4430a5d 0xddc2374cef8d0e)) (q (w 0x9bc22d80be99e3 0x115c2344cf381ae 0x32f60708cbc99eb 0x150267bc4571941) (w 0xc7c1aa4cf98a62 0x33f61cc83d299f7 0x1c0e06687031175 0x160444a8c9d1151)))) (q (q (q (w 0x33bc4f048bb8b32 0x32762c4863c93c3 0x25a2677c7150a99 0x330c2ad4cff88b6) (w 0x161c1ce862317e2 0x340606182949987 0x2192681c5311985 0x13e448f4d0580ea)) (q (w 0x227406e8a7c9a0f 0x335427b87cf1132 0x22e44b889270c2a 0x1a0433c8637116a) (w 0x20ac45d87190e8a 0x278445088630b36 0x22d4660868f10f6 0x22844318c670d02))) (q (q (w 0x126c633463793c2 0x278445088630c6e 0x112c04180b08c6f 0x22843478c688e8b) (w 0x18de31b878313c2 0x21ee31b8cd91161 0x21ea45dc60b1161 0x21ee4f088a102ea)) (q (w 0xf4a53ec3771879 0x10e42c78c3d86ee 0x5bc5b54c67872e 0x1eac32689e11142) (w 0x1aa464347ab89e2 0xd8431a872d125a 0x14f43018ca098d3 0x17c20e83d4990f))))) (q (q (q (q (w 0x31f2660c0e108fe 0x1eae31b88b10f56 0x31f602e806906b9 0x31da66ac3ad08f9) (w 0x1eae31b88b10f56 0x155a66cc4a519e1 0x18dc6754cf1838e 0x2daa684c67319d7)) (q (w 0x218c68488b9199e 0x27844508ceb0c9a 0x261e247898690c7 0x22624f0c37718a9) (w 0x18dc458860f130e 0x22743d5887b0f06 0xb0431e463790c6 0x218e22c84808f57))) (q (q (w 0x264a43dc2b718fd 0x7d415682a704e2 0x20ac0dd82bd03e6 0x22b42b485751152) (w 0x180c29e49938c6e 0x2cb659683ba96d7 0x6ec63e82730559 0x15a42ba88a91056)) (q (w 0x325c29e4c558c6e 0x211a63ec6030a82 0x31d615b82c118ea 0x2be43e74c978c6e) (w 0x18dc27c84fb1172 0x333e31788a88f9f 0x11ac237865b16d5 0x2264423826b050e)))) (q (q (q (w 0x182c3078611116a 0x22c25b5cc970c6e 0x18dc64b8b6b12f6 0x2dae06f8c1292f7) (w 0x289a609c58d12f5 0x11ac0868741006a 0x183c44c86370ff2 0x22c44bd85910af2)) (q (w 0x9ac56847419826 0xd7431b8611108e 0x1d041aec0df01aa 0x31d460988b10c6e) (w 0xd7431b47418c6e 0x129c631435d8206 0x1d041ae88479162 0x1fe419d875c86bb))) (q (q (w 0x15124bdc637115a 0x31e44504a278b6a 0x1f3e3e78c7e9827 0x14c430589631169) (w 0x86c2a049638af2 0xb042bd8c3f12f6 0xd7431b89631162 0x177c61b49638a62)) (q (w 0x12b42bd8c3f1142 0x14c431b862f0e82 0x323c648889c92f7 0x22c44b188b90e82) (w 0x31544c948b992f6 0xc6445c8c1292c7 0xd743a088ad0eba 0x86c4bd88b10c6e))))))))) (q (q (q (q (q (q (q (q (w 0x21ec298853d0a82 0x15e44bd88b10c6e 0x1d7631882b086bb 0x11ca43dc92d19cd) (w 0x15a41b0887b0f9e 0x128424788a1113a 0x31da3e7c60f1132 0x1d043e78895094a)) (q (w 0x1d04423835d1152 0x1a0430988b486bb 0xd74452860d1162 0x22a40dd882a86bb) (w 0x1d0631b85630ae2 0xab23e7c4e708cd 0x225c08548478376 0xd743fc82890052))) (q (q (w 0x43243dc63704d6 0xfa429148b98046 0x18941608a6e92f7 0x22ec3128c269327) (w 0x22ee31b8613114a 0x15842b48ccf12c5 0xadc63849638c6e 0x227245dc6371176)) (q (w 0x128424788a118d2 0x18dc15b887a913b 0x22ec45a889d18fe 0x21ee45d88b51962) (w 0x20ac302899b0ab5 0x158c2b882ad1152 0xddc1bc88a50e82 0x29bc4588963112a)))) (q (q (q (w 0x15841ae86370ff2 0x158c641474190f6 0x18bc45888a912c6 0xd7431b87410c4a) (w 0x15d4641474190f6 0xaf4458882b0ae2 0x18dc43d87410582 0x321444b474186ba)) (q (w 0xd743fc86370e82 0x22c450c8ca69057 0x2de41c188a51056 0x1d0406f80d5112e) (w 0xd761ae86370ff2 0x164c3d5474198c6 0x14fa3fcc4af0c4a 0x65c144482b8bbe))) (q (q (w 0x2256682810c90f7 0xd7444c874119bd 0x86610c81a086bb 0xac23a0c5b50a7d) (w 0xa1a44cc62b0686 0x65c34e489d856a 0x19c1ea48a5856a 0x24009871e9153)) (q (w 0x2c92458c8d7001e 0x282451188b5867a 0x22ee1308255041a 0x11fc24083a917f5) (w 0x2344b949638c5a 0x9b414249738752 0x92c12b4b25832e 0x6dc12781f484af))))) (q (q (q (q (w 0x304e31782a897f7 0x1552538c62114e1 0x18b41d54c278c4e 0x2e1262ac5570ab2) (w 0x18bc4de4b858c5a 0x318e01481a0937b 0x1ea2634c53d042e 0x8b40f94c718622)) (q (w 0x14c44534c7583ee 0x5dc0b2874e98ef 0x31fe0ba89de98f3 0x320e10683031755) (w 0x2400780130f09 0x115c3534c858f2a 0x32461738122991f 0x325e49a80c90529))) (q (q (w 0x422653c2df0419 0x32440a74cb181b2 0x1d425281109923 0x42c03884b0999f) (w 0x15fc63b4cdf820e 0x25ae272896a98ef 0x1faa675c4f908e9 0x1cfc4e14d058c2e)) (q (w 0x27d43a389c29a13 0x1f9c452880c9a17 0x1bd2686c56b0ac6 0x9ac06f80d515a2) (w 0x344630a88009a1f 0x2022689c21503d9 0x203268ac68d02ea 0x1a0440e8d178c26)))) (q (q (q (w 0x3940ab87c29a33 0xfc68c819f0dea 0x34543f983070f3e 0x12346884d199432) (w 0x9ac68c82869a37 0x67468b4d198572 0xca4502820d050a 0x5ec68c82a9065e)) (q (w 0xae4312826b102a 0x34543f98681103a 0x28145118a209a33 0x2b54340881502f6) (w 0x28f415c862504d6 0xae413582871a32 0x347634787f29a33 0x11aa574c17f15d1))) (q (q (w 0x163468b4d1f894e 0x3486340881d1a2f 0x18946908a6f1a21 0x1ddc340881d0572) (w 0x5fc5b14d119a32 0x16443f34b6382fa 0x15842c787fd16c6 0x25fa68cc7370d82)) (q (w 0x182c40c497f81e2 0x2032691cd111a43 0x5bc3f94d258c1a 0x9ac4ce8b5f0f3e) (w 0x1ddc15b8d23103a 0x18d468c8d24933b 0x15846888819133a 0x348c343881c933b)))))) (q (q (q (q (q (w 0x2c2a4cec99d1012 0x22946924b0b856a 0x348e305881c9a33 0x2062063c0c713cd) (w 0x348a68ccd111a32 0x344440c8d2796be 0x343e6878d249a53 0x1d42695cd111032)) (q (w 0x90412385c3047e 0x1b0438a8b270a96 0x18d43e187370e5a 0x1fcc6958777018e) (w 0x1f9c0bf82a71a52 0x201431588211a32 0x18bc4088d0d0c62 0x2c02695cd111032))) (q (q (w 0x2ac2f983d70a76 0x1ff41c58751089e 0x2d8c2a68247008e 0x1b0438a8b2703ae) (w 0x5fc31a87370e5a 0x1fca696c7e702fa 0x34644ce8d2d1a4e 0x349e68888191a1a)) (q (w 0x1b040eb8047020d 0x1ddc697c6350e6e 0x8d411682a51a4e 0x1f9c0be817f046e) (w 0x343413582891a32 0x344440c862f1022 0x26bc0ac879e854b 0x1fcc3e1860b103a)))) (q (q (q (w 0xa94695832f067e 0x2532152cd111032 0x343c3bb479f894a 0x344440c82a515aa) (w 0x349e22783dc8f87 0x3a437a8ad11a49 0x2b54135880501e2 0x34ae6888819054a)) (q (w 0x70423b838b0ab9 0x24b438a8ae91022 0x2ba62ba8b630d76 0x34b254dc1c11535) (w 0x27ca696c22f0472 0xaa40df86f50176 0x1fcc54d88111a5a 0x20346028b5f15a2))) (q (q (w 0xa1c144881d1002 0x7ec305860f0c1a 0x1f0c6958ae90ffa 0x9ac5698ad50186) (w 0x267468c87e7054a 0x203237acd111032 0x15ac2b888111536 0x9ac1528ad30dea)) (q (w 0x1f9c4ce8d111032 0x2a6c69242a59a32 0x1bd6408862f0b9a 0x348a3e1c6bd16c5) (w 0x27ce306880d0b62 0x170c3a8844f0be6 0x2c9c2a58241048e 0x1cdc39686c10e2a))))) (q (q (q (q (w 0x1ff4574c81902fe 0x267468687c30c6a 0xadc3bb8d190fce 0x206415282b30fe6) (w 0x344440c86f51a22 0x259440042a5933a 0x1bd6305860f103a 0xdcc22d89ff0025)) (q (w 0x16c429f853d16f2 0x14c44ce86f493ff 0x15ac4088571101a 0x34643f385750ffa) (w 0x2ba5b1cd111032 0x34bc40c4d0d88a2 0x2d8c0be817f1a22 0x343c15b8d190fce))) (q (q (w 0x343e6888819056e 0x2024695c6871a45 0x1724410847509f2 0x2ba4408844f0be6) (w 0x26740618d290fe6 0x2c9c120872d125a 0x13c3a887c30ffa 0x1b040eb8d0f0eee)) (q (w 0x5f40bf86350e6e 0x206468c87e716c6 0x13e43304d299a22 0x1cb439f88091a5b) (w 0x17cc2e488210b86 0x75c0278751089e 0x2c9c120817d02fe 0x2ba440887370d82)))) (q (q (q (w 0x1f0c3fe86350fe6 0x343c40c8b630eee 0x34444ce8d190fce 0x2ba668888191a56) (w 0xd6a345c68b1a45 0x1cb439f86650632 0x1cdc3608b270482 0x2d8c68888190c6a)) (q (w 0x28141598d190fce 0x20840bd82a5102a 0x1a2c40484f90666 0x34a457483331042) (w 0x20644f98d111032 0x27cc40c468b9a22 0x27fc34a4ae99a22 0x172c5638491038a))) (q (q (w 0xe742988bbb16e2 0x152c40849ff8c62 0x113c2f985c313fe 0x27fe120881502fe) (w 0x27fc1598a05050d 0x3444135881502f6 0x34945b182a5133a 0x1d44345880515d2)) (q (w 0x1ddc3e1804f0ffa 0x2c9c0eb80471a1e 0x1cdc39686c10e2a 0x20640be817f0c6a) (w 0x2d8c68c87e71a22 0x5f6273898682f7 0x20440cb85b11871 0x15842b78569101a))))))) (q (q (q (q (q (q (w 0x1a2e3038288854b 0xa9615285750fcd 0x28fa3a8ca0b08e9 0x14c437a47c3833a) (w 0x1ff440886f5901a 0x1584152856b0ae2 0x256440048158c6a 0x27cc3f387fd101a)) (q (w 0x158415285630c1e 0x1ff23f3c635102a 0x1584152860d0dea 0x1644b942a58c6a) (w 0x1ff62988b6e8deb 0x20643f382a51021 0x272c49a872d0d02 0x20840bd87ef02fe))) (q (q (w 0xa9634487f30ce6 0x1ddc1638d150fe5 0x1b543314777859a 0x10241c247e7863e) (w 0x188c68b863c8fe7 0x346c152881d0eee 0xa223bbc2a5103a 0x203653788018bf6)) (q (w 0x19e441084f913f9 0x20140bd87ef02fe 0x347434688090eee 0x5fe1648cae82f7) (w 0x2baa3bbc1b71781 0xbf459247ef88ae 0x5ec69048058586 0xeaa0bdc2a5103a)))) (q (q (q (w 0x20262ab82a5884a 0x229a408c37708d9 0x160453748159012 0x5ec68248218c42) (w 0x25ce1c586a892b3 0x20764ac86811039 0x2a023d5c6250f55 0x18bc54d4959849a)) (q (w 0x27ce1388aac933b 0x1fac40e86111031 0x30c23a417b82f6 0x20662c08c028fd7) (w 0xe1240ec0d719fd 0x122439849ff8052 0x11c1df4a0b88a6 0xd761ae87829537))) (q (q (w 0x32aa3c1c2b915dd 0x12444b74ae988a6 0x278624589e092df 0x2072575c4a519ed) (w 0x1274424481d8932 0x2bbe3108c369093 0x2a72554c62f1551 0x18846304a9d8c42)) (q (w 0x25fe318897e964f 0x2fea37ac0ed0de9 0x161c5384b638b0a 0x2dbe2458c6694e3) (w 0x203243dc2c910f5 0x16143bb480d859a 0x1fbe00887ee8eef 0x311a5cbc631172d))))) (q (q (q (q (w 0xfbc2924bbb946e 0x17dc2ae45218a42 0x9bc43d45258ab2 0x15762b38b228ab3) (w 0x30aa43dc4571701 0x15c447d4b23858a 0x158c3b44b818ad6 0x4c5e347678ece)) (q (w 0x2f1e55b8c209783 0x27be54889ef0f0d 0x27fa5fdc1ab052d 0x89c2a54c03880e) (w 0xa429c83869843 0x219402e83669857 0x30de0c086070042 0x2dfa37dc6fb0e59))) (q (q (w 0x2be43f14b7f91fa 0x21743cc8877123a 0x38406b8738988f 0x32ae306890298cf) (w 0x44267fc38f08ed 0xb146324d058942 0x343e587891898cb 0x343c3098b0f11fd)) (q (w 0x182c4874d118612 0xa3268bc9131a2b 0x129c65281951a22 0xb140ca8ac318ca) (w 0x329627a846c98cb 0x34461f383f306c6 0x23aa68cc38708d9 0x1f9268dc4fd09f6)))) (q (q (q (w 0x346e68d87d709f2 0xc2468ecba31231 0x348618484a7161e 0x92c12b8d151525) (w 0x181c688803f03da 0x15640cb8289030a 0x319416281011a42 0xc1c17e8309094e)) (q (w 0x344402e81069a43 0xa240c286071a47 0x31941628559032e 0x349669083070612) (w 0x614303826f1a45 0xc2463282c50512 0x129c68b4d23860e 0xb140834d178612))) (q (q (w 0x130468c4d299a42 0x115c647812107d2 0x60461b8d109a33 0x32961c38ca4986f) (w 0x19fc2f9851f18e5 0xf94206840518e7 0x10242018c729a57 0x32941f28d2b08da)) (q (w 0x323c68c811f12a6 0x7ac02e8c3708ae 0x345c50282571a52 0x34846928d230302) (w 0xc1418482fd060e 0x123c2528c65058a 0x23f4306890e98e7 0x129c6398c9f194b)))))) (q (q (q (q (q (w 0x9dc2f681f49a2f 0x182c6874d1980de 0x348e0b1876e9a43 0x34843f081630ed9) (w 0xd6c4e782391a32 0x98c25382c5193e 0xa1c136820d0d12 0x6441318d1719c6)) (q (w 0xb146398bdb051a 0x345e30688ec98e7 0x3466066850308e9 0x23d2690c67f11f1) (w 0x31cc64f8d259a2e 0x6d40f64d29894e 0x34ae30588f683db 0x31cc47a8d290612))) (q (q (w 0x34c3fd4c73894e 0x182c47a4d2981b2 0x43401f89b09a5f 0x11ac1c3836300ea) (w 0x2f6c303826f1966 0x327e1628c9f050e 0x31cc16281eb0221 0x7d466b8c3683d7)) (q (w 0xc1c1848c65058a 0x79c0884c37832e 0x30dc03a887a83cf 0x31cc0f3819703ea) (w 0x77c0884c37858a 0x327c16281eb186e 0x8320efcc6518e6 0xfd402e825703da)))) (q (q (q (w 0x181c1378b8d1a22 0xc1c0ef8289030a 0x327c182830905fa 0x77e6398c65058a) (w 0x2a1a0f5c60b11d1 0x7b6313855f0b52 0x22723e7c4890f9d 0xd1404d489d84d6)) (q (w 0x8e410e8ca68137 0x5440a781370272 0x30de4fd887a950f 0x319601f804308fd) (w 0x31ce019803708fd 0x2a36316839d1519 0x327e19380cd0531 0x22454c3791151))) (q (q (w 0x11b2224c449087e 0x5ec5074ca78c06 0x1a5e0bd8696941f 0x1a92000c17b0001) (w 0x5ec34f46a582f6 0x1a8e0bd86a28d3f 0x1b22363c17b0d8d 0x5ec36246c982f6)) (q (w 0x2e660bd8b988d8b 0x239a0bdc17b03f1 0x1e2a0fcc797091e 0x7e60fc848d094e) (w 0x335e467849b0f11 0x148a361c6c30e11 0x15f43fe47098976 0x34462c789d48ffb))))) (q (q (q (q (w 0x335e31981f919ad 0x14c40dd857f0aad 0x34ce27c86669a63 0x34d630f86211215) (w 0x4c004800f0ff5 0x10141ea4d3791e6 0x28560c18a149a73 0xadc56a4d3b8a4a)) (q (w 0x38463981089a7b 0x3194639895e9a7f 0x1c1c26b495f81c2 0xeb423f44d78d36) (w 0xe34239469b92c6 0x3426a0c5010e0f 0xad450840d18002 0x6f41d4855a9a87))) (q (q (w 0x12644dc41bd8c5a 0x89e11383949a8b 0x19ba6a3c2b715a1 0x18bc4234d498676) (w 0xde4252846e908f 0x353615a8b089a97 0x353e2fe860505dd 0x243a6a8c58115dd)) (q (w 0x27fc29f4d538c22 0x16ac2d383eb0a7a 0x34c63178d3093ff 0x332a6aac60f121d) (w 0x355e2d585a70afa 0x155a6acc0370755 0x182c4894d5b8af2 0x31ac303846a9abb)))) (q (q (q (w 0x15526afcc29050e 0x16a46b0c5570086 0x183c46b4d638b56 0x284e50987369acb) (w 0x235a6b3c61911ad 0x184442c4d698c2a 0x35406f86dc9ad7 0x35be30e88d69adb)) (q (w 0x332a520c1ab1481 0x3572665c5ab0b4e 0x1a3c4878d718d12 0x32ec2298cd49ae7) (w 0xc9c14c4cd58c46 0x38c3ef88730356 0x7626bac0c301ba 0x312c1554d778356))) (q (q (w 0x312c1544d798552 0x30ba625c26b1682 0x18c43044d7b8f3e 0x9ac2d585ad08a6) (w 0x1ac606486b09afb 0x35fe4898ca30f75 0x235c665860d16fd 0xfd41f883eb0c1e)) (q (w 0x14fc631853c96ff 0x16ac2d3820118c7 0x11d26c1c8fd1b03 0xdb447e4d858196) (w 0x2a8601f8aa086db 0x2bbc6c3c68d11e5 0x1c3a6c4c5ab0b52 0x35726c5c041007a)))))))) (q (q (q (q (q (q (q (w 0x363e4878d8d8d0e 0x123c6b24d919b12 0x1b040ec80550f2a 0x231c2ba86350e6e) (w 0x14f447e4d93873a 0xfc41d583c30c1a 0x364c1e1c5ab0b4e 0x3624487883b0482)) (q (w 0x16ac2ab8d63034a 0x19cc6ae4d938b52 0x33468584789b2b 0x10401e81550fbe) (w 0x239428f83c309f2 0x18b448b88730692 0xe2c6c986270c5e 0x243c1fa83f10416))) (q (q (w 0x35cc44682071b12 0x1f7a1e1cd9111e6 0xfc01d816502aa 0x18b41a481c70a3e) (w 0x15542928c270c5e 0xfd41f8820b0b52 0x81c6c888f30b56 0x362a685cd73111a)) (q (w 0x31bc23c4d8b840e 0x30c4dc4d9389f2 0x31540ba87951b26 0x147c0d287df1b16) (w 0x16a423889e302ca 0x23cc2d583f507e2 0x223410082691b22 0x245c68583c30716)))) (q (q (q (w 0x31566b9820710e6 0x239431683a919e1 0x16ac10385a918aa 0x63c6c14c559a16) (w 0x38c08782b710b2 0x75402380550f2a 0x18d439b86c103b2 0x9041ce88c70aea)) (q (w 0xf0c6c4890f1076 0x18bc2ab81a51a16 0x63e2d485ab18aa 0x1e52678c0db1371) (w 0x22346788d8382ea 0x81c6b9820104d2 0x33c40b287de99e3 0x18bc6b1818f0756))) (q (q (w 0x364447983f118aa 0x342c1e18d73111a 0x36246ca890e831f 0x183447e418f831e) (w 0x16042bc8ca48787 0x31562c2818f831e 0x81c47e896d0a7d 0x25b62d585a70416)) (q (w 0x3296308860d10b2 0x2bbc4878cf1831e 0x16ac47985a918aa 0x1cb44968c5e98ab) (w 0x63c2c28cf09a17 0x33c6346890e831f 0x1f3a0c7cc55031e 0xbe46bf47cf88a6))))) (q (q (q (q (w 0x169c2d682f105ee 0x38406b86dc85ef 0x315628d866e85f3 0x142c3374d63922e) (w 0x1f7a6bfc5a90b5a 0xc6418e831f1ac6 0x41a6b1c5a90b5a 0x245a6c4c2c901ba)) (q (w 0x358e6b1831f0c52 0x15a447e8ccb118d 0x27fc47e4d8b8ac6 0x364633c890e93ff) (w 0x244a6cbcca519e1 0x235c30a8d998d02 0x3676652890f1b37 0x360a6cfc92d123d))) (q (q (w 0x365c4798d9d094e 0x32944878d73111a 0x36760ba8d869b2f 0x5d44794da1911a) (w 0x32946d0890e9b47 0x79c4064da19ae6 0x185c6cc41e785aa 0x79e0f38d9990b2)) (q (w 0x365c6d087951ade 0x25b26b7cca5121e 0x235c6b788590c32 0x365c6d0879503ce) (w 0x1e520f3cca5121e 0x35cc4468ca59b3a 0x365e03883da9adf 0xe2c1c78795118e)))) (q (q (q (w 0x23cc47289e302ea 0x18f434685f10c46 0x63c4828d73111a 0x278c1668d6e93c7) (w 0x9a447e861b10b2 0x24140d582070402 0x35be41d8d73031e 0x36044f182cd1949)) (q (w 0x241444681ab1ade 0x804134883b031e 0x36624f1c2071ae6 0x278c4398ca58572) (w 0x278c43986250c7a 0x186c47e49e383ce 0x360642c8d811adf 0x366a674c4cd19d1))) (q (q (w 0x12346b44d99894e 0x36646c14d9b91ca 0x361c6b9888d13c6 0x36660d589ca93c7) (w 0x23ca6cec7370db6 0x36364f1890f1b1a 0x278c4878ccb0785 0x332e4f1890f1aca)) (q (w 0x36026cbc4991b2d 0x9ac6b54d8184d6 0x27fa6d0c3190eba 0xadc42c82f70c36) (w 0x36841aa8d81055a 0x5d43ca8d750c62 0x1cdc36d82410dc2 0x15ac6c68ccb0c6a)))))) (q (q (q (q (q (w 0x278c48781e71076 0x63c4828d73111a 0xbdc6cc887285ef 0x15ac31a87370db6) (w 0x79c0c789051076 0x35cc44689e3121e 0xbdc68388e485ef 0x231c31a872d125a)) (q (w 0x243c2b58d8d1996 0x20ec0c7890513c6 0x365448b41e783ce 0x5d444642f783ce) (w 0x36424ffcd7313c7 0x17bc0f3891705ee 0xbde2fd828483cf 0x76a665c1ab1425))) (q (q (w 0x30440844d0780aa 0x35f446b4c118906 0x35d6308860f10b2 0x18d26bec72f0c69) (w 0x78c0e54d819b3a 0x10c66341e3806a 0x319415181cc998f 0x142c6bf848915b6)) (q (w 0x18a40f3818f040e 0x38c63f42a388a6 0xeb45cb84830a36 0x16a42d68cc7039a) (w 0x35cc44683f1040e 0x114c314818f03ce 0x360a285c2a311e6 0xa8c479850b091e)))) (q (q (q (w 0x14fa151cd73111a 0x1cb2285c1e503ba 0x79c0d2863519de 0x142a28dc38f0ad2) (w 0x142e0f385ab0b4e 0x15a40f381a519dd 0x339c0c78905071e 0x231c2b482a311ca)) (q (w 0x231a151c18f120a 0x146e0c789050a36 0x79c0d289cb10e5 0x1cdc36d8d73111a) (w 0x231c2b486351aea 0xa8c48b818f120a 0xf0a151c51b11ca 0x113c0f183d506ee))) (q (q (w 0x72c021820104d2 0x35cc0f382070546 0x360c4794201831e 0x2234100849d094a) (w 0x1c9a100c2a31ae6 0x2dfc15142698d92 0x35940f3820103ca 0x81c50c81cc83cb)) (q (w 0x79448781dd031e 0x79467841dd83ce 0x8044ff88f28403 0x80408387948403) (w 0x63c0f181dd007e 0x7760f381e1040e 0x77442c850b1add 0x18f46cd891283bb))))) (q (q (q (q (w 0x117c23885ef0d02 0x216415c826b0c12 0xfd42d684610c3a 0x18940e5800b0b56) (w 0x79c10381dd0392 0x7860f2890f031e 0x13e40ec8d9f0d75 0x231c6cd856d00aa)) (q (w 0x6941208a5d0c7a 0x244c34688f30c4a 0x241433c89170d02 0x235c2f789930f2a) (w 0x79c10381c903c2 0x20ec0f2890f031e 0x7944878ca503ba 0x79c10381dd0392))) (q (q (w 0x188c539418f831e 0xc7c45786668393 0x276a0eec4f90192 0x25c42348747099a) (w 0x264c53788730bf2 0x17cc218888d094e 0x169c2d4818f0d1e 0x245c0e488e509f2)) (q (w 0x1a044898d690cf2 0xb3430b88588393 0x361c34089130392 0x7863408bf28393) (w 0x13e46c9854913d9 0x78e064831f03ba 0x7243ca868f13c5 0x279448f41c99b0e)))) (q (q (q (w 0x79627c8d2d0e86 0x7242c681e111f9 0x78601e83ac8393 0x312a0f3c96d1075) (w 0x35c444642018566 0x3452151c1c9121e 0x39453343c38392 0x3552285c45704e6)) (q (w 0x1a1c6d1451b8392 0xf0c48987950546 0x1e566ab88fc8e8f 0xa62489c055077d) (w 0x1041d5496d8356 0x1e563ca88c693b7 0x5fc083805d013d 0x1d1c16483f1040e))) (q (q (w 0xeea04fc2070e1e 0x363a0bfc57906da 0x7246a9436d8392 0xdb61b688f293c7) (w 0x9ac3a38d4d1ad9 0x27fe0d2829891e7 0x243c2ba856f03cd 0x41a0f3c5610392)) (q (w 0x163c44a874707a2 0x1d1c06d826b056e 0x113c0bb876a87a3 0x5941b64a7386da) (w 0x2b6c1e887de95b7 0x169c2d48a730be6 0x21940834b7f831e 0x18bc2aa8579172f))))))) (q (q (q (q (q (q (w 0x1aa448f838b120a 0x13e42d585a901b6 0xadc496836d122e 0x2b6c3ef826b0e8e) (w 0x18d43968b7f118e 0x1b7256dc1c9121e 0x1dac00b808d022a 0x438781510f76)) (q (w 0xe54390816f02ee 0x199c0d386a90832 0x33c06587df1426 0x2fa468c831f0186) (w 0x2b6c43983491b3a 0x22b41058207069e 0xfd41f885270a3e 0x1cfc49684f908e2))) (q (q (w 0xdb448b86350e5a 0x641d81c9121e 0x7244878b5f1ab9 0x600082a28e43) (w 0x231c1e88a730be5 0x63c2d385a9123e 0x241431a872d125a 0x1d1c164826b108e)) (q (w 0x245c27c800111e6 0xa8e0e4890f06da 0x243c31a8d090e59 0xa8c3ef43d18392) (w 0x1f7a151c91707a2 0x2fa468c80c3013e 0x147c1a782a310e6 0x11c41fa83f10a4e)))) (q (q (q (w 0x245c31a872d125a 0x40e4890f06da 0xa8e0ef8d64813f 0x1d1c000809f111a) (w 0x724487836d0a4e 0x60e4890f1ad6 0x41a04fc9e310b1 0x19cc00043d180d2)) (q (w 0x16a45398b5a8003 0x35721fac18f0b4e 0x60e4890f0002 0x18c2d3cb290db9) (w 0x1f7c3dd876b006a 0x5940b78177020e 0x2392456c36d0e8e 0x72448780011aea))) (q (q (w 0x16a42d68c5491e7 0xe2c5bb822694e7 0x744364855f0e4e 0x284c18d8667034a) (w 0x151c3168a73122e 0x358c2d585a30b52 0x1cb439f800111ca 0x243c31a87350dde)) (q (w 0x90c122836d0392 0x744665890483a3 0x18d400088e51ac6 0x35920e8c1c9121e) (w 0x231c0e883491282 0x1dac1aa80dd1a8a 0x5940bb86e10fbe 0x82c10386350e6e))))) (q (q (q (q (w 0x23946b1836d0e8e 0x243c47988730002 0x35aa0e8c88d0392 0x1f7c3b5806f1b12) (w 0xdb43a3816502ee 0x724487800111ca 0x74644681d11076 0x41c24780230709)) (q (w 0x90e3a383eb0216 0x81c1ad83c31525 0x35ac3a382c5031e 0x74418c81c9121e) (w 0x168e24c8c988787 0x42a364c72103a1 0x1c863a38499058a 0x157c2ab838b02fd))) (q (q (w 0x6940d589050c5a 0x447285ab0b52 0x1d1c1218b0282ff 0x243c3908d650487) (w 0x744162800111ca 0x22aa0e8c1c90e8e 0x18d40e887370186 0x1b2448788730786)) (q (w 0x7244878d6b0392 0xadc45682ac83a3 0x1d1c071863104d6 0x5dc6a2876a8787) (w 0x2c2364c36d0e8e 0x1b7403e813f19d2 0x5bc3ef87bb1652 0x157c3b583a902ca)))) (q (q (q (w 0x241402380530c5a 0x16a40d281ab02fe 0x744178818f0b56 0x21cc377883b06da) (w 0x1c4400088e50786 0x1cdc36d82930e6a 0x21641e188731ac6 0x169a0c7c00111ca)) (q (w 0x1eec3b5802300ae 0x5bc0bb81090fbe 0x235c2478b0302ca 0x1d1c36488c7031e) (w 0x21641b6800111ca 0xf0c4398d631a02 0x447287370db6 0x724487863510b2))) (q (q (w 0xe1c5818d66831f 0x4472874707d6 0xbe42d143c391fa 0x323414681950786) (w 0x744178800111ca 0x1d1c42c818f0592 0x21ca0c7c88d13c6 0x11c0eb817f0d9a)) (q (w 0x1cd436086ef020e 0x62441d86350e6e 0xbc43a382c5051a 0x63c39088c703a2) (w 0x724487800111ca 0x5fc12188d682ff 0xb1400088e50e42 0x243c151818f0e8e)))))) (q (q (q (q (q (w 0xdb429387470392 0x2c0c6b2417f831e 0x35c36e828d0052 0x243c162817f01c2) (w 0x447287470392 0x35ac0c781d105e2 0x2d3a0bfc1c9121e 0x447285a90b5a)) (q (w 0xeb20c7c17f09ee 0x34fc2358109078a 0x11fc240862d07e2 0x235c2298747091e) (w 0x447284f70a36 0x63c48b41d182fe 0x81c3ef834709fa 0x63e0bf836d0416))) (q (q (w 0x1f7c27e867f122d 0x3740c7836d02fe 0x23943a381d101c6 0x15d43ca40018002) (w 0x235c6c589050ae2 0x15840e4890f0a36 0xfd4482417f8002 0x158428d88d71b16)) (q (w 0x63e0e4890f0002 0x63c46381e7013d 0x77c6b540018002 0x149c3a38001111a) (w 0x235c0bf883b06da 0x60e4890f0a36 0x2bc213808d0761 0xc24638409f87ae)))) (q (q (q (w 0x1f8c159833082ff 0x45c0a6418f90ee 0x7462a482988393 0x79e1c986e9176d) (w 0xf4a103caf90fb1 0x1caa105c583089a 0xc1c590424380be 0xadc4d742a3858a)) (q (w 0x81e103886c85f3 0x2182198c2b71349 0xd1e44887a905f2 0xdb648e833310ed) (w 0x8321c9c1c50ab5 0xab4194832f0306 0x76a1e1c0010556 0x21da00dc0190036))) (q (q (w 0xcc21f5c799056e 0xbd413d43f184d6 0x234022418b8316 0x17242988c2685eb) (w 0x163c2a243f58af2 0x1ae40d8451b8b62 0xe361c6838f07c6 0x22122d1c2c50519)) (q (w 0x16a634385a78d12 0xaa210cc0250431 0x356a2d5c1850306 0x16b631385310b92) (w 0x1261c880490775 0x1b26339868711f1 0x1caa36ec68710a1 0x2b9406a86e981be))))) (q (q (q (q (w 0x1a745688a370302 0x21dc48e83eb04d6 0x442e87991202 0x81e103878c8e43) (w 0xa523a3c5790a79 0x16b442a476b8196 0x1d1a3cac85310be 0x21544a787478a62)) (q (w 0x419647bb90a6 0x836000820c865b 0x250a3efc00112a5 0x4181483b8002) (w 0x21660008a228607 0xcea439c0011409 0x44f8433b8002 0xd2e000834a911b))) (q (q (w 0x2622455c00115c9 0x400448ad8002 0x976000825c8013 0x4a007c001001d) (w 0x45e540138002 0x235e0008bc8918f 0x97a472c00114a5 0x45c9425f8002)) (q (w 0x23f60008cc291e7 0x340a12bc00104ad 0x445d49058002 0x243e0008c829177) (w 0x2a1a224c0010891 0x467149178002 0x254e0008bc09287 0x34ea4c4c0011a91)))) (q (q (q (w 0x450a49a58002 0x19de33b885e8003 0x2d61ae80b501a1 0x75a4f1c0d30e55) (w 0x81c47c49f1989a 0x2440b420790a2 0x285607582a6940b 0x1e9c3ce8af90f81)) (q (w 0x9ac15b82869447 0x4c3d64a5390da 0x4c3954a738012 0x65c2c88c2c950f) (w 0x2b9618387c095b7 0x2812590c1b310e5 0x1d02502c013001e 0x60414447418326))) (q (q (w 0x30c0854b4f830a 0x16440c98a2696b7 0x1f7c12b835a944f 0x2dfe1a2820c96ef) (w 0x36404c8c9102a9 0x2e4e03e802a8133 0x2ede0cb85971859 0x2a1a5e0c57f19f1)) (q (w 0x1be2543c009001e 0x15125e4c0eb01ca 0x2f025e5c5910b62 0xcec6004bf3832e) (w 0xcc60dc83309803 0xc0c613c24d014d 0x1f409b813f0286 0x312e04880a6985b)))))))))) (q (q (q (q (q (w 0x3136127825b0419 0x20462ac1170419 0x3196181813f0272 0x832638c1971a85) (w 0x217219cc33f0672 0xbe4412436d86da 0x112413c8270f46 0x52022c1b5012e)) (q (w 0x320e0048013001e 0xcc2648c115122d 0x1ba443b433184d6 0x329613988468dd3) (w 0x832539c00f14e5 0x161445343298652 0x211a661c8470c0a 0x2ad41064ccb84d6))) (q (q (w 0x18144534ab58606 0x2dda2c5c58b108e 0x6e450a4b77822e 0x165c12b81f68373) (w 0x41a50ac197100a 0x3242671c05d01b2 0xcbc1944c9181a6 0x6bc35c8b948653)) (q (w 0x39407587fa972b 0x24044d787b699d3 0x32460088c9099df 0x33c66a181910671) (w 0x33c267cc33f133d 0x8ac1ca4cf1911a 0xce4350820c8457 0x2b863498ae08d43)))) (q (q (q (w 0x34061c78a9908e5 0x22ca2c5c99b0b15 0x156a4cdc0eb01ca 0x296442d48099012) (w 0x3456256810a9a07 0x34b63df816f11ed 0x22aa69dcb0708e5 0xc6449c4d3f9136)) (q (w 0xd2a6a1c4751273 0x35261358a370786 0xbde0c88d1305ed 0x2882689c5e70a49) (w 0x7d26a6c287111a 0x27a44e14d539ab2 0x23fa4f4c38f0a06 0x22946774d55914a))) (q (q (w 0x1a346964cef824e 0x18646aa8cef0d02 0x221a677c60f0c2a 0x33bc45289010d0a) (w 0x183c30a86191aaa 0x64e0c98a3e99df 0x183c30a8cef1a05 0xafc15a885a99df)) (q (w 0x22ca677c60f19de 0x155a681c0d301b2 0x137443e4d2d8b9a 0x83450488b49aab) (w 0x31d62ce8c74916b 0x7d26abc6ab18bd 0x21f26adc24f036a 0x1a1c48c4d5d8a1e))))) (q (w 0x359602e88b29ac7 0x31be27c8c6f08e9 0x2cfa6b3c0351165 0x164429f4b3f80b2) (w 0x35ae5618d698b62 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1040433780048076967),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(13,10920940892388331790341),(15,62871669684270893469147278),(34,59848285192545700758487175),(36,99135754523020228232028167),(68,108313439240333),(76,549711271537546043973914738823),(77,9408839390520346402970),(79,38552277361872608571644550915734773896),(80,113260906135695),(90,16321605477540953281576964),(98,1396149973036556313),(99,572004985794191385),(104,163424406791147737239764647940),(122,963857191877664901),(123,963870386419859607),(124,125354526810136),(137,1121523314164293729),(151,1026920227353051161),(158,923346238124040346),(162,8228238736214193266828),(189,32038895664264827462058000),(190,1139534415213011097),(191,1139514621720789020),(197,11363487112520941248532),(199,623980117149097099099533393950),(201,9335097462319832473769),(208,810742502202318980),(209,1026915284316102788),(215,10847144907794660253702),(216,10847144912193109417990),(220,7010591510957722427527),(222,8560329705974398263431),(227,819750800968704134),(228,7010605008561659625614),(229,1035923583082487942),(230,1035927981531652230),(232,93695846661227923003334678),(238,38387453493357689371549721),(239,8265100717857529208985),(240,1035941177416278159),(241,38387195238940657437827097),(242,4685968447312595968073),(243,33551454981417354465230854),(245,138552827387990),(246,631419243840446821342454792354),(252,977398225181523992),(256,609136019684333933426464112808),(259,67704494910301063121977368),(261,8523409190730717511876),(262,102266259734690),(264,126941195826498353548787724),(268,98967322140813),(274,1720444882952527919),(275,1648378493358686257),(277,1648378493358686271),(287,71937838568131166416920721),(289,76169742915970285777748092),(292,1396185707433091110),(299,869296994543542434),(302,869296994543485073),(303,106115355779234),(308,1652879341253935148),(314,9408947487359112798355),(315,936841641494454414),(318,1044961022799618212),(333,3210048754887929675798),(337,68916889154720540321357977),(338,1076477972109123718),(339,855785096552431766),(343,828761848849604741),(349,833250047998476328),(373,1108009767241474203),(374,1724948482781536326),(378,59847953106111429574983815),(379,74657958578269128305721480),(380,1139511323186667673),(385,1139514621251829917),(394,9298023808193998979227),(397,1720444882952659003),(404,869299743725289634),(406,1148524020670759074),(408,77075773324008039138902151),(409,1148524020133961878),(411,869298094323679385),(412,860288145685758111),(413,1148522920622260386),(419,58035117751975800247599132),(421,628947895979257966596365500566),(430,548888),(431,11953940565911115702276),(433,887298196832829572),(434,896305396087570564),(435,950348591616016516),(436,124804368744580),(438,76169447754543311553478708),(439,12027736550504854511622),(450,954875284611965060),(451,1026932878649892996),(452,1026937276964839556),(454,144294679154188313281223648958407906746374),(457,74357498236005667501957255),(458,1648378493358686254),(469,963883583378350214),(470,1035941177416278150),(471,1035945575462789254),(472,1035945575865442438),(481,74356059178275094828253334),(488,828755250437603461),(497,15053020595190753755202),(499,923326993851793540),(501,9297992278594801811480),(502,932334193106534532),(504,9408663735840623763606),(505,986377388634980484),(506,140203236565190),(507,119860593524899),(545,8302034753247350726857),(548,1013429776952729733),(559,981902380739747986),(575,999917878962077846),(578,1013428127551529110),(604,125358553669716),(619,2150173130585465956269840052797468),(645,959367336615452819),(648,77078171589914098054824056),(653,1139536613296603300),(656,1144037465621446814),(658,1071984270166769830),(679,10957834394281592782856),(680,7674534665130284777605),(684,1031423831812808851),(686,13208364209366676987945),(690,13208332683068834390054),(709,571989053461507392895953584260),(721,869298094323564697),(722,210015244607582),(723,139103254085696),(724,16979329088),(725,1107989974287311011),(726,140203236565158),(735,71637304344289428509073540),(736,1135037413527748780),(739,8412665660499171803277),(750,1144045712428351662),(795,1491011),(802,9408830389920510238877),(805,1144052860663316666),(808,76473634906641837737001138),(820,138555311210687),(827,1139516820677443636),(837,116010826244260),(843,1751936540138848260),(844,138550545711189),(845,4503229787095005882048728666259588),(846,101167352160420),(847,1787965337157812228),(848,549700692219197857197899096214),(849,1823994134176776196),(850,1842008532686258180),(851,945855437886111891),(852,1540300898059345990),(853,1544791853705510950),(854,188570405363750),(855,3547445),(856,1860034478551121945),(858,138548666343448),(860,3350823),(862,19932323944),(863,9371959420870940672028),(864,3547433),(865,12876304794493026664514),(866,1783483730447679532),(867,1819512527466643500),(868,16979574880),(869,14942340130748496445506),(870,106115490046133),(872,8449437548707872874653),(873,16710631477),(874,3137847),(877,3547447),(878,139100301295668),(880,3547457),(881,8191183131675536384150),(883,3252551),(884,76167972019532010070442038),(886,3481929),(887,3514697),(888,3187055),(889,1139531116677685405),(890,8523364128893101547655),(891,756685010740740136),(892,1026900988382969956),(893,207264250781766),(894,6494042135699504857224),(896,1044961022799618244),(897,4685896380920652816415),(898,616568497062287803831024361497),(899,1540282755446333513),(900,9371954918371362455710),(901,900800198816596040),(903,628940642424331266672783704206),(904,3514721),(905,257515709381291302889053274120),(906,3383655),(907,3449191),(908,3481959),(909,2941239),(911,954843394345042004),(912,76166975773729545813131288),(913,864771401797632064),(916,4990042272347147856988088550359193),(917,1134987379439861884),(919,3449209),(920,1139534415280120018),(921,4464580466589988847624),(924,1143994578694602878),(925,963850593599782998),(927,3383679),(928,1044961022799356073),(930,923334691171475592),(931,129757876101316),(936,423386197419933718),(937,657604719426961424),(942,7932955736241568268438),(947,8486529173794392449040),(949,1396163717401862163),(955,1108012515215138985),(961,1121500773102297223),(962,684627416702812184),(969,9187509997278986576008),(970,6641575533349660557364),(975,959382182840967301),(976,1026930674324283433),(981,1121523865061089433),(982,819735405523927094),(989,7231934393003637768244),(993,9335097462319832539309),(999,1139534415213011140),(1000,711649014467035166),(1007,869299742987010207),(1011,1400689310483095607),(1013,188026622558295),(1015,65289853477490068022427795),(1017,1067469673342738564),(1019,1035908187637710950),(1020,1121522214787014809),(1021,1008886589873487968),(1022,9076870067985376272585),(1024,135802035544228),(1026,1031430430090764457),(1028,609136625549358436973267959942),(1030,9187523500931043066009),(1032,1031445275242807497),(1034,40878466961410820634091620507504132230),(1035,810728206269186100),(1036,140204444541154),(1038,1040449724912705683),(1040,1121523315103957145),(1043,76470756885714495001133084),(1045,1076487869660151972),(1046,8449581680390435315848),(1053,74355727132377067843477654),(1059,8523224525002509721750),(1060,1031448024021803144),(1068,851279847053607069),(1073,9076798003793396162710),(1074,8412544059460740776073),(1081,869298644079460514),(1085,1026939476592099475),(1086,1117012568181407864),(1094,1139514621721690274),(1098,564565947324812474809859645590),(1099,7268841412844082880644),(1100,9408663734191356371094),(1101,9150409303414520447096),(1102,103366375415977),(1103,1396163717603188767),(1105,8560329705973257527462),(1106,125906363785385),(1107,8560329705973257527465),(1108,65289853509024612403519621),(1109,77075810226509984157679766),(1110,77075810226508334890238102),(1111,210560637919254),(1112,981901280825409620),(1113,1116972980930379896),(1114,631406246227570903356657623197),(1115,76170776109299692654108828),(1116,7969880750134456926341),(1117,77075699519013497903227025),(1123,68916815471344631917691080),(1131,8412697195593711812805),(1138,6789217068525882196125),(1145,65894390187793823386845316),(1150,75264155684704446714396840),(1154,75264155698215245596508328),(1159,76473265944715673285705885),(1161,99135754491495030840434713),(1163,67103500285674912744685718),(1167,1540287703718486089),(1168,139654687866976),(1169,9076653869361651949718),(1170,846777897163497605),(1171,1720444883153903647),(1172,869294245831483545),(1173,9408812373322977894601),(1174,3383639),(1175,2810185),(1176,255044061059611549399232200712),(1177,31133308234815862091358230),(1178,3383607),(1179,1071984270166614182),(1180,188579062997086),(1181,138003475005653),(1182,3468379737512246435871),(1183,9408839395470833500310),(1184,1148536116774953113),(1185,58337607600936672474448031),(1186,846764151657357452),(1187,689133764974657566),(1188,572008835561537558),(1189,69824827285535),(1190,972894631594893445),(1191,1067452076055625780),(1192,833265441161150488),(1193,981897982156251301),(1194,8006751685094735937600),(1195,977347095474798616),(1196,7674633757517367353480),(1197,977365239832772680),(1198,833250051756556328),(1199,67103352950436192794558599),(1200,9408668240540568117398),(1201,69823657410009289765077124),(1202,9335097462319832801481),(1203,8006751703236677795904),(1204,8523368657784919367830),(1205,8302007727800893153481),(1206,11437445230550092947478),(1207,1013428127148531847),(1208,1720444882952658999),(1209,1540340482491293783),(1210,135802304004277),(1211,7822288786995836600404),(1212,136905774579798),(1213,9371954918370355814558),(1214,1148549309102653602),(1215,7932928714643804070023),(1216,103366442524819),(1217,9187586552976436035753),(1218,7933005284632488460420),(1219,120960709206169),(1220,631424986976139917556459077794),(1221,1139529467276443805),(1222,990895282786115731),(1223,833250047327371304),(1224,8560262140434176327816),(1225,1121523864859762841),(1226,977365239832690760),(1227,75263565330339594929168412),(1228,972894631259349149),(1229,9150409306713055330424),(1230,8781695141208258961583),(1231,7010591510958125162646),(1232,120960574849203),(1233,1044936279962443912),(1234,71939646596761015184359593),(1235,616568497283720817802066059390),(1236,227055460081686),(1237,9187586561773535666329),(1238,968358042658701342),(1239,1139511873076895901),(1240,7416460413525734768776),(1241,16711139381),(1242,136901278498840),(1243,936843839980814476),(1244,972888030699503761),(1245,7969898764532966408337),(1246,9224412492627606724791),(1247,118761685950660),(1248,125354527137816),(1249,1720444882482896927),(1250,9187433413538822389784),(1251,1121498015665127448),(1252,138548666081304),(1253,1396185707835744294),(1254,136903425425472),(1255,869298094524981415),(1256,9371954918370892693659),(1257,628941247698974383220349649038),(1258,8560320698775009566884),(1259,9076816018191502762162),(1260,8560262140434176311432),(1261,963883583378350231),(1262,136899399221272),(1263,711652310518341656),(1264,1031445275377049801),(1265,76168193389470842753155196),(1266,3449175),(1267,572004985794191382),(1268,4685936913317500559391),(1269,210560637919270),(1270,572008833883758630),(1271,900803498021822473),(1272,6004063715513162776193889242218504),(1273,75564874335441879613825181),(1274,3514711),(1275,2810167),(1276,9187586561773334438041),(1277,1031425481885687955),(1278,572008834085085222),(1279,1396207697866973206),(1280,116558433525784),(1281,116558434115608),(1282,981897982156111924),(1283,833265998501306502),(1284,1148555905367113890),(1285,139103322169557),(1286,9076816018191838306482),(1287,945824577319972456969926090796),(1288,846777897297813668),(1289,207262103035942),(1290,567037293636411775320296013960),(1291,864790091011620889),(1292,136901480063140),(1293,139654687866944),(1294,1044961022798503973),(1295,136901278285876),(1296,76169411045734638519992476),(1297,54709649410832983379918876),(1298,1031445275444158597),(1299,125907236135081),(1300,138553766936661),(1301,1121521659997552740),(1302,139654687867004),(1303,16711139452),(1304,75566055071195379098968221),(1305,1139538264443338916),(1306,7379454324941129851014),(1307,101167217918125),(1308,990895282651799685),(1309,1121499673590669476),(1310,1121500773102297238),(1311,9335097462319832473764),(1312,93695551328666361425813529),(1313,864776896872185881),(1314,105563586043929),(1315,138555176222784),(1316,1135044003617316889),(1317,4685909874125201203225),(1318,136897519951897),(1319,138553766936629),(1320,391851654179504150),(1321,8264988121267895533622),(1322,1071986469257216049),(1323,103366442541237),(1324,136901278269492),(1325,77078245480485829578571935),(1326,9187586561773334503608),(1327,8560320698775009263749),(1328,1121523864994226360),(1329,71939646587759314225987749),(1330,9224480046622218576019),(1331,7748434239113395355795),(1332,7748456757111532208275),(1333,7859137221553789517971),(1334,136903425753172),(1335,9187586561773334364313),(1336,1121523314298650777),(1337,981897982156128310),(1338,89464347903039054343880729),(1339,990912327162519709),(1340,954848889419759681),(1341,9187586561773334241433),(1342,8707908164913421000905),(1343,7674552683927042113669),(1344,7674638264415529607304),(1345,197370860912702),(1346,1121523316177813670),(1347,1135026966690889852),(1348,74357239914028594649227462),(1349,123709488275652),(1350,8523409192380991725769),(1351,972895730301067411),(1352,900799093062967305),(1353,869298644079460476),(1354,9187586560124268388536),(1355,8560302678878136598664),(1356,12654934849062871531528),(1357,12101681162682389569604),(1358,1121523315238314168),(1359,8302007721203017785480),(1360,972878685790216327),(1361,7969822201691711414405),(1362,9076870067985174544455),(1363,1121523316177961144),(1364,8523224525002509770911),(1365,1612398074985766950),(1366,75564874335441879278280861),(1367,9408708773487305965734),(1368,9076811516241478590614),(1369,846777897163235461),(1370,76472675441738631538270365),(1371,1035937873579024425),(1372,138552693194873),(1373,16913170553),(1374,9076843046387410083975),(1375,1022420481855627428),(1376,9408947490108965699750),(1377,124806919266468),(1378,9408911461862038323366),(1379,1040457422433992870),(1380,99135754491495030840434705),(1381,74355727132375417770549383),(1382,8191210148874180280465),(1383,5030552625516973389041000359534712),(1384,1031425481885761669),(1385,9076874545743393079471),(1386,9076626847213997645974),(1387,8523251547150365376687),(1388,8523251547150365401238),(1389,1031432079156879529),(1390,1139536614974324900),(1391,963870386419851397),(1392,15100510272),(1393,9076816013242291151026),(1394,9371815288088531288092),(1395,990895283188768901),(1396,1121518367436087446),(1397,1031441426146336915),(1398,532369834232725859626782916743),(1399,9187550532977523703905),(1400,1044961022799618249),(1401,9076870068535266418886),(1402,972894631594369157),(1403,972878686864007321),(1404,1148518522441425049),(1405,9297978755151536250903),(1406,8486322015906839584791),(1407,7896021713497137275014),(1408,125355601207437),(1409,118211795779737),(1410,15302557817),(1411,8486403092793753395252),(1412,828761849185247365),(1413,100617462030469),(1414,138553766936697),(1415,16913301625),(1416,7859263343234412232836),(1417,8117540287060575830148),(1418,125356406153316),(1419,15302295673),(1420,8412616116501197168692),(1421,6752319063033396625460),(1422,125908511531209),(1423,860283745827127432),(1424,58337644489923968843964578),(1425,7969880755084138324101),(1426,8449455565305607004329),(1427,9224493560170953719986),(1428,968373436358566035),(1429,9150454357554480742416),(1430,4464580480335830614024),(1431,869298094457921700),(1432,887303695062114436),(1433,13208337187766832390185),(1434,9335025395928628043977),(1435,9150589481488032718968),(1436,981897982156210240),(1437,1144034165945630846),(1438,8412688192243150422148),(1439,53199119397688945929232519),(1440,9076667383459068944534),(1441,68916446356294430599815304),(1442,227057674731582),(1443,1026932878649893005),(1444,68916889244808477935108253),(1445,120960709206217),(1446,7969961827575153287318),(1447,12349513891),(1448,9150553421901131186296),(1449,210015244132399),(1450,626472620363583494314794393752),(1451,990904630581108881),(1452,9298127387684947132540),(1453,118759605084183),(1454,869298644079050780),(1455,139101174423733),(1456,9298163434072474353694),(1457,1040432680737775752),(1458,1139516820879220900),(1459,139100435251254),(1460,100063880151094),(1461,74356907728502485467472007),(1462,8456732736),(1463,1031442526463713481),(1464,1148544913740849353),(1465,120960709206212),(1466,99135754491495030974652441),(1467,3914970574576477838236887830208667),(1468,108312969494662),(1469,99135754568056224505602065),(1470,139103522553920),(1471,9408699767386824523935),(1472,1035953266741813289),(1473,1148555359436914878),(1474,1040449725718405270),(1475,74356870862035935812698271),(1476,972895727079120967),(1477,1144020420103487504),(1478,76170591758970140204089500),(1479,8154384208672582598789),(1480,932341890560434316),(1481,7231862353554427674757),(1482,33551454981403058733637638),(1483,68915560935102388437721238),(1484,14905446628855839596585),(1485,9076843046387410460847),(1486,981902380337037398),(1487,125358687854678),(1488,9408947493957323702462),(1489,136354743689336),(1490,932332543772033160),(1491,140204376555640),(1492,9335169515514481582200),(1493,1139540462862303419),(1494,227053312335894),(1495,138553767657556),(1496,136352394887288),(1497,106115154485405),(1498,89464348038150891455676424),(1499,8449514117048565145769),(1500,210022760964190),(1501,557139516457718228401803116712),(1502,1400689309610598431),(1503,9372080983420290474079),(1504,1040457421158686884),(1505,138553766740053),(1506,16711974997),(1507,1035937876733272169),(1508,8412539543764673265764),(1509,1139536612960837796),(1510,1396185707835744278),(1511,136904499495012),(1512,1121514519011147972),(1513,136903627808964),(1514,136903963369685),(1515,936844940431990924),(1516,77078245480477032680317118),(1517,103366442524835),(1518,74357461274957479163379847),(1519,68915708509054978114166938),(1520,936844939492442252),(1521,139653278580861),(1522,139654688702590),(1523,138553767493696),(1524,1860056469454905366),(1525,125358687887446),(1526,8560262138234951311495),(1527,70125667467947571359654023),(1528,609136625549358428175966994566),(1529,1040457421158785193),(1530,8560262142083443769477),(1531,574473094970082798742581878982),(1532,1144052860663341242),(1533,1396172513025007638),(1534,936845489248256133),(1535,136903559970902),(1536,5172623571047844377542671662915746),(1537,995412079304810661),(1538,7859218307238809895077),(1539,1035945575395221638),(1540,1035950524204638342),(1541,972888032779903109),(1542,6198822165229935296552),(1543,1139534415280120004),(1544,4990042280206309504228332823322774),(1545,8523251547150365376678),(1546,7010591510958125006983),(1547,972878684850626693),(1548,1121531562515169464),(1549,1121531562649387192),(1550,63778253305456582278062212),(1551,4990042280206309504225034221305990),(1552,13208337187765423038502),(1553,139099495727144),(1554,1049447026616762533),(1555,6457121613859492298888),(1556,118759605084295),(1557,1049450876786745509),(1558,42041297915283468489000855678122786949),(1559,8412544059460740776068),(1560,7674638263315883761800),(1561,120960977641668),(1562,1044961022799421613),(1563,65289853472986468395065491),(1564,1062977070912282788),(1565,828746454143213701),(1566,70126147119328882568274118),(1567,1121526065091354820),(1568,6457112614357020278920),(1569,450660955346230907172350394502),(1570,9076770979996407218326),(1571,76166975773704256911294488),(1572,75263749797780331420778661),(1573,6494042131301458346120),(1574,102266461036706),(1575,1121527164602982497),(1576,1121514519011074232),(1577,75264192600710592740270276),(1578,6420241645857945133211),(1579,6493997087608401887365),(1580,8449622216635707965641),(1581,123709823836373),(1582,1035925232349929606),(1583,1540278906014588953),(1584,9224480049372071608498),(1585,71335183677961894102401192),(1586,76472675441733133778788497),(1587,9371914347487110922366),(1588,584377824689863841435209760933),(1589,887312493034512518),(1590,66498779337639293068157062),(1591,4685909891719199383574),(1592,1031427681043259561),(1593,999917878961578119),(1594,7416419876181286092936),(1595,1040457421293019305),(1596,86871083065409),(1597,1013430876733325465),(1598,70126147096801536703266948),(1599,86871619936321),(1600,990910679573143685),(1601,981897982155915292),(1602,981897982155882520),(1603,71335183677956398759092420),(1604,74357719601440902302261449),(1605,1031427681110368425),(1606,1031427680908943513),(1607,959366236768223379),(1608,8191345248066774179987),(1609,13909313446075121041416),(1610,8523368657784919343254),(1611,1860034479021023257),(1612,7969898764534040174742),(1613,77078097838972647616594086),(1614,9187586561223779877033),(1615,11437553330685045162015),(1616,1031443076219551945),(1617,9335178530960543547549),(1618,8523224525001905586323),(1619,124809335447748),(1620,9076770979996205965462),(1621,139653278580857),(1622,1121499673456427161),(1623,828755250437603473),(1624,972864940955205767),(1625,118761551708365),(1626,8707908164912011411631),(1627,1396185707164459033),(1628,1013428677710028996),(1629,1121518367436087431),(1630,8191327264457945718919),(1631,8191327264457945768071),(1632,534855084371945943980223701127),(1633,8523287575947384266902),(1634,574473397570472581674774593668),(1635,9076770979996205637767),(1636,4685936917165254303785),(1637,8523224525002711048342),(1638,314467903397401868480129982505),(1639,959377233897922713),(1640,3800421130838347161622),(1641,14093884482798926438455),(1642,616563660990074482535658275016),(1643,1121515609998917656),(1644,1031445275242733721),(1645,76472417308931985159659673),(1646,1139528917520589001),(1647,614085967227608363417778438289),(1648,1139528917520195737),(1649,828755250840281223),(1650,8560262141533687939208),(1651,27649843304),(1652,8264965591174996852832),(1653,1540300898059345942),(1654,1040457422433755271),(1655,100616656035892),(1656,626455392838612595821153370271),(1657,968373436022988947),(1658,120960776315027),(1659,1031443076219478163),(1660,6789226074075533926550),(1661,11806488200064943972400),(1662,70126220906302428560302276),(1663,1540287703248609302),(1664,31435871762645741338132488),(1665,9150301217023463555192),(1666,1013427026496004232),(1667,89464347903039054343864345),(1668,1860056470931382303),(1669,1697904892972556313),(1670,1013406682913554568),(1671,138555109965948),(1672,1031448573777617060),(1673,1044962120431968422),(1674,1121520014622662806),(1675,125359358943328),(1676,1540300897387995167),(1677,1144031963700273247),(1678,138555109965944),(1679,1121513419298078873),(1680,123158255353952),(1681,1134986279256858655),(1682,136354744500320),(1683,8560262138234817093768),(1684,8264857501485405077600),(1685,138553498476640),(1686,9076843046387410395302),(1687,136354475253856),(1688,1071983720276615337),(1689,14093884489946423287870),(1690,136905774579814),(1691,1008926177124515936),(1692,66801121450496542247518344),(1693,103371643980143588660666420),(1694,9076622342514455814294),(1695,42374172858843148554837362301851435128),(1696,1540300897388191817),(1697,860257354125074454),(1698,968384431072133265),(1699,8449433044008532385925),(1700,76775866172376166591381654),(1701,990909029500002437),(1702,475426708082689692630238118044),(1703,1022421581635739802),(1704,1121527164602957921),(1705,4706048928651060985213798170566822),(1706,74961702846348959168045176),(1707,31435871731111196889497625),(1708,963883583378350217),(1709,8560118008751278063751),(1710,74961702855362755492569208),(1711,7969952809929598738585),(1712,9076870068535266394247),(1713,136354542354552),(1714,74959636504734939191738488),(1715,9150337241971252297848),(1716,1139536614974103716),(1717,9335083926778918805668),(1723,89464348038150891925479432),(1724,609136019573626447386241253544),(1725,4624916815565338378304592417194137),(1726,28253823080),(1728,38387859353261304466300969),(1730,1540282755446136851),(1737,38386973832966430800666646),(1739,70125630574459423940616337),(1742,13909417045358889328681),(1743,1860043277261791305)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2713732,get4 s2713732 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2713732 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5526b6c3110519 0x28fc1064d6f845e 0x35c62038384947f 0x35ae47f81971ad5) (w 0x246a6b9c0cd13cd 0x2afc51f4d758cea 0x7dc116888d164a 0x1d42cb8a3f83e6)) (q (w 0x35ac48c4b25832e 0x35ae30786190c2a 0x1caa6bfc0d30f59 0x1f6a6c1c06900ba) (w 0xc5a6c3c6f901a6 0x14fc136821f0d1e 0x16546468ac30512 0x1fcc29f4d89832e))) (q (q (w 0x362e42c828c8fe7 0x7dc0f9822d1b12 0x16540cb85591b06 0x185430c881f1202) (w 0x170c2ab4d899ad6 0x1a046b54d8d8cc6 0x268c51f4d899b12 0x188464e4a3f832e)) (q (w 0x2f165e28d6a993b 0x18f46c7c68d0965 0x2f142ca81971002 0x36246b5847108c2) (w 0x365634787809b23 0x1dda6ccc61510ed 0x8326cdcb63078e 0xa1c146826d0322)))) (q (q (q (w 0x23da6d1c8591b43 0x96459f4da58c2a 0x2cfe0648c6e84b3 0x24726d3c0730edd) (w 0x32463786150cf2 0x1a3435a8da51b32 0x28540b98da69b53 0x369430a881f1122)) (q (w 0x33bc3468da90d6a 0x2f146b58d911b12 0x2edc4fd83628d6b 0x1840368a15969e) (w 0x167c5e286b5147e 0x205a35acd6b1b22 0x185442e4bb781a6 0x1a0442d4bc58d6a))) (q (q (w 0x1ad635a8bc50c1e 0x2f163d2830b1089 0x241a6b5c61911fd 0x358c47a4d898a4a) (w 0x19cc48d4d638c1e 0x1e5c0648c6f1b23 0x358e30789191ac6 0x358a337c5db0cdd)) (q (w 0xb2c44788750c2a 0x1ad44ae8cef0586 0x317a6b1c1cf0c1e 0x1a0c42e4a999532) (w 0x358c42d88510c2a 0x19c442e4da78c1e 0x369c637885f0c2a 0x1df406482d1108a))))) (q (q (q (q (w 0x210c0e786b512ba 0x358c307885b19de 0x1a402e836885a3 0x15642c88a3f1ad2) (w 0x13ac6aa4671832e 0x16cc1b985448d6b 0x35562988d6899df 0x20626b1c1971ad1)) (q (w 0x46964da78a62 0x31346a94da9841a 0x330c1388937084a 0x278a423c1bb108e) (w 0x106c1d849e381b2 0x1492661c3d907ba 0x185448c4d538b86 0x36b608a88b29b57))) (q (q (w 0x1ce26bfc0d91afd 0x152a6d7c0d901a6 0x8b40e64a839506 0x394075872a9b63) (w 0x36d62ca863c9b67 0xac26dbc15f0fc9 0xe2c1eb4db9867e 0x37c3854dbb808e)) (q (w 0x46409b4dbd81aa 0x354e1c58d529b7f 0x223a6e0c68711e9 0x10c41db4dc38d12) (w 0x371e696820c9b8b 0x1bc3f88c2d1afd 0x34c06c8722985b 0x27e039809e9b93)))) (q (q (q (w 0x1c3a6b4c1811ad1 0x10b62ec8429085a 0x2fc2564c4371591 0x69454242a5854a) (w 0x172c2924dcb8716 0x373e03989589b9b 0x216a6e8c68d10a1 0x24bc2394dd38c3a)) (q (w 0x25e04b820c925f 0x1f826eac05f020d 0x67c2a04dd7819a 0xfc2ad4dd986f6) (w 0x20d42b888ec807f 0x15c4519880e9bb7 0x15840c081870fd2 0x1ffc03a89a29bbb))) (q (q (w 0x175e2eb85569347 0x35526efc5710f1d 0x3c3854d55832e 0x25226f0c0130012) (w 0x183c4474de38192 0x37326f2c6810d12 0x42eb4dcd8732 0x23222ebc627041a)) (q (w 0x2a026f3c5810b06 0x17344874a8184aa 0x17f45cd4de98bbe 0x37ae317865d121e) (w 0x832644c5cb1911 0x59c3da49f393e6 0x318c109853e9bdb 0x1904271865c8427)))))) (q (q (q (q (q (w 0x354e0d28d5289c7 0x333219ec33d16fd 0x2e6c1064b7f871e 0x37be2fe8643199b) (w 0x30e26e9c6811ba5 0xb0457b4c398af2 0x16f419c89f29be3 0x7046dc45bd8cba)) (q (w 0x111c041841293e7 0x104e2dd837309e6 0x117a4f9c62f13e5 0x26f417780bd0992) (w 0x15c45940bd84e2 0x26f60138b308993 0x1ff2546c4911519 0x9ac6a347fd8c5a))) (q (q (w 0x332e15a8cca9663 0x33ba6a3c0db1afd 0x160c6e64cef8b1e 0x26e28e809a9aff) (w 0x257a6dcc2c5199d 0x61c6b4495f8932 0x2e6e3178b9a9ad3 0x35da644c5831911)) (q (w 0x18ac4c44d778ad6 0x33562468cd49313 0x1eea068c35d01a1 0x216445a47bb8c9a) (w 0x2c961648b24916b 0x19c26d1cb4f1b45 0x2f6c6d046718592 0x20ee5a7883a9b43)))) (q (q (q (w 0x2b8204cc00b0131 0x17542164ae1869e 0xd2e5a7834a885b 0x35320d6c1ad1841) (w 0x161442345d5969e 0xe361c8838c908f 0x2602507c5a5141d 0xf2c6ad4c218622)) (q (w 0x11a42048387079a 0x68c5ed826d041a 0x14ec63680030436 0x180432e860708da) (w 0xc4414684f1050e 0x2661f780988797 0x30b21c6c3610719 0xc0c2de43cd81b6))) (q (q (w 0x18c02b870a8607 0x2f6e20d85548b7b 0x3572616c39b07ad 0x10944ed4c6d8a0e) (w 0x34c463b884713b7 0x23d40ba8796908f 0x1ef263bcde50d02 0x374c17c8d3182de)) (q (w 0x23d463b8de50d02 0xf6a63bc68110ea 0x1a1c63b4d4d80be 0xce456686a098ef) (w 0x3246378dc08d43 0x31dc6f287971236 0x104c43e4d5d8d02 0x241c0bb8d7f0eda))))) (q (q (q (q (w 0x138c4f681a50356 0x2c9441e831f0622 0x31dc6ae881b1ba6 0x13e430c88ff0b62) (w 0x34c46f286811236 0x1a046e086811bca 0x10b45d48de88827 0x15e429885250f86)) (q (w 0x5bc1c589070f7a 0x6944f28473123e 0x25c44f688ff0e86 0x31bc3f080c30c32) (w 0x374c1a7881b1296 0x232463b831f051e 0x23d427c8de50826 0x1532209c6811236))) (q (q (w 0x2c960d582930e36 0x247a209c6870825 0x19cc20946ab8d56 0x31de08c81508827) (w 0x35760b781750ee5 0x19ba6e6c6190fb5 0x34fa337c51d068a 0xadc1358b31146e)) (q (w 0x18c0844d3f9036 0x379636a82989ba7 0x2e5a6f4cd470215 0x2e5e15b826b01b6) (w 0x373a6b7cd6f0e1d 0x6cc0fa4dcf889e 0x2274180888d189a 0x37d618f86669be7)))) (q (q (q (w 0x20e26fbc88d1b41 0x2e065c088370ac6 0x37e641a856b11dd 0x104a6efcddf0ef5) (w 0x354c3334dfb8c1e 0x24b427c86a91426 0xe126a9c72d0e7e 0x354a1e0c3c10806)) (q (w 0x31a461c4dfd863e 0x158c4854c698a62 0x158c42a4dff9206 0x380e3088e0190a6) (w 0x170c15883190ccd 0x30c2ad85250c0a 0x1cfc35484750716 0x381627c862f125a))) (q (q (w 0x1aa423a802f01a1 0x1cb449684f91bfa 0x225c2c5884681a3 0x158c3c8458b857a) (w 0x2d8c6fb4e078f1e 0x158c4094e0980ea 0x158c4624e0b901e 0x15a447d4e0d8ade)) (q (w 0x2b12706ce0d1186 0x60c0c388230b92 0x2d8c6ac89a48b93 0x268a562c2050b9a) (w 0x2d8e2b0880f0ade 0x3c009800906d1 0x2ede06c8bb69c1f 0x23b2708c61b11fd))))))) (q (q (q (q (q (q (w 0x115c5334e138c36 0x86c32a8c4894cf 0x86e1bb89d50a7a 0x2596298857d12c9) (w 0x312634081751b81 0x1e5a70ac6811079 0x31266248e178d02 0x370a70cc4571315)) (q (w 0x210a624c6811892 0x18444224e1b8c22 0x387e308884c9c3b 0x38860c281830559) (w 0x312434481751c39 0x3896308877c9c47 0x3122711cc491c46 0x312671186dd0c22))) (q (q (w 0x4640a184490151 0x389e04981549c47 0x15f44ea4e298a1e 0x1074057457d8a62) (w 0x2142715c09302aa 0x5d44474e2d8c22 0x8be117820c9c5f 0x2052718c68111e9)) (q (w 0x320a40ac1bb0c5e 0x1ed2719c4df09da 0x297a71ac4f102ea 0x229a71bc5310332) (w 0x388a453c36906ca 0xbec3634e2380fa 0x3244d442f385e6 0x23d2363c4f905f7)))) (q (q (q (w 0x161c52e4e3982ea 0x38ee2c28dfc94bb 0x11e271ec6730f35 0xc606782970062) (w 0x36324b9c9731509 0x23d26c6c5f50bfa 0x4c1b14e3f8c22 0xe0c1be83f7001e)) (q (w 0x4c1b3846c9c83 0xfdc007800911ae 0x16140dd8e0491af 0xd861b084729c87) (w 0x197271fc6871c7d 0x11545184e458bbe 0x3902518c4f10c82 0x13b45024e4788aa))) (q (q (w 0x8c0544e4989be 0x302725c387004e 0x641ae86970d66 0x2d605a84748033) (w 0x235c2a8842b0a5d 0xdfc01383830892 0x1284234845508de 0xaf406a8ca48183)) (q (w 0x36c4e187d88893 0x1ace04680a88d2f 0x3a4e1c0691ac9 0x1b72652c403083e) (w 0xb5464e46dd9c7e 0x1b7634086dc9acb 0x35ee2fc85fb1af5 0x16c41bb858f190d))))) (q (q (q (q (w 0xb4c1668844990f 0x137c22a84669c7f 0xb3c03a89b09c9b 0x16c42bc8c689363) (w 0x1da421b88c498d3 0x5344e881549c9f 0x203a4e8c0911c56 0x18343ed4e2b8c1a)) (q (w 0x394e30688869ca3 0x232244fc935113d 0xd32028c76d00a2 0x1dd272ac1fb03fe) (w 0x334272bc0cd0192 0x137c6424cd1871e 0x157638d855c9cb3 0x159238dc61110bd))) (q (q (w 0x11043b245658356 0x20de30688369cb7 0x34da72ec43907b5 0x1e3a72fc4df09da) (w 0x140c3814e618c1a 0x11b45a381368e07 0x2cd62528b34968f 0x355e0d5838f1aad)) (q (w 0x17640e183a70abd 0x399630d89c69cc7 0x2362733c3f706cd 0x15b46ab4e69960a) (w 0x7ec12a801e9aaf 0x39b602b88169cd7 0x11a408484571839 0x7a737c4a51a96)))) (q (q (q (w 0x34c1b14e718126 0x1294737846f01b2 0x3344a44e739a96 0x353273ac3271293) (w 0x10640f34d4d894a 0xa4c35485490452 0x33ac18f80cf0cce 0x6c05a41e789f2)) (q (w 0x10662788e728037 0x5bc3c787db0f6e 0x39de407817502ca 0x24d4496873f03cd) (w 0x2b410e801e9cf3 0x1d2c6a38154803f 0x108420e84410e9e 0x39ee12a820c9a8f))) (q (q (w 0x39f63b9816d0e95 0xf725e2c17f1789 0x328273fc4a500e2 0x36c6a44e81894a) (w 0x11040574e83856e 0x1bdc0418057001e 0x28e409f898d0232 0x171c09f46f78272)) (q (w 0x1b0c26c45c79692 0x1b0e3448e5289b3 0x357a742c7eb1cdd 0x4a413d4e87858a) (w 0x15c08341298256 0x1b6c01886a48257 0x24b46c283610e6e 0x13e45b640318e5a)))))) (q (q (q (q (q (w 0x11b422b873886c3 0x1f40578e4b00ae 0x9545eb80910106 0x1f943b884f118ca) (w 0x39b2744c7c11046 0x2f5c53589d100fa 0x319406d833f04aa 0x1fb43e4884309e2)) (q (w 0x235a736c7a50eae 0x1dc4744844b0882 0x5943f281771ce6 0x235e3e084f11046) (w 0x2d1a2d2c5a51229 0xfa422a81191ce6 0x208c0b288d70fca 0x39aa46bc7c109e2))) (q (q (w 0x95465a49158122 0x3a260b786c2968f 0x25c443782f91629 0x19cc48184f90d86) (w 0x1cfc3068e890f6e 0x1e8258ac6350e5a 0x1b0c41b8b151cee 0x5d43c747a18c1a)) (q (w 0x1e8630686c30f42 0x84c33085c30be5 0x84e2d885790a62 0x367a41bc6891c39) (w 0x259c6434b1589f2 0x8ac3304e1d90fe 0x39de1bb8e7e8457 0x16c443f8a7d1111)))) (q (q (q (w 0x39fe2b585750d12 0xc45b482b7020d 0x11c02683e3108a 0xefc26884d50252) (w 0x1bbc39b86af0a56 0xd7431a87350e22 0x354a018c88b01fa 0x69470288610522)) (q (w 0xdac01883b503ae 0x14c461c853d0312 0x11d444480c30af2 0x1b046a08473123e) (w 0x18d4396892d0e6e 0x1a7c35b403196da 0xd7473a8d8502f2 0x84c2f285548253))) (q (q (w 0x2db45b483470c5e 0x5e629885790c9a 0xa44094804d03ad 0xdac56481791aa6) (w 0x14c461c853d0312 0xe2c1c888890af2 0xc4239891f08ea 0x1e843268b6d0b62)) (q (w 0x1cfc49687370d82 0x18d439a86ef0e5a 0xd843448c2301fa 0x37ac5b440318c9a) (w 0x312436387c30622 0x247c44485790a62 0x19345b684f90b62 0x13c43c087f5125a))))) (q (q (q (q (w 0xc43448781148a 0xc631a872d0f42 0x1e846fd86891c39 0x13c423741298062) (w 0x1f040bcc377094a 0x329c29e4213919a 0x16c41a3c58f0523 0x2914278839186ee)) (q (w 0x4a4344887f0f02 0x20a2018c7a10062 0xc42b086891cfe 0x62461c40318f42) (w 0x13462528c868253 0x242c6328579168d 0x1f0441187e50ee2 0x184442544d58b62))) (q (q (w 0x262c2ff8ca28d3f 0xddc1a346b78622 0x31a448f8838868f 0x1e8412a86f70622) (w 0x20bc31a872d125a 0x13c463280911ce6 0x1f1c0b787a30fd2 0xc40bb875502ca)) (q (w 0x136638384d88fd3 0x2cc70281c50029 0x14f406887a70706 0x1ee42bc85311bfa) (w 0x1c1e1c7872d0f82 0x1f2c5bc81c51c09 0x3446fe853d0166 0x1f742bc85311872)))) (q (q (q (w 0x1492059c72d0fca 0x17b463289d10466 0x1dc448585f10bca 0x34633984d51046) (w 0xce42f8c25513a1 0xb6440987690606 0x328c189831118d2 0xa2c73643038b62)) (q (w 0x8446a3818b0312 0xc641a98351016a 0x25c45078e410706 0x1904329846d0cca) (w 0x34418185ff0c02 0x11d406181070166 0xe3c023804d0e0e 0x1241db83bf0716))) (q (q (w 0xf7c1ff840107fa 0x11c4326852b09b2 0x1cbc1a786331bf6 0x1bbc49687370d5e) (w 0x5bc0b287350e22 0xc40ba835d02ee 0x16943d085b10fd2 0x1cb439f85270ce6)) (q (w 0x4a40ed40b38c6a 0x11cc1c783b50f72 0x1b043e0831b1732 0x1cfc2d2892d0e6e) (w 0xe3205ac6350e5a 0x319411083951bea 0x30e44098e4f0fba 0x2e640ec81db0312)))))))) (q (q (q (q (q (q (q (w 0xe3c1da84d50636 0x16942d887370d82 0x10c431a872d0e7e 0x11cc39284350866) (w 0x10cc21a86cb016a 0x5bc0b2892d0166 0xc40ba835d02ee 0x16943d085b10fd2)) (q (w 0x18d4396873f0ce6 0xd4c0c681da8167 0x1c1c3328a0f009a 0x1cfc39b86c10f82) (w 0xf840b7816502ea 0x1cb4496891f08e6 0x110459d40d18c6a 0x4a626a87710896))) (q (q (w 0x30e443882f9160d 0x1ae40d881d50312 0x6c1ca818b0e4e 0x25c4507832106a6) (w 0x1b0406886650cc2 0x5d439f87370d5e 0x247c1f085b102ca 0x24b42398475005e)) (q (w 0x4a400dc6350e5a 0x1e8405984b7123e 0x59431a872d125a 0x1fa4018817702de) (w 0x1b2c05a402f8ce6 0x1f0420a84350036 0x13342788e330a56 0x5bc39a8711005e)))) (q (q (q (w 0x1fa4018817506ba 0x19cc2d287a10b62 0x6e31a872d0e7e 0x2742017c0630e15) (w 0x36c53583390b7a 0x319443381fb04aa 0x1f4c3af8e7909e2 0x6c46687af0ffe)) (q (w 0x59431a872d08e2 0x19cc018817702de 0x6e3d084d10a4e 0x321448f8e630f21) (w 0xdf42fc860308aa 0x1de4632846f08d2 0x38642788a250f0a 0x18cc23883b3096a))) (q (q (w 0x18d4396892d0a4e 0x1dcc0bb874b18fe 0x1e1a059c17502de 0x13c42d880b3068e) (w 0x6c0ba816f0ee6 0x14f200dc0310f42 0xdac0578ca70bda 0x9541de83b7008e)) (q (w 0x4a4632838f0122 0x208c3b88a3109e2 0x16c468d82130f82 0x13e427b84710ce6) (w 0x18d439a86ef0f42 0xc40bb816f02ca 0x13e471e801b0a52 0x6e01881750036))))) (q (q (q (q (w 0xc4059c16f0f45 0x1ee453e87ae816b 0x2d42b5857502de 0x16c400d85610062) (w 0x184441340b58f42 0x1bda068c1271ae6 0x24412a8c630622 0x5dc3aa8c6503f6)) (q (w 0xc442080d10f8e 0x2f1c29886731bba 0x16c405a84f119b2 0x3463d0801b0ac2) (w 0xc4422084e31bc1 0x9542e68c630be6 0x1f4c3af8c6503f6 0x3442ba816502ee))) (q (q (w 0x2f1c298853d06fa 0x16c405a84f119b2 0x37742b080310f42 0x5d43bd40318036) (w 0x12d435b8c4881a3 0xa42094c63308e2 0x2d4278812906ee 0x15843d085270b62)) (q (w 0x5200dc0310036 0x77c58b403181b2 0x23ea05ac01b0a4e 0x32aa094c86f1c86) (w 0x5bc46b418b8ce6 0x373c63241b19126 0x1f943e0877109e2 0x233444f816f02ee)))) (q (q (q (w 0x19343398b6d1046 0x247c6a08b948423 0x284c33380cf0452 0x73c729831f17d2) (w 0x1cb439f892d0036 0x84e0c580b50c6a 0x2ce46e484df1cdd 0xf74049837906e2)) (q (w 0x5b43ad844f04ee 0x1d42ce84190f52 0x1fd43e6887f12ce 0x62c73a82131cf2) (w 0x18d4396801b1bf6 0x19cc0d8418b816a 0x183409441b1816a 0x6c431a872d1b3e))) (q (q (w 0x21fa094c18b0036 0x6c60e782bb199e 0x84e3e987c51d09 0x1fc43d3841910cd) (w 0xc0e657875e8453 0x36c18184a51931 0x84a114c229057a 0x5dc114879d09e2)) (q (w 0x4a40d8816502de 0x1cb4496801b0316 0x43205ac0b50c6a 0x4a625280750fd6) (w 0x219c3af82bd195d 0xc0e06d8cae8317 0x219c3af87d3057a 0xc0c3ce41298252)))))) (q (q (q (q (q (w 0x1ea2181c7a70e9a 0x1fd443f87cd0832 0xc6e73a8b6c8627 0x2d400d8671106d) (w 0xc6a1a3c16f0643 0x242a18dc64d02ca 0xe2c1c785e5134a 0x7ec10289590df6)) (q (w 0x1f043b8806f18ca 0x35a42c886730fca 0x13c433987c086a3 0x354c69d435186a2) (w 0x5dc1a8831f0c22 0x1644338831b0642 0x18d4396892d0036 0xc861a383b3016a))) (q (q (w 0x263c421884710a9 0x11c448f8611039e 0xecc31a872d125a 0x2d400d8d690ce2) (w 0x165c1ee43218642 0xd461bb84a500ea 0x1a2418981e70421 0xc841a3801b0636)) (q (w 0x1b6c396892d0e7e 0x43a0f3c6350e6e 0x2bac03a8d4b0062 0xc616787af094a) (w 0x1ffc5bb80850e15 0x338c09f8139131a 0x84c018830b19b2 0x10c41a84031859e)))) (q (q (q (w 0x1334278852b0f5e 0x393421d8c82810b 0xddc2528351088e 0x4a2108c7af0e9a) (w 0x56c0b681cf0576 0x1d7c03e8dbc8253 0x33640c5813f10ce 0xc40b182110616)) (q (w 0xc60d88129010a 0x5dc04282290425 0x79c018816502de 0x24b438880b50642) (w 0x6c31a872d0e6a 0x2160ef88868063 0x21fa05ac6891089 0x19da094c84b03be))) (q (q (w 0xb241e5416383be 0xf2c0b787c08317 0x58c42f88930592 0x6c29386730c22) (w 0x1eba018c03109f2 0x1e020b1c84b0316 0x6c6018818b8d12 0x1cb4496836108e9)) (q (w 0x19340d880c90c6a 0x18d417d872c8363 0x152471d879083cf 0xc7c509866708e6) (w 0x19cc00d879b09f2 0x18d4396873f125a 0x6c40ba80310362 0x165c1bb83d68363))))) (q (q (q (q (w 0x8a60188e608427 0xad41878c011119 0x8a215dc62b04d6 0x6c3bc82bb18e2) (w 0x8a60d880310efe 0xddc0238d010f0d 0x16445e58a3f06d6 0xad4306878f032e)) (q (w 0x1dfc00d86110efa 0x350a15dc0310362 0x332c0dd8c130186 0x6c15a82bb0f22) (w 0x1e6c0d8877f04d6 0xc4308877d0452 0x8a427c8e3c8453 0x184442a42298062))) (q (q (w 0x6c60d88b668577 0xb3e31a89a90e59 0x6c2189c6891111 0x31220d8c22902ea) (w 0x5fc44e40318062 0x5d40b481b10062 0x1e3a018c01b0452 0xc2455f4085810a)) (q (w 0x19c40cb8d630f02 0x2160e78951010a 0x65c3c383770a35 0x39d46c3417f8ce2) (w 0x356c481819509f2 0x37dc339810d18ea 0x383416484a500ea 0x5fc3c7880f10de)))) (q (q (q (w 0x158c2a385610036 0x21fa0bfc0310ad2 0x2f2c1bb81b18d12 0x158c00d8b7d032e) (w 0x1e1a114c0310ad2 0x268c70441298252 0xc8644f872c8637 0xc6e16483b30635)) (q (w 0x1a7a1a3ce030061 0x2ce21aec0310ad2 0x1a2459a8e4d0872 0x62c1bb84a506a2) (w 0xd741bb853d0c06 0x16c401885610576 0x27a1a8c01b068e 0x1f343ad8265089e))) (q (q (w 0x15a40d883770d12 0xd440af81730626 0x158400d8471068e 0x8a4189409f8062) (w 0xc6c0c5409f813e 0x9e4042856f0252 0xc441b85610a4e 0x1b0a042c09f0036)) (q (w 0x21407e8c491aaa 0x301a042c01b013e 0x113c13b83db007a 0x381c3b384a500ea) (w 0x1a7a04fc5611c1a 0x389400d821102f2 0x27c0b782bb0ad2 0x6c018817502ee))))))) (q (q (q (q (q (q (w 0x1e42094c08508e2 0x27c094817f0ce2 0x5d4018801b08e2 0x25c204fc08502ee) (w 0x17344d2838b05da 0x13e4278890f040a 0x64c308885f0f4a 0x19cc2d88d690a62)) (q (w 0xc42b0801b162e 0x27c0428e1b02de 0x58c2b787b682f3 0x1584164831b0796) (w 0x35547308d5504f2 0x5d40b7809f02f2 0x27e018801b010a 0x35a429e858b1891))) (q (q (w 0x16c42988e371aaa 0x1d46f98b1682c7 0x27c2b0801b057a 0x5e60188e0b1c1a) (w 0x37dc4cf81490dc5 0x9ac15a80e5017e 0x18417b833882ff 0xad40bf86f90372)) (q (w 0x37da0bfc5f91616 0xab20c9c2b50366 0x1f6c0c9817f1792 0x18341358b0b056a) (w 0x2c5c3398dff018e 0x383470581791c0e 0x21404f80310036 0x242c2b488cc810b)))) (q (q (q (w 0x21542b4884a82f3 0x31340d981ee82ff 0x65c6388301111a 0x2146b48129056a) (w 0x27c01885610036 0x333c3088b18810b 0x27c0188c49057a 0x37c45341298036)) (q (w 0x64e2b0844916c6 0xcc29285e703e9 0xad466588a70082 0x61c40a41b98376) (w 0x12d461b81b9001a 0x11aa0facb0b056a 0x37dc6cd8777078a 0x18bc0dc84571be6))) (q (q (w 0x7d47158b0b056a 0xad45858ccb0326 0x149c31984710252 0x27c04280310ac2) (w 0x11c404281630036 0x27c01885610036 0xc66c086c88037 0x216343801b1a2d)) (q (w 0x37e443680310b51 0x1a1c00d88ef106a 0x27e00d8e2c8063 0xdac6128dc50be5) (w 0xa9c236822d046e 0x17e419c8659111a 0x3a0c51b82870b62 0xadc1448697172e))))) (q (q (q (q (w 0x9ac36486731016 0x1cd4377872d0e7e 0x4a600d85a90c6a 0x11bc0b1c1671c69) (w 0x12d402a83bb06d6 0x1bbc3ec81290f1a 0xe3c39687351a12 0x18cc23888c10c6a)) (q (w 0x6c2d486c9106a 0x28dc6024129813e 0x9ac15b828919b6 0x6c1c88d168327) (w 0x7d635182f28373 0x64c3c681630371 0x37e42d4809f0252 0x1a1c018801b11de))) (q (q (w 0x4a622a86448063 0x58e1ee803707a5 0x16a20c9c0eb0561 0x74433141b98036) (w 0x1b6c064831f1a16 0x746396873f0e6e 0x2c2c674899f1bed 0x22108c80b056a)) (q (w 0x33c2114c439088a 0x8464058211067e 0x18443c6867110a1 0x1a1c00d8031010a) (w 0x1f64108886c846f 0x19cc47c80c703a2 0x6e431a861110a2 0x65c71641b98036)))) (q (q (q (w 0x15a446083771796 0x18d20dcc01b0372 0x1a1c0dc41d19a16 0xc60188085046e) (w 0xc400d868711dd 0x17ec3028bf08063 0x84600d85a68373 0x15542ab80430755)) (q (w 0x9de00d86dc846f 0xaee32b8cb51119 0x1be215ec31f192d 0x7140c942ed8c1a) (w 0xbce29d828a8327 0x2442188a9b014d 0x310a15dc88d0576 0xa1c10681c3020a))) (q (q (w 0x18043218d8d08d2 0x1d9415d865d0bfe 0x20d44058241048e 0x1340fa42bb8d92) (w 0x76c1aa81a7834e 0x26f402482bb03aa 0x1f643b5818906d6 0xc7c3e1853f0a7a)) (q (w 0x1b242bc85b11a32 0x228401880850a62 0x1b6c370827711e2 0x1cfc49687370d82) (w 0x18d439a86ef0e5a 0x49c00d88350aea 0x6c4608211051e 0x2b5406f836683eb)))))) (q (q (q (q (q (w 0x194c446860914ca 0x2cc4317826b056e 0x202c298886d14a6 0x26340e187fa8577) (w 0x1f6455a819f1b1a 0xc7c3e1853f1946 0x1b242bc85b11a32 0x21415d880b0a62)) (q (w 0x6c3da83110062 0x1cb439f892d03ea 0x20d42ba82110c6a 0x21446082770576) (w 0x76a0fac01b0062 0x15d467d81d5034e 0x91c72d85f2834f 0xdac02481a70482))) (q (q (w 0xc7c29e81890ed6 0x1b242bc85cb1872 0x1b8447888a10a62 0x1bbc39b86c10db6) (w 0x1ed42ba86350e6a 0x7d42788e5f0caa 0x9dc01880850576 0x6c46088350422)) (q (w 0xb6c1e58dec8093 0x1e341a78633051e 0x14ec23741a78036 0x13c41888b551946) (w 0x19442ff81670f6a 0x69c436862f04d6 0x11c4024878d096a 0xc404285310c66)))) (q (q (q (w 0x6c108834f04ee 0x6c6aa809e8037 0x6e3438031010a 0x1260cf83830a85) (w 0x2af449b823103e1 0x9b41b18001041a 0x6a04fc5fb04de 0x6e042803112ca)) (q (w 0x3842018c6811b85 0x3246c940858036 0x7d634088c8834f 0x34c427883110b8d) (w 0xc4042885b0036 0x216340801b11ea 0x8460b781770e99 0x17e40118abd1625))) (q (q (w 0x212118c4690c06 0xc9433240858d0e 0xaee2e58af284ef 0xb34169816f1089) (w 0xb4e16687a51ba2 0x185c17bc68d11ed 0x141c26d852e8603 0x240442488ca8627)) (q (w 0x236a18dc8f711b6 0x10c0e343478c2e 0x2ab21a8c5570aaa 0x36aa1aec5f50bf6) (w 0x6c44143618826 0x8ec1a4438d9102 0x6140c386088723 0xed602182b0872b))))) (q (q (q (q (w 0xf7e4268dfb109d 0xf8600d8dfb0e3d 0x22ca1fec39708f9 0x12441fe43ff8c1e) (w 0x37ec45843fd8a12 0x3c1d64401973a 0x183c70f43ad8836 0x105600180f28827)) (q (w 0x11fc24184c30a45 0x4a62708128888f 0x112607880e906c5 0x1884298857b0aa9) (w 0x11ac25e84f488e7 0x1c4425447588de 0x34c3a944b78eae 0x130e038806b0e9e))) (q (q (w 0x1f4c3af80d3005d 0x4440858c290986 0xfd402185ac805f 0x390427284668987) (w 0x67c5618a5e89a3 0x4c4171831689ab 0x133e26783e289b3 0x542111c2230525)) (q (w 0xd2409183f70a32 0x183c38f894109be 0x82410181fd062e 0x48e06e840706c6) (w 0x48c188860b0e55 0x80e307871e8247 0x5943e88123130e 0x21a2091c7230e76)))) (q (q (q (w 0x23421fbc86b1bf6 0x36c41d45238d1a 0x1a3c0b288808a53 0x14a43ea868d11a2) (w 0x1502294c6250582 0x1e408345498af6 0x169630b8a6c8b17 0x2202294c529109a)) (q (w 0x13fc48f45a782ea 0x37ec00d88d08b7b 0xb0c4398da08bcf 0x19462e085f28c8b) (w 0x194e0c181870ab5 0x1956403862d073a 0xf7e427801b07bd 0x185c3f682cd169d))) (q (q (w 0x19c6340881e8caf 0x1de432bc81b0cae 0x1a5e2d88c388cef 0xbb234fc4530729) (w 0x1c40f81810d2e 0xe1a351c00d0022 0x182c35146af9c82 0x3440446a39026)) (q (w 0x200a35bc1870306 0x182c40f46c38c1e 0x201c1f0c3e10d93 0x18fe31f869e8d97) (w 0x195234fc31f0cc5 0x341f046558b06 0x14fa1f0c0070022 0x19da36ec1870302))))))))) (q (q (q (q (q (q (q (q (w 0x32cc1c343e187c2 0x18a6314863e8dc7 0x202c27384e9062d 0x11ac14582b70246) (w 0x18443f68289130e 0x7f438f8453091e 0x1cec1048181030a 0x48e00680070022)) (q (w 0x7f60c3818115b9 0x48a221c4eb0885 0x1de433b83e10c1e 0x61c0c08d108247) (w 0x206c342881e87c3 0x18fe09186110c2e 0x192c1f784c519a9 0x19de1628288898b))) (q (q (w 0x1fb40c287790246 0x1be231fc1810c7e 0x60413e46858c32 0xc943314187830e) (w 0xc96274846e84fb 0x19da331cb4f0fd9 0x316a33bc181030a 0x3bc35046f789d2)) (q (w 0x1c2e24b89828e0f 0x11b2392c58717e1 0x18843924727899a 0x1cbe25083248e4b) (w 0x1e6204cc50f0131 0x37c198475f8c16 0x35406f873a8663 0x174034873a8ecf)))) (q (q (q (w 0x32cc615846a8ed3 0x10ba3d0c28d0ed7 0x16643d045218a42 0xa1c4ba86070c7a) (w 0x30ba3d1c4a7059a 0xa0425382cd1546 0x17e460c47c58f46 0x346c49947e9894e)) (q (w 0x75a3f5c0c31b5e 0x1fac08680470a9e 0xe3c0d5868d11f2 0x264c2b6897910f2) (w 0x3094466863d14c2 0x1fa468f8ca106d6 0x1f14553819f1216 0x210425382cd0312))) (q (q (w 0xe1a2a7c7a3042e 0x17e468f8cb3199e 0x1e8e25382cd0c7a 0x1b8e25386e31a3d) (w 0x65c0ca859b0f45 0x153e42f88dd0a9e 0x246c42f819717c9 0x1f163108a5c8f47)) (q (w 0x59c61283250f81 0x1a4424f88930c7a 0x5a45728892864b 0x59c35f47e982ea) (w 0x1a442fc889308d2 0x1fa447c849f064a 0x246c3cd8283042e 0x1a4631d8286864b))))) (q (q (q (q (w 0x127c47c81751435 0xe8c15d46bf8f36 0x1fae6ab88cc8fd3 0x9741e483cf1685) (w 0x9b43d0846b1942 0x25d4143863d0c0e 0x5cc4498771058e 0x1afc3cd882302ea)) (q (w 0x217c2a787a3064a 0x246c49088dd1236 0xf264d9891a864b 0x31f21e7c02908dd) (w 0x1084053454f86ee 0x163438044218162 0x153e2a78ca08d7f 0x35643d1c51310c5))) (q (q (w 0x2af42168bf11c82 0xf72216c3770a62 0x3b439c47ff8452 0xa45e8480981ce) (w 0xf24192481388a6 0x14c40de8840864b 0x23342b081790aea 0x21040cc87388793)) (q (w 0xf2646685750792 0x6ec10682e90eb9 0x3a45cd827314ca 0x182c48e41bb8c5a) (w 0x21040cb871a902b 0x2cea38dc8cd0aea 0x247472684ed16de 0x122c1bb89e10c16)))) (q (q (q (w 0xc9446e86350e36 0x209e58e88dc8e37 0x11ac0148c670211 0x20be46e8453091e) (w 0x11fc21484bb12a5 0x904218838b0be6 0x1bbc0ed83bf0776 0x1c6c39b87350d82)) (q (w 0x32cc23481891082 0x319c29d836b0ed6 0x114c247846b0052 0x11c46e8827119a) (w 0x7a40854837905e 0x11ac0148c67106e 0x20bc46e8453091e 0x12ec2118e4083d3))) (q (q (w 0x18b4417c9630906 0xa463381e902f2 0x208c247846b08d2 0x209c46e8453064a) (w 0x18b4229882e83d3 0x12fc3f48e40905f 0x18b441780b90c12 0x114c41181790792)) (q (w 0x36da0bcc5370052 0x114c23580291012 0xf260f4879b11ba 0x23e229bc7311029) (w 0xc9422985370792 0x5a43e043c991ba 0x2e2c34a47c189e2 0x10a423f48098be6)))))) (q (q (q (q (q (w 0x2e242954837884a 0x31cc0554841876e 0x95411e869b0116 0x177427084bb03f6) (w 0x10c4404883712a6 0x2dec3b887c11082 0x1c6c39a86ef0e22 0x1e6c46686330a4e)) (q (w 0x14ec1b58cb303d2 0x209c3b58179099a 0xa41e4882f064a 0x2374229846b08d2) (w 0x14dc47c40ab9046 0xc9446e84530156 0x5e602a8bb48157 0x2db211ec8150649))) (q (q (w 0x2ac24488f902ea 0x193446e81e90f36 0x180405f40ab847a 0xfe01f8bf0817f) (w 0x138400441e98af2 0xe8c544423d89de 0x2ac65543c98c5a 0x2dc09a40ab864a)) (q (w 0x4962608124899b 0xf5a29bc45708d5 0x1a6e22783a100b6 0x205238dc5751a0d) (w 0x237405588eb0036 0xc5409f40ab864a 0x178c2af4315826e 0xd6c136825e864b)))) (q (q (q (w 0x157e16283071252 0x15221afc3f906bd 0x126c4d543f98a62 0x178e2898e408a93) (w 0x1dc6161826303dd 0x11a2105c39d0415 0x180c2a047c189c2 0x128c1bb85931942)) (q (w 0x208e1c18b929013 0x274c4e8822d05e9 0x269c2394827811a 0x11ea41bc5311a6a) (w 0x140c41f81ab0d5a 0xbda066c38f019a 0x8c58848418a4e 0x1cbc614811108d2))) (q (q (w 0x35c241484789d2 0xf941f784f4913b 0x229e2c98c3c9143 0x233647983970011) (w 0x12ec20e84051409 0x23c61be8cb891af 0x327a479c4db1409 0x184c42949218daa)) (q (w 0x38406b881690a7 0xfc0208816926f 0xb4a4a0c60308ae 0xe6472e42d389c2) (w 0x2cf423482d3140a 0x29bc07f89411966 0x2c6c2538d650c42 0x32844ed49518b02))))) (q (q (q (q (w 0x15ec2988941007e 0x2c6c49b8951189e 0x3594310868d10a2 0x5dc3ab4941894e) (w 0x106c2a8c55112a3 0x2e944a84953884e 0x3ee422885101f6 0x11f446b842b0aa1)) (q (w 0x9c502895301f6 0x11a42358cb305a6 0xc002868d10a2 0x27e442287ab1282) (w 0x188453780ff094e 0x352c20283dc81f7 0x109450283ab06fe 0x114c22a803f15de))) (q (q (w 0x1eac07f80fb0c06 0x1884346885114de 0x250400184a71aca 0xec469c40fb8b02) (w 0x10ae30a884c85a7 0x2ac22a8c55d1481 0x21722aec63101de 0x185452c48d78c16)) (q (w 0x2546347885a9283 0x378a457c8af0cc9 0x10c503495389f2 0x235a4b2c5550aae) (w 0xddc397496787be 0x2a341b88a0492f3 0x82e22983c90416 0x27845b7896b11e5)))) (q (q (q (w 0x1224229820b1c02 0x13462688a048417 0xf2426884db08d1 0x1224105817f1632) (w 0x2e4304420b88a6 0x11a423584bf105e 0x2e6298862d08a6 0x1d1a25fc62d0fd1)) (q (w 0x1fa672084d18b66 0x205c05c84bf140a 0x14c441281bd1c6e 0x1fb4425817f0aea) (w 0x392446b482f8ac2 0x2c5c41789e116de 0x23ce0af87c8905f 0x132a4b5c77d01ce))) (q (q (w 0x3904289811f017e 0x235a05fc45308ca 0x2fc47947bb8f76 0x12fc2b4856f0f76) (w 0x6f471b881712d6 0x212c2ba88250ac2 0x122c58c817f0a62 0x5fe417848f0efa)) (q (w 0x214213ac2750bad 0x2e20bfc17f0416 0x39c05f420b800a 0x2fc49387c8817f) (w 0x14cc24488510f76 0x9d442f84bf0a8e 0x1cb439f84530c5a 0x205c0dd88430c6a))))))) (q (q (q (q (q (q (w 0x15e43a081bd1c6e 0x6ee0bf87ed0a62 0x6ec05c8e410f75 0x205c25f85470a66) (w 0x14c42bc81bd1c6e 0x390423541bb8fda 0x6f6229848f0172 0x14cc631860b129d)) (q (w 0x9d60dd85790a62 0x122405f88f310a1 0x16d429e8e410416 0x12fc29887ed04ea) (w 0x28741dd40bf8af2 0x1cd436086ef03ae 0xe2c02a86350e6e 0x2dc41fa81a51096))) (q (q (w 0x151c299885f0f2a 0x1eea13ac5790a62 0x1b122ebc5470a66 0x9f4373820f16a6) (w 0xdbc0ec81d71086 0x105c0d281c50b86 0xeec4898ac70aaa 0x212c01683a900aa)) (q (w 0xdac1c18377102e 0x1b0439f86ef0bae 0x18d439b872d0e6a 0x18b42a3847110ae) (w 0x9d405f85790a62 0xb60bf81bb104a 0x24dc0de8bdd07e5 0x114c3f683831c82)))) (q (q (q (w 0x1df4581848f0c5a 0xb62bc84bf005a 0x30c2248bfb1085 0xeec1c5847f0fda) (w 0x1cdc39a86db0dde 0x1541b5817f0c6a 0x1e940b78850817f 0x182c42e8ce10d0e)) (q (w 0x211434488d68377 0x31fc42841bb8376 0x121a0dec5090a32 0x210a13ac0ef0c62) (w 0x13f43e482750d3e 0x17cc2e184250cc2 0x2dec3ab82650882 0x19cc39f86ef10be))) (q (q (w 0x214431a872d0e6a 0x6f41b584530d0e 0x6ec1bb884b0efa 0x26fa0ddc17f0b22) (w 0x130c1d541bd8706 0x374431427d87ea 0x11f21b7c6230936 0x105e311848d08a6)) (q (w 0x25b2224c5b50e8d 0x146450245d7863a 0x2dbc72446618a26 0x296442d83df13c2) (w 0x296442d84130c9a 0x24400f43df8c9a 0x3744dc401f84a2 0x1b160358c1c8827))))) (q (q (q (q (w 0x1b9e06e866108fd 0x2c5a3a0c3e512f5 0x193452c885b07be 0x12fe2bc84be87bf) (w 0x1aca115c22b0cc9 0xea464a479580ae 0x253c0dd80b48f77 0x18d45a2872c8377)) (q (w 0x1841cd82128fdb 0x114c39888d6905f 0x2bd449b4843891e 0x1e9242bc48f08a6) (w 0x182c42e8ce102b6 0x11ac1b58b2c8f4b 0x13b442586e70716 0x5fc023845307be))) (q (q (w 0x1e9446b848f0f92 0x5fe247845308d2 0x5fe0bf884310a1 0x32cc25d83c50d5d) (w 0x120c6548bd517a6 0x216c3118ae915ea 0x215c247845302fe 0x21140b2885082ff)) (q (w 0x1f2442d89510d1a 0xe0c58b43c581ba 0x24dc247845308d6 0x123c0bf8109078a) (w 0xf164298a5882ff 0x21443198951142d 0x1abe3be83df8d1a 0x198447946e782fe)))) (q (q (q (w 0x5fc3be84531966 0x14242728a048cc3 0x11a425d866110a2 0x6ec41244bb88a6) (w 0x392442a884b017e 0x217401683770706 0x1df4305860d162e 0x12ec373885b02fe)) (q (w 0x114c235845308d2 0x11462a814e805b 0x116076808d04b2 0x2b205fc4e11b7d) (w 0x112c35941bb8896 0x5d405a885c84b3 0x21440bf877d0c16 0xb4246885b0912))) (q (q (w 0x2d64be8988805b 0x21e044872f010d 0xe12044c2e7045d 0x1e620bfc0270816) (w 0x1c7a25dc83f05aa 0x8ba330c0df01aa 0x722117c2df042a 0x18d212ec25d0656)) (q (w 0x106c328432b8aea 0x93c3bb8ac507ca 0x2984577860511ca 0x188416587c50b36) (w 0x236c34388d08ca3 0x1efc4bc87988dcf 0x6c465890111ee 0x1b9e307860d0dce)))))) (q (q (q (q (q (w 0x1dde1d5842317b1 0x1e9631783a10725 0x1a9a412c45d13ad 0x210e1358287053e) (w 0x7044ce823b0561 0x2bc41d5423b8c5e 0x228c21288578026 0x117422d800b0a62)) (q (w 0xb7c14e828690c7 0x3224009429d84d6 0x150429f8409070a 0x18bc05e8ad90506) (w 0x115c2ff80050a62 0x2ee22e80bb08b6 0x2ec14e88630aad 0x215a05dc5310c5e))) (q (q (w 0x155c158842501d2 0xba4324800b1146 0x14c413580bb0c12 0xbac17288430c5e) (w 0x14c431780bb0c12 0x30d410640bb84d6 0x2ec00885310382 0x14fc10f828a817b)) (q (w 0x185446c421f833a 0x2f410f8dc6853b 0x14c431780110176 0x185439540bb84d6) (w 0xa7216fc71f017b 0x117c57144098c16 0x16d41f7828b041a 0x67c6ec853f0756)))) (q (q (q (w 0x35c429e48438006 0x22342d88def1c8a 0x228c2ab80410476 0x9ac31787a5038a) (w 0x1cea3e1c5310f86 0x2ec3e1871f1bf6 0x215e30588b28f87 0x218e46e860f1235)) (q (w 0x235e3ea860f0fc1 0x228a479c6150e3d 0x7044ce85d90756 0x67c6ec828b111a) (w 0x9ac29887c30006 0x71442183648f87 0x155c2aa899d0306 0x2ec13585310c5e))) (q (q (w 0x9ac298821e9087 0x244e2ef853c843f 0x182422f83e9070a 0x228c02082b105d2) (w 0x14c431787a5038a 0xb7c42180bb04d6 0x87c10687c30176 0xb7c0cf882a85bf)) (q (w 0xeaa16fc8430a62 0x228c02083651bb2 0xb7c0e085d90476 0x210c05d826b0a62) (w 0x8ec0c0882a8477 0x1ada11dc5311086 0x1c0400742df87c2 0xba430484551c82))))) (q (q (q (q (w 0x154c1d580410562 0x2e6c61a820d04d6 0x18bc11d82df0a62 0x297c1b142e98b96) (w 0x2de448945538a82 0xba42ad81c50aa6 0x8ec16f80bb0a62 0x67c2a942e98c5e)) (q (w 0x155c2aa81c506ca 0x8ec16f80bb0a62 0xddc48941c58c5e 0x14c411d81c505d2) (w 0x14f42ef8554838b 0x154c0cf8b7906ca 0x8ee31785310176 0x1542ba8c930655))) (q (q (w 0x1b742ef855685bf 0x18bc298823b0306 0x18bc1d483928477 0xe042e5800885d3) (w 0x16c405e439386c6 0x150429e819f0e3e 0x87c1068a0d0726 0x156c2aa86530382)) (q (w 0x8ec05d826b0c5e 0x2f629881c505d2 0xe040048a0d1999 0x87c1b2819f0a82) (w 0xba405d826b0c5e 0x71405e83a30a62 0x6040c38cc48177 0x2f41ce80bb000e)))) (q (q (q (w 0x14c40e282e90476 0xc3c14540bb8af2 0x18bc0c940bd833a 0x21cc0ce8b2e8327) (w 0x5743ce41c18652 0x28dc456834a838b 0x37ec3c5421f84d6 0x5843ec423b8f12)) (q (w 0x390429e430f8eca 0xe4e30b88e88703 0x24622a9c6171195 0x183c42d45d98c2e) (w 0x23646fd88e68e03 0x1f0e22a846a8f4b 0x39041c085bf07f1 0x30fa2dfc57b0a62))) (q (q (w 0xb72208c4110816 0xb7615882a704d6 0x3a0a421c60b107d 0xddc22448a395f2) (w 0xf941f4851e8893 0x1d1c601869687cb 0x6dc42c49138b62 0x200464688b70aae)) (q (w 0x16141648531032e 0x20de2bd8836926f 0x4aa017c957005d 0x18a4364412b81b2) (w 0x3400380110d96 0x183c196865f12ee 0x16c42c7853e8c53 0x5d433e880a8d97)))))))) (q (q (q (q (q (q (q (w 0x9a24a7c1230fea 0x88e18f82270446 0x89e26d84e510f9 0x54a134c0c90535) (w 0x1a8c32b429b822e 0xd8630783608caf 0x1522351c57f1c6d 0x38c3b345498c46)) (q (w 0x20de2a388368ecf 0xdba2aec50d0ab9 0x15e415d436f8a26 0x1a6e2c1869a8577) (w 0x2272453c4a3114d 0x18c45c3489d88b6 0x70619781c092d7 0x5e24b6cb4f1a91))) (q (q (w 0x2d3c10f41798ada 0x3066a580c0843f 0x3042017c0fd005d 0x61404f49779952) (w 0x232c2b48908813f 0x24242b18900830b 0xaf615e891c8ac7 0x65c40280010ee1)) (q (w 0x1342000c531186a 0x8b41a844d186e6 0xcea3b8c5f30aae 0x20fa314c629129e) (w 0x155a4a7c9010ae2 0x189c2fe8a09045a 0x25ee21e842e92f3 0x14c45f981970fe5)))) (q (q (q (w 0x232c2ba883e8fe7 0x8c2f081f692fb 0x65c3f989370a7e 0xb24000853117e6) (w 0x178637389188003 0x1b9e31182cb0e15 0x2384385cdfb11a5 0xacc19482a8926f)) (q (w 0x262630788809307 0x37ec6d2498f911e 0x35c07087fa933b 0x23bc6ab88c0933f) (w 0x2f4c1fc880911be 0xaea404c19f0706 0xd9c15dc00f074e 0x11ac29b840d08aa))) (q (q (w 0x1afc15d49a388de 0x1dc215dc6210a62 0x15540cf81970782 0x1d1c61c85310c5a) (w 0xb2c64e43c18af2 0x26962288be08ee3 0x269e6fd801b11a9 0x26ce41f801b1061)) (q (w 0xd7e1de835f0775 0x236a4e9c4a11571 0xe0c54549d78c3a 0x24643078b0f11b6) (w 0x2c7446d49db9082 0x132a4f0c60f161e 0x3162265c11909ba 0x2172502c45509b6))))) (q (q (q (q (w 0x24d46734a098c22 0x201412b81ee926b 0x217212bc2c3032e 0x20163088b0f032e) (w 0x2c3c42e859104ad 0x2242507c81f0c22 0x57c3f14a1782ea 0x360c61b8ab8943b)) (q (w 0x2c3a518c9d300ea 0x217642e8a3f833e 0x52c10a821d014d 0x24243bb8b8303da) (w 0xa5466881a50632 0x17ec300826d052e 0x247425282891196 0x23a43078ceb11b6))) (q (q (w 0x44408380c301ba 0x2b0c14681770ede 0x1b6c41f881f10ba 0xc396892d0e6e) (w 0x5dc3b7414b84f2 0x52e0a5806303db 0x1a9a10ac4990825 0x1cac08b845d01a6)) (q (w 0x24c046820d150e 0x20c040881f0122 0x36746a08222843b 0x232c543851311d2) (w 0x1b6c488844f0882 0x9dc122892d0e6e 0x2a0427b872d0e7e 0x13dc1aa891d0cce)))) (q (q (q (w 0x53448b8319068a 0x207c09681330106 0x1cb439f87370dc2 0x1bea111c09105e2) (w 0x1cac47482f50716 0x33ec08a84f716c2 0x904116814d02aa 0x24411180a7163e)) (q (w 0x1b8440f82f110b2 0x88e3f189e30e6e 0x4fc11182830055 0x2a1a122c4050806) (w 0x8bc0a644138882 0x9142098119026a 0x18cc40f810705b2 0x29c147834f107e))) (q (q (w 0x2a631a87e30152 0x834543819b171d 0x4fc39581170232 0x207c42c8945026a) (w 0x23404980911412 0x2164504422f8fc6 0x18c3958115026a 0x234048881f045e)) (q (w 0x183c48c422f8fc6 0x6640fb42459082 0x197c51783608333 0x1fe452487988827) (w 0x159c2b689011196 0xd8412288f7107e 0x240405d869888bb 0x186443b845d1212)))))) (q (q (q (q (q (w 0x216408b813c88bb 0xa41c2816f0f7e 0x12bc1068c3f1872 0x2a9c2e68c350bbe) (w 0x118440f8c4f0a62 0xb341478c6f15f6 0x91447b8b3f0f32 0x26ec3b7466786c2)) (q (w 0x15b446584af02ee 0x30c16686671212 0xd8459f8c6f0f32 0x291c12288f70ac2) (w 0xd8430c89010d32 0x1174209891d107e 0x11761d58bf08827 0x1a3c44886671451))) (q (q (w 0x160434c8679123a 0x2242333c90906c2 0x23dc517868f167e 0x90a37dc361048a) (w 0x12bc085424380d6 0xd8437d8799059a 0x1aaa3fcc0c30d32 0x104c3fc88cb071e)) (q (w 0x104e41f86670356 0x2a52355ca4706c1 0x2474465861f095e 0x104c3558c6f1266) (w 0x20fc12288f71452 0x1bec3cc82cd0cce 0xd82209c69906c2 0x104c27c891d0cf2)))) (q (q (q (w 0x28a2209c24511ee 0x1f8a333c3610b1a 0x87c06d869982ca 0x11c4333863d0966) (w 0x1aac1a7862508c2 0x104c43b8a590572 0x199e12288f706c2 0x12bc37dc1750f31)) (q (w 0xae433385990c7a 0x189412288f714b2 0x1aac1b0841310ee 0x163452742458c3a) (w 0x104e15c863c86c3 0x91630e82d10489 0x1b8a333c0d50dd1 0x20342fc8195199e))) (q (q (w 0x77c2cd88b714f6 0x91446d82c91082 0xb2445b8b0e8d57 0x3412374c6ab1232) (w 0x1ba416481df1462 0x1aac48c824511b6 0x1ba64e9810a8d57 0x1fe605d826b10c9)) (q (w 0x2b242ec16d0edd 0x10c42368e6b081e 0x1bac1dd83bd06d6 0xa9c1c782351b3e) (w 0x1fe40e084f91212 0x9e440f887706da 0x115c023897d1196 0x2a4c128826f10ca))))) (q (q (q (q (w 0x15c031872b1302 0x42c252810710ba 0x1ba447b824511b6 0x5521b6c7bf0d56) (w 0x7c3ef809107ca 0x19fc48e894b0fc6 0x2a4c238881f0862 0x14ac1b58726877b)) (q (w 0x1cd43778711077e 0x1f7c56643bf8c6a 0xefc27b84fb0fc6 0x28dc549836d077a) (w 0x1cac22b826f1302 0x11c42e806300ae 0x1294465897d020e 0x207c37488f70216))) (q (q (w 0x1aac3df824511b6 0x2464253810a86db 0xdb612288db06da 0x32d21dec68f1231) (w 0xefe12883bf0862 0x390421f80950159 0x24c448440ad89b6 0x2b447b84fb077e)) (q (w 0x1dac1b589bd0a76 0x2c4c22b853704a2 0xa24551872b00f2 0x207c0a08aff10ca) (w 0xdb4061883f08e2 0x30a446586ab12fa 0x236c74383051526 0x2b60888047048a)))) (q (q (q (w 0x94657a86071545 0x44405687e313c6 0x2b61b6824511b6 0x1b6c14b81a50649) (w 0xeac0dc86350e6e 0xc4be84711142 0x334448486050bf6 0x9ac43b88cb107e)) (q (w 0x11b41c18b0c8373 0x91446d86070372 0x2b4458741b98186 0x274c1b686ab0372) (w 0x199c43b40ad815a 0xa5e4a5891c8373 0x278c3f181b90cfe 0x1caa056c36d015a))) (q (q (w 0x12943f78c0b1852 0x6e405683bc8373 0x2b6355824511b6 0x1f8a0dcc9e30d31) (w 0x1efc08589e302b2 0xdb60b787be864b 0x45434c43bf9122 0x15c39584570d4e)) (q (w 0xefe1df889103da 0x103e03180570e55 0x13840d28d7f150d 0x13e40b487bf0ea2) (w 0x23dc1fa80c9123a 0x12741e3887711d2 0x33dc05d8811163a 0x19c39581a108ae))))))) (q (q (q (w 0x1a6c26884490afa 0x24244be894f06ee 0x1efa2bec83f0ad6 0xddc61984e102d2) (w 0xc6c1eb8399150e 0x11841bb84d10afa 0x15c42ba894f0ac2 0x25f4227856b1212)) (q (w 0xc6e3cc8ab9107e 0x236a2b8c39d1b2d 0x15c447482451cee 0x253c2b0844f0636) (w 0x20fc2b5890912fa 0x15c622a8ca08637 0x90c1ee8439150e 0x13441bb84a515d6))) (q (q (w 0xddc2f487468afb 0x15ac484824511b6 0x199e4a7897d107e 0x9c4324845518c1) (w 0x2e6c644820d150e 0x1124298881f0c5e 0x5cc3b7427189a2 0x236c2be87990636)) (q (w 0x20fc2b58909048a 0xc6e2b0894f12fa 0x281424e8cfd150d 0x1344333831b11ee) (w 0x158412288db06ee 0x15ac484897d129e 0x31b907e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,41875387958250414159347209380245553305),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(12,25388475337673277540737030),(13,139102516093015),(15,515044718680813029445344657553),(22,118211795648564),(23,55616232946437636764188688),(24,16979525696),(31,609136625549358428175966994583),(34,36890438091371539232572340068531896455),(36,8707894651364685815941),(40,9150485859658302169097),(66,9335079439123485098071),(67,68009936441001549558292612),(68,860284847150874779),(75,6862963503626974257287),(76,8301967165713808564359),(77,1148531716178305178),(79,38552297673989447882213834889935224964),(80,113260906135695),(84,1544881232060343651681313779501575200175749549799466524702),(85,139649050722388),(86,623980117259845120836682874967),(89,756690505815302184),(90,77078245372370848803291298),(92,4685803661178187157829537433280644),(93,127008962437301),(94,1139536611954278573),(95,986405427054092428),(96,8302025742195576938629),(98,1396149973036556313),(99,572004985794191385),(102,41874089626512513956416921353924829215),(104,756688306792046632),(122,963857191877664901),(123,963870386419859607),(124,125354526810136),(125,75264155626138406883614772),(137,1121523314164293729),(145,12886237208),(146,995397782834733202),(148,1148538315798208669),(149,828749752879423623),(151,1026920227353051161),(158,923346238124040346),(162,8228238736214193266828),(165,34439442473982314113744024794341306895322478813239),(177,8560262142083443753095),(188,89464311009554755215458329),(189,32038895664264827462058000),(190,1139534415213011097),(191,116561655931021),(194,9298194951023394496617),(195,127558718431395),(197,139098421985304),(199,623980117149097099099533393950),(201,8523251546600273862791),(204,70126146975193350909526149),(208,810742502202318980),(209,1026915284316102788),(211,38386973832966430800666649),(214,13208337187765825708079),(215,10847144907794660253702),(216,139101643276352),(220,76167972019524312951955521),(221,923334690366144652),(222,1031443076353794181),(224,8449478085502700003490),(226,711654507393810457),(227,819750800968704134),(228,7010605008561659625614),(229,1035923583082487942),(230,1035927981531652230),(232,4464580488032411901977),(238,38387453493357689371549721),(239,8265100717857529208985),(240,1035941177416278159),(241,38387195238940657437827097),(242,4685968447312595968073),(243,4464580491881843449881),(244,609136323244116548223835111575),(245,138552827387990),(246,1134986279256858689),(250,139101643669576),(252,977398225181523992),(254,139103590449315),(256,609136019684333933426464112808),(257,954843394345042041),(259,67704494910301063121977368),(261,571997517233665424539738456211),(262,102266259734690),(264,85771571437633),(265,69218862422772157221511304),(266,968384431474811025),(268,98967322140813),(269,626472924070994128540091883688),(270,41874353377075499425344245589978677372),(271,9076662876560906690710),(273,282127912802614978388307400501068407462849217682546718),(274,1720444882952527919),(275,9150598491986426708088),(276,119860794826885),(277,14094960859603549274190),(279,5111555979539319356373688201977886),(280,574474001812039479450957791369),(283,609138438975003871660595593416),(285,1139528367697231896),(286,995412629462950021),(287,71937838568131166416920721),(289,9298064320797154025596),(290,138546787311701),(292,1396185707433091110),(296,65289853400927223210385541),(299,70126147015728496335175842),(300,7563881222285657440391),(302,477898356109135971996419629198),(303,106115355779234),(308,3210048754887929675801),(312,623991906020796510521250996348),(314,8191322758108935544991),(315,1720444882952609847),(318,9408879935014238273736),(328,8707908163813305393348),(331,9372080964726109429791),(333,8191210155471250104462),(334,136353669947512),(337,68916889154720540321357977),(338,40878608940755437874414784485063458950),(339,855785096552431766),(343,828761848849604741),(349,9187519006129992007815),(350,1022615248536987143355796742169),(359,544992735825420310),(360,92914571714612),(361,38219787826193520468763713548881821830),(366,5030646706240392600735480630411414),(367,4464440867097980248089),(372,8560329705974398378119),(373,1108009767241474203),(374,1026900988382969977),(377,8744788123567508594866),(378,59847953106111429574983815),(379,138555176222816),(380,1139511323186667673),(381,1860038328989442073),(384,138555175993397),(385,455613017328971890674704285712),(391,1008893187614048321),(393,8302021240249244057759),(394,76170444067904166254846092),(397,9297915686064854212695),(400,1697904892637011999),(402,623987068583195313313076445249),(404,869299743725289634),(405,206716306792489),(406,1148524020670759074),(408,9408663735840825090183),(409,1148524020133961878),(411,869298094323679385),(412,860288145685758111),(413,1148522920622260386),(414,1148522919883980959),(419,138552692867125),(421,76775866208405513500532886),(424,609138438975003871658447847592),(430,9113547359708362563741),(431,6653432566578965862610439078215684),(432,1135044010932404277),(433,887298196832829572),(434,896305396087570564),(435,950348591616016516),(436,124804368744580),(438,1134992876326625345),(439,1121516718168203417),(448,71335183677961896652873934),(450,954875284611965060),(451,1026932878649892996),(452,1026937276964839556),(454,9335016377178527531072),(456,9372022455321329352886),(457,138552827101237),(458,137455463973027),(469,963883583378350214),(470,8486484173537817460935),(471,1035945575462789254),(472,1035945575865442438),(474,74356280566225577106915463),(478,138551418126456),(479,41875002495894112426573112519408189537),(480,589330793846625478553500041397),(481,74356059178275094828253334),(482,136904499953716),(484,8523409190731657134287),(485,1139527816062607517),(486,5131994374424140835062396730089526),(487,990910679572848773),(488,828755250437603461),(495,136901277679641),(496,125908377215139),(497,15053020595190753755202),(498,1144037465621446861),(499,923326993851793540),(501,9297992278594801811480),(502,932334193106534532),(504,9408663735840623763606),(505,986377388634980484),(506,140203236565190),(507,1139528367697477686),(508,1121523316177797284),(510,9076811512392852299977),(511,1116972980930379861),(512,9335034403677772824780),(516,16644735101),(519,9297848144166682435708),(520,1121523316177870989),(521,9187586561773535682741),(522,6715326495144419672197),(523,1121518367436087494),(524,76472417308913291784069273),(528,932341889620869256),(533,116560313163828),(534,184100887993010416706051318390462495374326121647751305),(545,8302034751047589240989),(547,5152341173534668555024111376777366),(558,40878466961410820634118651451989622918),(559,981902380739747986),(569,1121527164602982598),(570,76170591749961291077812380),(575,999917878962077846),(578,1013428127551529110),(603,6641516992599805034512),(604,125358553669716),(605,9298280511169976664088),(607,127008962699471),(609,140203236565127),(610,5152356036976606814653965145800890),(612,74959046177398833338679416),(613,75566165760667020611018909),(614,846763051743076492),(615,1010196854899879905402200621122),(616,127008962617545),(618,8560320691626237665413),(619,2150173130585465956269840052797468),(620,9298154414233064145051),(625,1139540462795194525),(645,959367336615452819),(648,77078171589914098054824056),(653,1139536613296603300),(656,5152321366493966170438770516803726),(657,136903425523796),(658,1071984270166769830),(660,1121512867729973332),(667,118761551593619),(676,1121523864993964185),(679,574473397201542202149601345668),(680,272377942209160293484603891737),(681,138551887462453),(684,1031423831812808851),(686,1013428127954034847),(687,7121298995897762554009),(689,9298194966416557285481),(690,108202661339699891323461673),(696,1031444725688344777),(709,495231632500649524884120060036),(721,869298094323564697),(722,136903425425461),(723,954868680629059609),(724,16979329088),(725,1107989974287311011),(726,140203236565158),(734,12618144960200965808201),(735,41376907172466382389112919395623305348),(736,1135037413527748780),(739,564567156693426008650593665181),(740,127558852305022),(746,58035486826500206619902108),(747,93695551342177160307925014),(748,138555109081141),(750,1144045712428351662),(752,623996737775872689235774636056),(753,69219231389185426411004063),(755,1139533859148005463),(760,5152286701149666038393783142457480),(788,1148522920622260345),(795,1491011),(799,1335320),(802,869294245563146402),(805,1144052860663316666),(808,2810232855801530446327840670742838545204093025),(809,1108013067185733795),(810,127007083225174),(811,10939998310),(816,7822243730107432730708),(817,12349366324),(820,138555311210687),(823,9408965512752537133215),(824,16711442556),(827,106115020120217),(834,1026900988382969941),(837,116010826244260),(840,1121515616844816562),(843,139103724937380),(844,1134993975838253121),(846,101167352160420),(847,1720444884026400823),(848,549700692145365843257385468049),(849,1040457422299537541),(850,1842008532686258180),(851,945855437886111891),(852,1540300898059345990),(853,76169005118270430065426519),(854,188570405363750),(855,136901278498868),(856,1860034478551121945),(857,7674561686727914750087),(858,9150598491985956544632),(859,9076843046386605293731),(860,3350823),(862,19932323944),(863,1121522216464916676),(864,3547433),(865,14228414585),(866,7785431311701242953865),(867,15237582615368918556697),(868,16912769145),(869,1139536614974365860),(870,106115490046133),(872,8449437548707872874653),(873,16710631477),(874,3137847),(877,3547447),(878,129757943210147),(880,3547457),(881,75264044945690460454854788),(883,1121514518205604009),(886,3481929),(887,3514697),(888,3187055),(889,1139531116677685405),(890,8523364128893101547655),(891,123709488275613),(892,1026900988382969956),(893,1134990677303369793),(894,6494042135699504857224),(896,136351522136116),(897,572004986129932319),(898,616568497062287803831024361497),(899,549710363957796167558068674705),(900,9371954918371362455710),(901,1139536064278200407),(903,628940642424331266672783704206),(905,257515709381291302889053274120),(906,3383655),(907,3449191),(908,3481959),(909,89464975092337560468619289),(911,954843394345042004),(912,76166975773729545813131288),(913,864771401797632064),(914,616563963369035775440288284806),(916,4990042272347147856988088550359193),(917,1134987379439861884),(919,1013427027301343385),(920,1139534415280120018),(921,4464580466589988847624),(924,1143994578694602878),(925,963850593599782998),(927,3383679),(928,1144037465621373086),(930,923334691171475592),(931,129757876101316),(936,423386197419933718),(937,657604719426961424),(942,7932955736241568268438),(943,138548666638360),(947,824242854582845526),(948,7895967656007152246870),(949,8597155632980245938341),(952,1121523315305259177),(955,631424986976031819071848169606),(961,1121500773102297223),(962,684627416702812184),(969,9187509997278986576008),(970,7674561691126296838279),(975,959382182840967301),(976,576945348160505239364223566005),(977,9076784491345179041942),(978,1139547059529613432),(981,1121523865061089433),(982,819735405523927094),(989,8523368657784918950023),(992,986407079945846941),(993,120411020501188),(994,1121523315104096440),(999,1139534415213011140),(1000,711649014467035166),(1007,869299742987010207),(1011,1400689310483095607),(1012,8523427206229543993549),(1013,628933990896997336276363714585),(1014,572023680109625406),(1015,65289853477490068022427795),(1017,574474002144062851231320973444),(1019,1035908187637710950),(1021,1008886589873487968),(1022,1071983720276877513),(1023,70125741290952663082532997),(1024,135802035544228),(1026,1135000025903890553),(1028,41376866595266262354723307043678396441),(1030,9187523500931043066009),(1032,1031445275242807497),(1033,1121514519010779269),(1034,139654889193593),(1035,810728206269186100),(1036,140204444541154),(1038,1040449724912705683),(1040,1121523315103957145),(1041,69218862224589580804358277),(1042,9076816018189959184531),(1043,42207532655818064186521871503011676295),(1045,1076487869660151972),(1046,8449581680390435315848),(1047,69218862422775455957721223),(1051,1121527164602982526),(1053,9076626847213997514902),(1056,138555177050236),(1057,138549740380200),(1059,68010047306130620176113817),(1060,1031448024021803144),(1065,125356406186036),(1067,1116972980930379901),(1068,851279847053607069),(1073,139654621462654),(1074,8412544059460740776073),(1081,869298644079460514),(1085,1026939476592099475),(1086,1117012568181407864),(1094,1139514621721690274),(1098,564565947324812474809859645590),(1099,7268841412844082880644),(1100,9408663734191356371094),(1101,9150409303414520447096),(1102,9076770979995400216723),(1103,1860034479222349855),(1104,1135030266232430748),(1105,9076622342513583448217),(1106,125906363785385),(1107,9187509990133973196998),(1108,65289853509024612403519621),(1109,77075810226509984157679766),(1110,77075810226508334890238102),(1111,572008833883758614),(1112,981901280825409620),(1113,1116972980930379896),(1114,77075699505508196780597405),(1116,7969880750134456926341),(1117,77075699519013497903227025),(1123,68916815471344631917691080),(1126,8043748802220925706402),(1131,136353670217758),(1138,6789217068525882196125),(1144,1031448024223228109),(1145,954843394345042045),(1150,75264155684704446714396840),(1154,75264155698215245596508328),(1159,76473265944715673285705885),(1161,9335092958719869878472),(1162,7674764365205096071313),(1167,1540287703718486089),(1168,14130777965446639697951),(1169,9076653869361651949718),(1170,846777897163497605),(1171,1720444883153903647),(1172,869294245831483545),(1173,9408812373322977894601),(1174,3383639),(1175,180875971715142),(1178,20871848040),(1179,1139536064413335652),(1180,188579062997086),(1181,138003475005653),(1182,3468379737512246435871),(1183,9408839395470833500310),(1184,136901277950004),(1185,58337607600936672474448031),(1186,846764151657357452),(1187,689133764974657566),(1188,4685896380920115945503),(1189,69824827285535),(1190,972894631594893445),(1191,9298185926231953711209),(1192,106114952658996),(1193,4685909891718998056985),(1194,8006751685094735937600),(1195,977347095474798616),(1196,7674633757517367353480),(1197,977365239832772680),(1198,833250051756556328),(1199,8191322753158112985223),(1200,9408668240540568117398),(1201,69823657410009289765077124),(1202,609138438975003871658649239729),(1203,117659824758836),(1204,8523368657784919367830),(1205,7932955736241568268447),(1206,9372053976120137523350),(1207,1013428127148531847),(1208,1720444882952658999),(1209,846826251026898296333595844695),(1210,135802304004277),(1211,609136020532996765652469620886),(1212,631425288912419899384035377314),(1213,8781663611061588770958),(1214,9298059825442387337321),(1215,7932928714643804070023),(1216,103366442524819),(1217,609124836751527081486377599138),(1218,7933005284632488460420),(1219,120960709206169),(1220,116561118437440),(1221,1139529467276443805),(1222,990895282786115731),(1223,136353670496320),(1224,8560262140434176327816),(1225,1121523864859762841),(1226,977365239832690760),(1227,75263565330339594929168412),(1228,972894631259349149),(1229,9150409306713055330424),(1230,123151745474645),(1231,8265109703064537825376),(1232,120960574849203),(1233,4990059615900847858966550470213764),(1234,1013406133157740684),(1235,1139537157682937943),(1236,227055460081686),(1237,9187586561773535666329),(1238,968358042658701342),(1239,1139511873076895901),(1240,905329639316308121),(1241,6198664521646495924264),(1242,136901278498840),(1243,936843839980814476),(1244,972888030699503761),(1247,118761685950660),(1248,125354527137816),(1249,9150346253019401756792),(1250,9187433413538822389784),(1251,1121498015665127448),(1252,138548666081304),(1253,1396185707835744294),(1254,136903425425472),(1255,869298094524981415),(1256,42207532655818064223487422192606650504),(1257,9298172442373052661881),(1258,8560320698775009566884),(1259,138552693194805),(1260,8560262140434176311432),(1261,1135030815584985212),(1262,136899399221272),(1263,711652310518341656),(1264,1135025317087248505),(1265,9297875169613139968124),(1266,3449175),(1267,572004985794191382),(1268,4685936913317500559391),(1269,210560637919270),(1270,572008833883758630),(1271,900803498021822473),(1272,6004063715513162776193889242218504),(1273,8523220018653901873302),(1274,3514711),(1275,2810167),(1276,9187586561773334438041),(1277,1031425481885687955),(1278,572008834085085222),(1279,1396207697866973206),(1280,116558433525784),(1281,116558434115608),(1283,833265998501306502),(1285,139103322169557),(1286,9076816018191838306482),(1287,9298028300797570154617),(1288,846777897297813668),(1289,207262103035942),(1290,69218419592817000072659076),(1291,1135012667535925273),(1292,136901480063140),(1293,139654687866944),(1294,1134993975838253081),(1295,136901278285876),(1296,76169411045734638519992476),(1297,54709649410832983379918876),(1298,1031445275444158597),(1299,125907236135081),(1301,1121521659997552740),(1302,139654687867004),(1303,16711139452),(1305,1139538264443338916),(1306,7379454324941129851014),(1307,101167217918125),(1308,990895282651799685),(1309,1121499673590669476),(1310,1121500773102297238),(1311,1135006622973730937),(1313,864776896872185881),(1314,105563586043929),(1317,4685909874125201203225),(1318,136897519951897),(1319,138553766936629),(1320,391851654179504150),(1322,1071986469257216049),(1323,103366442541237),(1324,136901278269492),(1325,77078245480485829578571935),(1327,8560320698775009263749),(1328,1121523864994226360),(1329,71939646587759314225987749),(1331,7859114703555652665491),(1332,7748456757111532208275),(1334,136903425753172),(1335,9187586561773334364313),(1336,1121523314298650777),(1337,981897982156128310),(1338,89464347903039054343880729),(1339,990912327162519709),(1340,954848889419759681),(1341,9187586561773334241433),(1343,7674552683927042113669),(1344,936844940431990920),(1345,4685968447862754230310),(1346,1121523316177813670),(1347,1135026966690889852),(1349,123709488275652),(1351,972895730301067411),(1352,900799093062967305),(1354,9187586560124268388536),(1355,8560302678878136598664),(1356,257517825001475639486164705288),(1358,1121523315238314168),(1359,8302007721203017785480),(1360,972878685790216327),(1362,9076870067985174544455),(1363,1121523316177961144),(1364,8523224525002509770911),(1365,1612398074985766950),(1367,9408708773487305965734),(1368,9076811516241478590614),(1369,846777897163235461),(1371,1035937873579024425),(1372,138552693194873),(1373,16913170553),(1374,9076843046387410083975),(1375,1022420481855627428),(1376,9408947490108965699750),(1377,124806919266468),(1379,1040457422433992870),(1380,99135754568056224505733137),(1381,74355727132375417770549383),(1383,5030552625516973389041000359534712),(1384,1031425481885761669),(1385,9076874545743393079471),(1386,9076626847213997645974),(1387,8523251547150365376687),(1388,8523251547150365401238),(1389,1031432079156879529),(1391,963870386419851397),(1392,15101075580),(1395,990895283188768901),(1397,1031441426146336915),(1398,532369834232725859626782916743),(1399,9187550532977523703905),(1403,972878686864007321),(1404,1148518522441425049),(1406,8486322015906839584791),(1407,7896021713497137275014),(1408,125355601207437),(1409,118211795779737),(1410,15302557817),(1412,828761849185247365),(1413,100617462030469),(1414,138553766936697),(1415,16913301625),(1417,8117540287060575830148),(1418,15237582618668124790857),(1422,125908511531209),(1424,58337644489923968843964578),(1425,7969880755084138324101),(1426,3837386676580274069545),(1427,9224493560170953719986),(1428,968373436358566035),(1429,9150454357554480742416),(1432,1031424932129742981),(1433,13208337187766832390185),(1435,9150589481488032718968),(1436,981897982156210240),(1438,8412688192243150422148),(1439,4685909891719199383577),(1440,9076667383459068944534),(1443,8707908164912011403409),(1444,68916889244808477935108253),(1445,120960709206217),(1446,7969961827575153287318),(1448,9150553421901131186296),(1449,210015244132399),(1451,990904630581108881),(1452,9298127387684947132540),(1453,118759605084183),(1454,869298644079050780),(1455,139101174423733),(1458,1139516820879220900),(1461,74356907728502485467472007),(1462,8456732736),(1463,1031442526463713481),(1465,120960709206212),(1466,99135754491495030974652441),(1468,108312969494662),(1471,314467903397401870129397424169),(1472,1035953269896061033),(1473,1148555359436914878),(1474,1040449725718405270),(1478,76170591758970140204089500),(1480,932341890560434316),(1481,7231862353554427674757),(1486,981902380337037398),(1487,125358687854678),(1488,9408947493957323702462),(1489,136354743689336),(1490,932332543772033160),(1491,140204376555640),(1492,9335169515514481582200),(1493,1139540462862303419),(1494,227053312335894),(1495,138553767657556),(1496,136352394887288),(1497,106115154485405),(1499,6641544022998964535348),(1500,210022760964190),(1501,557139516457718228401803116712),(1502,1400689309610598431),(1503,9372080983420290474079),(1504,1040457421158686884),(1505,138553766740053),(1506,1139514613868953628),(1507,1035937876733272169),(1510,1396185707835744278),(1511,136904499495012),(1513,136903627808964),(1514,136903963369685),(1515,936844940431990924),(1517,74357719601440902302277839),(1519,68915708509054978114166938),(1521,139653278580861),(1523,138553767493696),(1525,125358687887446),(1526,8560262138234951311495),(1527,70125667467947571359654023),(1528,609136625549358428175966994566),(1529,1040457421158785193),(1530,8560262142083443769477),(1531,574473094970082798742581878982),(1532,1144052860663341242),(1534,936845489248256133),(1535,136903559970902),(1538,7859218307238809895077),(1540,1035950524204638342),(1541,972888032779903109),(1542,6198822165229935296552),(1543,1139534415280120004),(1546,7010591510958125006983),(1547,972878684850626693),(1549,1121531562649387192),(1551,4990042280206309504225034221305990),(1552,1139511872942481555),(1553,139099495727144),(1555,6457121613859492298888),(1556,118759605084295),(1558,70125372315538792245166215),(1559,8412544059460740776068),(1560,7674638263315883761800),(1562,1044961022799421613),(1563,65289853472986468395065491),(1564,129757876101284),(1565,828746454143213701),(1567,1121526065091354820),(1568,6457112614357020278920),(1569,450660955346230907172350394502),(1570,9076770979996407218326),(1571,76166975773704256911294488),(1572,16980017304),(1573,6494042131301458346120),(1575,1121527164602982497),(1576,1121514519011074232),(1577,75264192600710592740270276),(1579,6493997087608401887365),(1582,1035925232349929606),(1583,1540278906014588953),(1584,9224480049372071608498),(1586,76472675441733133778788497),(1587,9371914347487110922366),(1589,887312493034512518),(1590,9150598493085333971064),(1591,4685909891719199383574),(1592,1031427681043259561),(1595,8191340761509711290518),(1596,86871083065409),(1597,1013430876733325465),(1598,70126147096801536703266948),(1599,86871619936321),(1600,990910679573143685),(1602,981897982155882520),(1603,1139536614303375561),(1604,1108012517094449353),(1605,1031427681110368425),(1607,959366236768223379),(1608,8191345248066774179987),(1613,77078097838972647616594086),(1614,1121523315305283753),(1615,11437553330685045162015),(1616,1031443076219551945),(1617,9335178530960543547549),(1618,1076480171736342663),(1619,124809335447748),(1620,9076770979996205965462),(1622,1121499673456427161),(1623,828755250437603473),(1624,972864940955205767),(1625,118761551708365),(1627,1396185707164459033),(1629,1121518367436087431),(1630,8191327264457945718919),(1631,8191327264457945768071),(1632,534855084371945943980223701127),(1633,574473699433001609407595872390),(1635,9076770979996205637767),(1636,4685936917165254303785),(1637,1040432131384615062),(1639,959377233897922713),(1640,3800421132487614603286),(1641,14093884482798926438455),(1642,75264118773201901591314632),(1643,1121515609998917656),(1644,1031445275242733721),(1646,1139528917520589001),(1647,614085967227608363417778438289),(1648,1139528917520195737),(1650,8560262141533687939208),(1651,27649843304),(1652,8264965591174996852832),(1653,1540300898059345942),(1654,1040457422433755271),(1655,125907840344228),(1657,968373436022988947),(1658,120960776315027),(1660,6789226074075533926550),(1661,11806488200064943972400),(1663,1540287703248609302),(1665,9150301217023463555192),(1670,1013406682913554568),(1671,138555109965948),(1673,1044962120431968422),(1674,1121520014622662806),(1677,1144031963700273247),(1678,138555109965944),(1679,1121513419298078873),(1680,123158255353952),(1681,1134986279256858655),(1682,136354744500320),(1683,8560262138234817093768),(1684,8264857501485405077600),(1685,138553498476640),(1686,9076843046387410395302),(1687,136354475253856),(1688,1116978477548707905),(1689,14093884489946423287870),(1691,1008926177124515936),(1694,9076622342514455814294),(1695,77078171616918101954863224),(1698,968384431072133265),(1702,70125556787483129102409863),(1703,1022421581635739802),(1704,1121527164602957921),(1705,933476915841682148304714448951),(1707,3800421132487614603289),(1710,85772108308545),(1711,7969952809929598738585),(1712,9076870068535266394247),(1715,9150337241971252297848),(1717,136354743648341),(1718,1139511872942538909),(1719,628940642424331268322051145870),(1722,1139547060267106424),(1723,89464975227449398050234376),(1724,609136019573626447386241253544),(1725,611611296037914189755713912985),(1726,28253823080),(1727,127007486189734),(1728,38387859353261304466300969),(1729,9297920205609078169724),(1732,74962182511230070920511590),(1733,6789217066326187851933),(1734,115461677083684206663426110),(1735,9187455947488468992152),(1736,139104864944248),(1738,136899398729752),(1740,138550679609398),(1742,13909417045358889328681),(1743,1860043277261791305),(1745,828761848916811933),(1746,138553498271829),(1747,140204444541157),(1748,609136625549358421578226147490),(1749,138555109081173),(1750,74959267587872811111186552),(1752,1035927981732978822),(1753,9297983259302731743356),(1754,9187586560124268249257),(1756,7859218305040390627481),(1757,8560226109437797523465),(1760,139104864895072),(1765,1121523316176773159),(1766,125354929463326),(1769,972861642219069573),(1770,905324690440110215),(1771,9150296695277598728215),(1772,8560320698774204096645),(1773,8412724196295184293984),(1775,8412471985919958523928),(1778,1724912745834659862),(1779,128108607766600),(1780,7969822189595405615158),(1782,1008892084880941081),(1784,1121515066753278105),(1788,8486511172590022500448),(1789,16979255381),(1795,8486529178192438960152),(1799,124809201172684),(1800,136354743648309),(1801,125359358738485),(1802,139099496185896),(1803,139098422444056),(1808,1107986675685154966),(1809,557121078272726585324201902213),(1811,8191286718314182787217),(1812,8301967182756440096913),(1815,1116998268758007833),(1816,139103254282336),(1820,1117015860943790105),(1823,1121498022309003316),(1824,1031444175731146949),(1827,1031441426817859781),(1829,68916446482412814499717262),(1832,125354929758238),(1834,1144019320927789214),(1835,711652309847171095),(1836,76472712510885858941009944),(1840,125354527105048),(1842,1121498018819260440),(1843,65894242622850078675615876),(1844,136354744402004),(1848,515045625780947561594412564625),(1849,8117526769664624156825),(1853,837766849014022289),(1854,702645114417979416),(1856,1031441426750709913)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2713732 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14c45c28271007d 0x158455c862d073a 0x24244a7831b11d2 0x9c64be883f0ad6) (w 0x1caa18dc4e11021 0x18d2224c0e101ae 0x2242190c2710642 0x38a22bec2c502b2)) (q (w 0x2a1c08e89150692 0xc4c22b86a711e2 0x1144207887b0cfa 0x42416282b71372) (w 0xc7c33e891c8693 0x1a6e0ce828a8ccf 0x103c1a484e919e9 0xb3448c89d30212))) (q (q (w 0x181c34d80868693 0x11a4011813f0b8e 0xbc43df872f09d2 0x35f436f835502d6) (w 0x199c1a4876f048e 0x224407e83eb0212 0xb24138883f058a 0x21e166891913a6)) (q (w 0x1b6c33e8bcd1239 0x21c06186350e6e 0x3f41f582c51122 0xb3448c82c904e2) (w 0x109c2f78d0c810f 0xde44548a87152e 0x3fc060808709ca 0x11441a4831313c6)))) (q (q (q (w 0x306166891913a6 0x39cc274816b0f7d 0x3043b78087103e 0x31ea043c2c51122) (w 0x2c3a060c45509b6 0x210448c84a111e2 0x22441e783248627 0x207c42380ad0512)) (q (w 0x23a463d86070942 0x15f43f14349930e 0x24221aac349010e 0x25942f0891d019a) (w 0x343433e84290bde 0x103c21f808f0a5e 0x2c4c1aa81610ede 0x3041898a87103e))) (q (q (w 0x180c2fc84a119ea 0xadc4c388e918f6 0x1f8c18e88410592 0x224407e83eb010e) (w 0x23e47b8349058a 0x11bc0478383161d 0x23dc42089190942 0x1f8c33e8296811f)) (q (w 0x23dc04380fd07d6 0x11fc4ed8448819b 0x14244848b250716 0x33447484530792) (w 0x20fc13887e3063a 0xb1416480871122 0x246425080fd07d6 0x3041898a871082))))) (q (q (q (q (w 0x19f447b408791ee 0x2b41928890819b 0x444128844911d2 0x23c27484a10216) (w 0x360a043c08711ee 0xb246678111186e 0x224449480ac811f 0x23a457f87e302ca)) (q (w 0x444128844913c6 0xa5e043810b1852 0x21c16281651121 0x1ddc5604313852e) (w 0x310c48482950632 0x15942fd86010c0a 0x2b24480828b0ede 0xdac1c18029004e))) (q (q (w 0x1cdc36d8271056e 0x36439a86ef0e2a 0x33ac48e89e301fe 0x3f41f580dd11d2) (w 0xcac396892d0186 0x2464043883f1196 0x28fc1454325859a 0x278c192846b0c0e)) (q (w 0x246404783130fc6 0x13d2192c297059a 0xac22a813300fe 0x326a015c46b08de) (w 0x115423b8a870716 0x26a03fc6270c06 0x2e3446388590262 0x26c270836c8137)))) (q (q (q (w 0x1594484807f08d2 0xe0c01389011886 0x5dc3b7802b06fe 0x33ac48e83250506) (w 0x3fc4f180dd11d2 0x149c40f80c301b2 0x24b407e83eb056e 0x20fc195872d0e2a)) (q (w 0x21c1628891011e 0x1f8c14b82cd1232 0x2e32015c8cb0626 0x115c353811f022a) (w 0x1fc20781ec80ff 0xc4c3f1802b0212 0x21c16288910a4e 0x1fc121402b852e))) (q (q (w 0xac04385270212 0xe2c11483d480ff 0x1154396892d08ee 0xde43cf88e90c6a) (w 0x30c07f89e301ba 0x2464047827100fe 0x1fe0158297059a 0x1f8c19089e111d1)) (q (w 0x224448c802b00fe 0xa5c1f582c5059a 0x2a2015c0fd011e 0xbd203fc271045e) (w 0x1cac05782330836 0x454044820d150e 0x53c0aa82e70232 0x20c03e8081043a)))))) (q (q (q (q (q (w 0x5bc3b787bf00fe 0x414081881f02ee 0xfac44883210fc6 0xb1424788e901fa) (w 0x129c48c82c9010e 0x108c17a40898056 0x13845098a87034a 0x52464781390e56)) (q (w 0x83428e8826811f 0x45408b8a870e56 0x88c047814d098e 0x20c03e8081043a) (w 0x5bc3b787bf00fe 0x40c293881f02ee 0x224419087e3020a 0x123c47480fd07d6))) (q (q (w 0x232c04382c50656 0x2464164883f094a 0x23e044802b094e 0x1efc0f6808300fd) (w 0x147428a8a8702de 0x224047831f123a 0x41444883210fc6 0xfac16282c90206)) (q (w 0x129c48c808701fa 0x1fe015848f11d2 0x278c044c3bf020d 0xc8419587e30296) (w 0x23a425288cb107e 0x21c1a7807f091e 0x23e01584a71232 0x1fc04383d10111)))) (q (q (q (w 0x2c241bf89a08137 0x2a40dc80888153 0xd3c03f84ef011e 0x226043836d010e) (w 0x2a1a054c36d010d 0x17ec30081290cde 0x278c6758b09123a 0x227c3f1809b0186)) (q (w 0x123c4748087125a 0x368c044802b069e 0x22603f80a9011e 0x2f0414484d5013d) (w 0x20142b081850a62 0x2243968635161e 0x2a40478da303f6 0xac2538919094a))) (q (q (w 0x19fc448408980fe 0x242204dc089011f 0x6942e186a9154a 0xc641498d331b3e) (w 0x26c48e855f09f2 0x1cb436d892d0e7e 0x17ec302832b0e6e 0x77c056883f1252)) (q (w 0x149c40f80891122 0x246425288cb010e 0xac24788e9094e 0x228c34c408980fe) (w 0x22440448877103e 0x2c54673409b810e 0x26c3178909030a 0x23a425288cb123a))))) (q (q (q (q (w 0x21c0448877091e 0x26e01584a71232 0x26c32f860d0e41 0x246413c80fd1252) (w 0x21dc135802b094e 0x13ec4d4409f8112 0x18d462380c30e5a 0x26c138865f115a)) (q (w 0x28dc04f80ad0d56 0x1fc044887704d6 0x129c247891911d2 0x3f440f80870056) (w 0x1fe55c802b84f2 0x246424d82cd0215 0x236c12288e900fe 0x305c69140878056))) (q (q (w 0x21c06e84490fc6 0x2104166849b11ee 0x914474807f1232 0x2fc2015c02b11b6) (w 0x1854122407f8b02 0x2261d08bee810f 0x11ba04dc58718a5 0x2b4c6bc409f86fe)) (q (w 0x2b61308e7a8153 0x40e52c802d0855 0x180c63e802113a9 0x29641bb842a8263) (w 0x1d5c25b8d268293 0x1a3442881770292 0x212c2cc8951108a 0x214c31983df0efa)))) (q (q (q (w 0x3ec084414994b2 0x18545bf884d10aa 0x1a34428867910be 0x213c4a8884514b2) (w 0x18cc3be895d0206 0x3ee0a483df138e 0x2cf4235842d189d 0x18c02b881708ae)) (q (w 0x1f243ab86210b02 0x252c0bb884d10aa 0x1a34428861516fe 0x213c4a8884514b2) (w 0x18cc4ae82d50206 0x3fc1d989c70582 0x3ec50f83df0efa 0x2edc08540fb8292))) (q (q (w 0x11ac0b283830f92 0x21342c6863d0bf2 0x214407d83c51282 0x18cc4a888450d1a) (w 0x10aa07dc3df0efa 0x1abc52c80fb094e 0x3fe2ba8b7481f7 0x216a081c081136d)) (q (w 0x1c020a4c0fb12ce 0xb40a440fb81f6 0x84a016c0fb109a 0x662039c44f00e6) (w 0xd40e640fb80da 0x52e358872c8293 0xbba0ccc42703c1 0x183c46741b98c92))))))) (q (q (q (q (q (q (w 0x7b6439802c83c3 0x2a0a109c3090059 0x191210ec31f0356 0x6c5074223903e) (w 0x24240db8222845f 0x8bc0d28a51071e 0x6c01587990192 0xa4e00d8b0e8487)) (q (w 0x232c2cb80fb1429 0x92c0da82930486 0x88c11782c30036 0x6cc11140fb8036) (w 0x6c11780fb10ee 0x1f8c6d9818e81f7 0x21cc366418f90ee 0xb3a111c877103e))) (q (q (w 0x2c3c568818f0a06 0x2abc153891d0186 0x63e43b826b0566 0x36ca117c6bd03ad) (w 0x12744e8424398ae 0x13c465876f0fde 0xac3cc883f00aa 0x8be0d2822e8497)) (q (w 0xacc3958db30495 0x1dba125c047065e 0x11c027824b18ae 0x1e6441f8189045e) (w 0x8d40df82710056 0x90c199424b845a 0x11c11682350496 0x624117804f0ede)))) (q (q (q (w 0xacc138826b0512 0x13e41f802b0f32 0x63c02781570fc5 0x1e641388223065e) (w 0x21dc5d987bf0056 0x23da027c3bd08e2 0xa2409780291516 0xac3cc8b5915a2)) (q (w 0x25b20c7c8e904d6 0x23a4318818f0666 0x13e43b82b3009e 0xac3cc815716b9) (w 0xa1c51b87df0fc6 0x14345584157903e 0xa340ce812f11ee 0x207c19a87df10e6))) (q (q (w 0x23a4238802b0f32 0x31406180c90fc6 0xc640158799052a 0x9c40ab85fb126a) (w 0x1af40bc40c5809e 0x1e640b488f682af 0x97c1ad418f8056 0x63e349818e8447)) (q (w 0xa1c136881f0445 0x316062818f16ba 0x23dc01581730f31 0x179405742238ede) (w 0x2fc42aa803b006a 0x15e4298862d158e 0x1cac5948a1c845f 0x1e6400b822f0752))))) (q (q (q (q (w 0x8940bd40178056 0x55c6bb818d044b 0x244402580171212 0x1cdc36080a3051e) (w 0xbec474873f04ee 0x2db413886350e5a 0x5e41f802b0f32 0x55c6bb820f0449)) (q (w 0x12e02a82771222 0x1b9421986f10455 0x8bc1c5835f01fe 0x5c02a804b1212) (w 0xbec4748b1d1196 0x2db4051828f08c2 0x1cb439f87370d82 0x9c431a87350dde))) (q (q (w 0x14cc0158799107e 0x1cac0cf8a5e802f 0x14c42bc822f0752 0x3fe124817a8097) (w 0x55c6bb820f035a 0x15402589090356 0x23a45948b1d1196 0x2c3c00b84f9177e)) (q (w 0x1cb436d86c10e2a 0x19fc5b686350e6e 0xd3c11180a304ce 0x1efc47b828f1222) (w 0xac3cc804f04e2 0x15e461a4017907e 0x2b8400b404b8a62 0x28e34988f6802f)))) (q (q (q (w 0x5e1de818f002d 0x2440a9812d17ad 0x17e415b821e82af 0x63600d870a82f7) (w 0x2f0a0c7c4e114ed 0xb20d6c8e11bf6 0x145c28842238c3a 0x8ae07087ba844b)) (q (w 0xa22117c10104a1 0xb2121c26b056e 0x37ec04342498c36 0x23a412288da810f) (w 0x9462518ca08497 0x73213bc99d11a1 0x2ef465b41cd8466 0xa5e30a88d08527))) (q (q (w 0x132a167c617149d 0xe6c1e942ef8a0e 0xc2663589be85f7 0x9d212bcb2104ad) (w 0xacc01643138a32 0xc8620685c08567 0xc962c1839d17e9 0xb2199c60b0495)) (q (w 0x183c3d843498c2e 0xd7e3058a8686ab 0xdb601a8033054d 0xb21cdc60b1195) (w 0x1a241cd43bf9766 0x95e12b8c708737 0x23a412580fb0189 0x167412b8b0e818b)))))) (q (q (q (q (q (w 0x13c55c40fb903e 0xe6c305828f01f6 0xac3cc404f805a 0x95e0cd85a281f7) (w 0x13a1cdc60f11a1 0xf16308804f8d12 0x237a1e8c9a711c5 0xd2443b43d58bce)) (q (w 0x37644d18c3e87bf 0x15ec298862106ee 0x1a340ba886c87d7 0xb1c4e38861081b) (w 0xf7e55383df04f2 0xfe1d4803f0f75 0x36621efc68107bd 0x127c207c8690d02))) (q (q (w 0x1dfa215c3df10da 0x218420784a702ea 0xf7e347842b07be 0x92a207c4550f81) (w 0x10ae3d589930936 0xd22216c57b0df6 0x209400944338176 0x11de2948788887f)) (q (w 0x1e62216c4330859 0x1a04216442b8856 0x185c448442d87be 0xb425bc6810867) (w 0x1a3c21680bb0997 0x1154128442d87be 0x13ee28a8c7684a3 0x20c2281c49b0f55)))) (q (q (q (w 0x12f459345118c2a 0x1a0418044bd8c92 0xf7c05d802d0a2b 0x3b43dd43df885a) (w 0x1ec46fd87b2885b 0xd061a08ad68a2f 0xb2197c32f15ad 0x49409a455f825e)) (q (w 0x15f630189688acb 0x1a042c1c61305ed 0x17061ef859d91da 0x137627584dd0011) (w 0x4fa25cc6150971 0x1a342e045c790b2 0x17862e686508b83 0xf7c322c61310dd))) (q (q (w 0x192434088768c93 0x194630988868c93 0x3d2333c23d08d1 0x239410f8c2f1552) (w 0xdd404d40f584d6 0x22441ef86508137 0x140a1bac68f0d02 0xd22281c6490b02)) (q (w 0x17041ef866f825e 0x11dc7328a608d37 0x16041ef869b0f1e 0x1e2a34dc6150c92) (w 0x17041ef869b0cde 0xb0441085288cdf 0x19be32486150cde 0xf7c480812f0491))))) (q (q (q (q (w 0x1a0447485030f32 0x1702281c66f0b82 0x10ac337c37502ea 0x1a6e34086490b02) (w 0x185423b46ab8c2e 0x6442f046af9042 0x12cc07a8a1911ca 0x1a042e0852707be)) (q (w 0x18f413586b70d1e 0x160431086490572 0x1a6c07e86ae81eb 0x1aac01686490572) (w 0x1a6c07a8d5c8d37 0x140c23886ab005a 0x92a07ac3750b82 0x2a743e285038972))) (q (q (w 0x1a0432483df0572 0x1aae111869b81ea 0x22c42f2809b06cd 0x180c28c8aef05d2) (w 0x3bc4b487a308fe 0x2a3c35581650faa 0x11c424b839d0caa 0x16041ef86210a06)) (q (w 0xdd434086490b82 0x1a6c4da409b81ea 0x19242c0809b1326 0x1854517409b8cde) (w 0xba604388ea81eb 0xf6a1bac6211835 0x2a1439280350bca 0xf7e298809b051e)))) (q (q (q (w 0x1fcc5f980230f25 0x20da281c57b0a62 0x14b428f45c18bbe 0x281c689452d8852) (w 0x1956137828a8c93 0x4246e9805706cd 0x1a6e591802c8cdf 0x2ac29885c10a7d)) (q (w 0x28bc5f1858101ea 0x114c246846681eb 0x1aae33c80f48b83 0x27a333c6671679) (w 0x3ea04fc009047a 0x20aa357c6810c26 0x1e3c2988c4f032e 0x127c3c685890d5e))) (q (q (w 0x2722357c789193a 0x1abe357802d1892 0x12ea358c2cb0691 0x1ac60e786b10d02) (w 0x48c3c480010971 0xecc2c4864d069e 0x185c016877112ae 0x29ec35740018c66)) (q (w 0x1ac42c486210002 0x188453d89dc8003 0x453680010b12 0x3652357c9cd0003) (w 0x188400086af14f6 0x1abe30a80018b12 0x1abc358c6810495 0x3e2357c00108c2)))))))) (q (q (q (q (q (q (q (w 0x152423086e70a06 0x3e600086af0b12 0x88a357c73f0d3d 0x1e32000c00101f2) (w 0x18643c440f98d1a 0x3e425382968d7b 0x1b7c4d583488dbf 0x3e62c080f90c42)) (q (w 0x3e436fc68105ed 0xc2401640f98d1a 0x1b9630a88908613 0x208434084331c7d) (w 0x1b9e6fd86e48867 0x220c37384331101 0x10cc2a484ca8867 0x3745a644338b02))) (q (q (w 0x365434784328997 0xfae25183ea8867 0x27944f681a512e5 0xc7c66984f90e86) (w 0x1e3c298881901ea 0x3e404d878b0c26 0xb3441046e78866 0x1ba63738617005a)) (q (w 0x5fc3b087950fa9 0x3d461f81771296 0xa9433c85df0bca 0x234c298857b189e) (w 0xb41668a710dd2 0xa3c31086150c2e 0x10cc07c80010136 0x14c441546e98dce)))) (q (q (q (w 0x1bc607c8c4f0af6 0x9b459382e51959 0x29bc22f85cd041a 0x431081a1059a) (w 0x15ec219834f0246 0x117e1f480f9189e 0xe12380ccad0059 0x177c61f853f08be)) (q (w 0xc0058a6f0096 0x41668a71054a 0x14c42bd80f9189e 0x1b9c310809b051e) (w 0x184c1a486e911c2 0x149406189fe88bf 0x15f447e46e78906 0x15f604d828f092e))) (q (q (w 0x160422f85490691 0x32143f48a028693 0x1734106826d141a 0x313c25f802d186a) (w 0xd243c786170a62 0x3e41a781230c42 0x184c2c0845f0866 0xd246d38a2a8693)) (q (w 0xa0432e445f8cbe 0x190426f845518c2 0x1ba61a489dc8503 0xd242e58c4f179d) (w 0xd245e7470b81f2 0x39042298d1e8e23 0x1c2c374834914da 0x5dc3b047218e22))))) (q (q (q (q (w 0x252c20187d50f2a 0x92c46785bb187e 0x10cc22f80f50692 0x15ec22e80f90dd2) (w 0xa3c38580010a62 0x100e20886210136 0x100c25389ab0b7d 0x1c8422e8003001e)) (q (w 0x404d828f0c42 0x15ec298870b0dd2 0xd2435844038e22 0x88a208c40308c2) (w 0x10442bd86e90a92 0x1002111c7110806 0x10942688a870436 0x14c4627890507be))) (q (q (w 0x3e4000809b051e 0x12bc5e785870692 0x86e37483490446 0x86c1a482510d61) (w 0x1e543b742238e22 0x8644a587e302ee 0x1a0447486f10bca 0x117c07a83491356)) (q (w 0x3e462786e90866 0x14c42bd822308ba 0x410d83ef0e22 0x866310809b051e) (w 0x92c1c285b1187d 0x11740018219094e 0x414786210446 0xfbc374809b0692)))) (q (q (q (w 0x15ec298821b07d2 0x2e41c242198e22 0x14fc61f802916f2 0x241422c803f0bbe) (w 0x15ec62782190936 0x86c1f487110a62 0x26c14786210dd2 0xd3c09180f90002)) (q (w 0xac12440018866 0x1ba434083490002 0x2cfc30a88808003 0x2441a281528053) (w 0x4d404088b4807f 0xa435540f9807e 0x18f416380010136 0x86601686210b0e))) (q (q (w 0x13442e6843f0419 0x1c9413784250096 0x26c14786210e76 0x161c2988dd9100e) (w 0x86c1d083de8437 0x410c812f189e 0x1a0412585870ee2 0xf7c2394219805a)) (q (w 0x86e2c38bf70b0e 0x1a04125868d052d 0x8a419242198432 0x3b407385130ff6) (w 0x179436d86e681db 0x1d044b8821b0e92 0xc7427b858701ea 0x180c23e80ed0fb2)))))) (q (q (q (q (q (w 0x18841ce828f11fa 0x19e404d88850afa 0x11c4097800081db 0x1dc404d828f120a) (w 0x86c34680ec8437 0x18f416387710432 0x3b601686210b0e 0x8661d08abd07b1)) (q (w 0x210dc0091ccd 0x37b44424223948a 0x86c27782230453 0x118c10c87250732) (w 0xa3c301845508ae 0xb1c3b880010136 0x86631085870c7a 0x1fec39d81a70b91))) (q (q (w 0x69e1c583650e46 0x161c31e82c70445 0x184c47642238c42 0x88c128c2f70493) (w 0x69c00984df09c2 0xe84235837106ee 0x404d8399073a 0x18842c3863d058e)) (q (w 0x160a111c219129a 0x1a04450431d89be 0x23b418e8013064b 0xd1629b837106ee) (w 0x2f7c32481331721 0x5c43ec8765022a 0x26c147834502ba 0x9bc00582230002)))) (q (q (q (w 0xddc476831d0026 0x18f416388850ee2 0x14dc1b886210b0e 0xd160ba80008017) (w 0x18f41638bdf1489 0xddc13786210b0e 0x2dc00087710a6e 0xd2432c8be68693)) (q (w 0x161c31e82c7068a 0xd2629b83770c42 0x57c52281150f99 0x2c1a486a702ea) (w 0x161c31e82c70002 0x222005c2190c42 0x13bc3ad8b390876 0x29140b98723081e))) (q (q (w 0x18f4163800102ea 0x8644a686210b0e 0xb4076868d0016 0xf6621c800e8693) (w 0x35fc00743df880a 0xf6c1b8803507d3 0xf7e2c383df07a6 0xf7c18e83eb11d9)) (q (w 0x194c00583490ff6 0x161c10c894d0446 0x1a34076802d0c42 0x86622a84688017) (w 0x180c233837107d1 0x161c10c86210ab6 0xf6c4c883d88447 0x8642c38223006a))))) (q (q (q (q (w 0x88e301894c8433 0xa3c10c87250ff6 0xe8467a87710136 0x8666408cf50ff6) (w 0x180c22a8ca50aa9 0x188418ec46908de 0x77435543498b0e 0x170c000809b025e)) (q (w 0x7740b9875a83bb 0x2241ed80350a4a 0xb1c0008349114e 0x86431085870c7a) (w 0x2241b487248113 0xa3c3b88c8119ea 0xe840d340898136 0x33d46408089073a))) (q (q (w 0xb1c076868d0016 0x26c31085870c7a 0x4ba005c02d0002 0x155c23885df0dba) (w 0xd9408985810d6e 0x431087fb06d2 0x1542b98a988113 0x20d446088df11da)) (q (w 0xe0c2128d5101db 0x114c23783ab06d6 0xe2c04484690c06 0x33d43b880010136) (w 0x11a4301807e8113 0x1dc404d828f0c42 0x19ac3a0407f8112 0x2af43594089870e)))) (q (q (q (w 0xc7430183870816 0x1d940018b3d08de 0x3d44a587d902e2 0x26c46f88850cf2) (w 0x18f4163807f0002 0x1c12089c5810c42 0x171a0eec0010c42 0xe1c205855b0386)) (q (w 0x77459e846f0c06 0x1fc001800d0226 0x1492089c5810c42 0x331c21685c10112) (w 0x18840898453082e 0x2262c0807f0006 0x44e2e58e410575 0x44a10cc60705e5))) (q (q (w 0x224239846908aa 0x3904237408980fe 0x4fc69688588577 0x10c006862103ba) (w 0x3b4007840b0c06 0xe9c22a82bb06d6 0x2241c5807f0752 0x1604000809b0ee2)) (q (w 0x1a2a021c46908de 0x10a03fc469079e 0x10e005802d0d1a 0x12f2044c12f11bd) (w 0x30e41c0820d04fe 0x16042e685df0dba 0x8a2076c04b0a62 0x228400080ed189e))))))) (q (q (q (q (q (q (w 0x774522825083bb 0x1a3c34683750d02 0x77601680010086 0x11ac22080931c95) (w 0x5cc3e686030eb6 0x4bc2e5894b15de 0x26c00083451672 0x94433c80f50b02)) (q (w 0x2c9a114c68f0d1a 0x814137845717f2 0x172c6b083510ff6 0x188441a88091a6e) (w 0x1604000809b051e 0x172c076427f8a62 0x18f4114827f189e 0x1dc431085810cf2))) (q (q (w 0x13c427084ef0d1a 0x2c016804303ba 0x23b430c88d08087 0x92c044802901db) (w 0x12e417b4029805a 0x77630a883e8113 0xa4238812f0111 0x1a3c340868d0086)) (q (w 0xb433c80f50002 0xa5c17b40298136 0x1ea2044c6810d1a 0x5fc0ba8169027e) (w 0x67c1418385080e 0x313c2ef8c3f1872 0x1604347863d0112 0x2c01480010c42)))) (q (q (q (w 0x317a005c043005a 0x1b6c4f282991b96 0xc7c34f87490e86 0xa604d80010192) (w 0x2c00080fd1b1d 0xe2c0d282688087 0xa42e184730aae 0x237c40c80f5063e)) (q (w 0x188402184a9110a 0x14c400580010136 0x124c14b40438af6 0x10c34082f70016) (w 0x2c24980ed0087 0x10c30c81ac8113 0x922021c5230112 0x106c54040298052))) (q (q (w 0x35841a8845d00f6 0x23b4298880908e6 0x1d9401485c30c26 0x3d44a587d902e2) (w 0xa3c31088350cf2 0x2214251802d01fa 0x26c000848d11be 0x2c021849f0b02)) (q (w 0x36a417082888053 0x14c40258c8b032e 0x127c32682508113 0xb2c044800b0086) (w 0x10c24f880b0b02 0xa4310802d0016 0xf2a014c68f0dbe 0x21640c740438c76))))) (q (q (q (q (w 0x313c15285cd0226 0x160430988870a62 0x1fd404d828f0c42 0x10c448815f0f9a) (w 0x149c07e84710966 0x5d4016800b0766 0x6b634780010052 0x1adc0fd80890bc1)) (q (w 0x18842c482cb1b46 0x3f423884b30086 0xecc01485270002 0x10e0d6802d0016) (w 0x115413682eb0371 0x17340898859041a 0x14c40258c4f054a 0x18842468807025e))) (q (q (w 0xb4000809b051e 0x2262c080290016 0x2c13688590d21 0x1734016804b041a) (w 0xfe2089c029189e 0x1c0c08187070a 0x10c04485810226 0xa4016812f0766)) (q (w 0x12e2044c0430002 0x220c448848d0a06 0x10c34783b30016 0xd14044802d0d02) (w 0x4f435f40438052 0x9b41738a0d1672 0x12fc2e6839110b2 0x4bc4418531189e)))) (q (q (q (w 0x18840ba87f512a6 0x418c8029005a 0x19e407a809b051e 0x86a021c68f0086) (w 0x10c5224089801e 0x10e01480010d1e 0x255400081750051 0x2c31980430d1e)) (q (w 0x92c24b88ca8053 0x10c23086810c2a 0x1f32005c0290016 0x185c00540298d1e) (w 0x224463786aa8087 0x1a3c43f40f58d1e 0x1a0402182f68227 0x1a0402188e8825f))) (q (q (w 0x177c05c83808087 0x313c25f8ced0e56 0x1a0440f85310d46 0x26c147868f05ae) (w 0x160431e800b04f2 0x407e8621091a 0x1a04527800a8173 0x1a044eb40b98172)) (q (w 0x2c30b80b90016 0xbda021c043025e 0x10c064868101ea 0x2c30b809b0002) (w 0x2e165802c8003 0x10e22d80e70901 0x20fa04dc0ad17f9 0xc1c01640b98c2e)))))) (q (q (q (q (q (w 0x4be172864a81eb 0x4f6311845307f9 0x61e0ce83050509 0x42a0d6cd5f0059) (w 0x183c41841b981ba 0x1a3c305883c8453 0x182c30789b28493 0x9a6143802c84a3)) (q (w 0x389a13fc2511065 0x8a441e42858a3a 0xa1e344883e8453 0xa1a14cc3970995) (w 0x39c23f42498492 0xa1e1cb8cc081cf 0x2c2152cc23107d 0x1cc442142bb8896))) (q (q (w 0x16c47208746858f 0xb8651e802c8597 0x30ba137c26f0059 0x1fc345863d0a72) (w 0x11a430385f908de 0xb961608b6a80ff 0x1f1c34781651051 0x42c60b8c0c85cf)) (q (w 0x18cc25380b912ba 0x1dec0bb875505ce 0x1444347882902ea 0x52c31a40b9907e) (w 0x15a40e8414b8356 0xb1401641d1871e 0xb9e0708b84858b 0xb2175c30d0059)))) (q (q (q (w 0x644016419b8336 0xb36166802c8323 0xb2144c2890059 0x248c01642af855e) (w 0xae615c802c85e7 0xb217ec2fd0059 0xa2c0164305860a 0xa36146802c8517)) (q (w 0xb2183c9250059 0xb2401642c38586 0x6560ca802c8593 0xb215ac2b50059) (w 0x9ac01642b7856e 0x9b6136802c84d7 0xb217fc2ff0059 0x6740164197832e))) (q (q (w 0x67e0cf802c833b 0xb6216bc27905ad 0x9e40d042d984f2 0xa0e141802c8343) (w 0xb2186c3110059 0x28440164311935e 0xd1651d802c863b 0xb21a4c83b0059)) (q (w 0x216401643518f26 0xe8650c802c86eb 0xb21d4cab30059 0x28dc01643ab95f2) (w 0xf7e510802c87b3 0xb21f4c88d0059 0x295c016434b8696 0xfbe455802c87d7))))) (q (q (q (q (w 0xb21fccad50059 0x2b0c0164403957e 0x102e594802c880f 0xb2208cb0b0059) (w 0x27ec016441b95fe 0x10b6432802c884b 0xb2219cb410059 0x2d94016443b96be)) (q (w 0x1166366802c887f 0xb222ec7ef0059 0x2394016445f96ba 0x11ce3c1802c88c7) (w 0xb223ec9970059 0x2eec01644938da2 0x12a6635802c892f 0xb2259ccf30059))) (q (q (w 0x225401644bd95a2 0x1446353802c8a07 0x31f2291cc8f0059 0x2294016455b84f2) (w 0x15ee34e802c8ae7 0xb22acc5590059 0x2034016457d9176 0x77e0ef802c8b03)) (q (w 0xb22c1cdb90059 0x34f401642018402 0x1626598802c8b0f 0xb217cc2f90059) (w 0xfc401642a38546 0x16ee4b6802c87e3 0xb22dfcad90059 0x2fcc01645c19996)))) (q (q (q (w 0x178656d802c8b93 0xb22f2c8b50059 0x260401645d58baa 0x18ee511802c8c43) (w 0xb2324c9750059 0x200401646539b16 0x1a766b6802c8d23 0xb21e5c3cb0059)) (q (w 0x34fc016469f9842 0x1a9e6ec802c8d47 0xb219bc3370059 0x12401646ab9af6) (w 0x135626a802c8093 0xb233bc6770059 0x152401645a38b46 0xc5613c83148a93))) (q (q (w 0xb235bc7a10059 0x30bc01643318662 0x2ee05d802c8d7f 0xb20e0c1c10059) (w 0x228c016421f843e 0x1b4661a802c8d9b 0xb205ec0bd0059 0xf0401646dd9306)) (q (w 0xae015802c8783 0xb2098c2790261 0x90c016468b8d16 0x104e209802c8487) (w 0xb207dc0fb0059 0x5ec01640c5818a 0x195632a802c82f7 0xb212bc2570059))))))))) (q (q (q (q (q (q (q (q (w 0x9e42a7422f845e 0x5e00b802c84f3 0xb2025c04b0059 0x3e401642818502) (w 0x86610c802c81f3 0xb20c3c1870059 0x171c016407f80fe 0x236400088d4805b)) (q (w 0x3ac072873a8a9f 0x9b417f828a8b8f 0x48626081208dbf 0x162a00fc01f03d9) (w 0xc5c43e82531722 0x45408f820d0116 0x206c681851105c6 0x1284423408b9166))) (q (q (w 0x23fc2c4889a823f 0x24641948613054e 0x694135843b07b2 0x15b4599854d10ea) (w 0x5bc44781df107a 0x1c641c788f51036 0xfc1ba42e38dfe 0x122c495403f81f2)) (q (w 0x124423440f988a6 0x18442ec443b88a6 0x246458e8ba28b17 0x136c009813d09ce) (w 0x139c587843b09ca 0x241a09ec43b163a 0x10ec27389090c16 0x114c24883c90d1a)))) (q (q (q (w 0x1afc34982da8793 0x154235fc9030c36 0x23fc3f0883d064e 0xc9e35f8b0f10ea) (w 0x2a7c1938b0f0f2d 0x139c07980030066 0x3e4346813d0876 0x12441cb848516de)) (q (w 0x114c1fe86310bf6 0x25341f640f38792 0x139c36440f988a6 0x4f4079896f01f2) (w 0x3e440d84910876 0x4f424880f312de 0x184c40f40f38d1a 0x25ec01c80f9101e))) (q (q (w 0x10ec27380f30b86 0x12442848485027a 0x3e201ccb6f072e 0xe407e8cbd0c7e) (w 0xe609e84910a12 0x1a3401c835f044d 0x10ec27384db09ca 0x3ce30588da8073)) (q (w 0x224200bc611002d 0x37ec12240a38146 0x4f61aa87bc81f3 0x14f2113c565027d) (w 0x9161b985b30b1e 0x1512193c6810725 0x27e21afc597032e 0x3f447381f90d6e))))) (q (q (q (q (w 0x7aa1c9c2c50c92 0xe4c44183978d12 0xb1413486071d02 0x1a3c47343939106) (w 0x84c474860b0793 0x1ffa1c9c8830726 0x1a3446f43fd8b1e 0x136e34688e68877)) (q (w 0x185c2ac876906a1 0x185466b435191ce 0x3f41a885f70c7a 0x2fac473859b05aa) (w 0x23a434088e685ab 0x239a16ac2d506a3 0x185c1a844e58cf2 0x2542e985208aa3))) (q (q (w 0x2e740568b910882 0x4cc1178079075e 0x19e417f837509de 0x1fc08581111852) (w 0x233c66b81ad081e 0x136c00080fd100e 0x185447382cd05aa 0x1e61d983510aa2)) (q (w 0x1e403fc16f0f65 0x379203cc4db11be 0x21ac19189270356 0x23ac0618767128e) (w 0x2654272810b1816 0x44718079117e 0xb5441984db11be 0x1e64738551059a)))) (q (q (q (w 0x4ce03c83c91105 0x6b6305867311d1 0x251c16ac26f14cd 0x208a191c7d70e76) (w 0x4ac191819f00c6 0x5dc0b287630fae 0x201c08f88df0726 0x47e1c981590f66)) (q (w 0x15d412380530e65 0x3a0409588bf0ec6 0x6240cf86070e76 0xe4c14682690c42) (w 0xc8c03f43518266 0x237c0bb87630256 0x67c4a3810b0942 0x237a03fc7d70726))) (q (q (w 0x42c191c4a102ee 0x251c39d812b0ec6 0x196c0f543c98fae 0xf241c1804908da) (w 0x101c345828904de 0xe4c099835100fe 0xe0c2f0407f8fae 0x434191876286a3)) (q (w 0x1da41a88947195e 0xe4c03f88330ab2 0xc8e33988ea80ff 0x4cc0f0811f00fd) (w 0x47e305813280ff 0x20b21a8c3970265 0x2bac1f086c5094a 0x101421c80888727)))))) (q (q (q (q (q (w 0x336457584550726 0xe021c9c4a51942 0xe5e27a8e0f0b62 0x101422684390ae2) (w 0xf262c7837707a6 0xddc03681311941 0x1016643858a8263 0x41d8868d0649)) (q (w 0xc961e48b1d080a 0x184122884909e9 0x328464382790c06 0xddc19280030f86) (w 0x9e61bb846f0b1e 0x9140308ce5001d 0x180c22a855b06ce 0xf842338a2519ea))) (q (q (w 0x20ba192c58f06ee 0x2242ad83670872 0x163c1bb83e108ae 0x3c21c82fa8793) (w 0x13841e48ca085f7 0xf2613c832509de 0x13841e4813107f9 0x163c1bb8279064a)) (q (w 0xbec35383ec8263 0x328420786030112 0x14dc2c783e11332 0xe5a13cc3770262) (w 0xd9c1e98467089a 0xf841b283e707da 0x9e41bb85370b1e 0xbec222816284f3)))) (q (q (q (w 0x88e11186a682c7 0x88c1bb816304f1 0x21da098c58f0262 0x15c409841638c16) (w 0x39f422a831a8263 0x1dba111c393190a 0x88c0b982798c16 0x88e21c8445089e)) (q (w 0x2e7430184df1021 0x88c2d8801b0a7a 0x4c4245858f06ee 0xd7a111c439088a) (w 0x115404442fb8c22 0xf54695408988ae 0x88c192c48b0637 0xc92111c131093a))) (q (q (w 0x30b2192c131093a 0xd64154406180c2 0xd7e2ef8a5a86b3 0xf5c01a80330561) (w 0xd9602083b48067 0xe5e2da819d0a89 0x79a0e1c1c31a59 0x13e42d8860b04e2)) (q (w 0xe4c2d883250ebe 0x122c2d881ea83cf 0x79c0f542718262 0x79e2d881310916) (w 0x78c44882c30189 0x1e6430885c91212 0x16c40f382710c16 0x4c4245839306ee))))) (q (q (q (q (w 0xddc17d81e7864a 0x75c6dd854c83d7 0x1cdc39686c10e2a 0x238c2b581ab0c6a) (w 0x15ac0a542719066 0x52c30589088297 0x20e40f188288297 0x1d7c00d814b0492)) (q (w 0x6240f582710036 0xddc0f387470a8a 0x4c4245858f0726 0x285a0a5c3250446) (w 0xe4c3af860b002e 0x2e8200bc01b064a 0x6b447541e78bee 0x6b6098848b0296))) (q (q (w 0x182c3f14017802e 0x148c26c8ca683d7 0x1b41f686110caa 0x302433f80f707ae) (w 0xe4c1f081e70a3a 0x289c14781310916 0x18429881ad0036 0xddc2c78223002e)) (q (w 0x8e404e406d8b9e 0x163c0308073085e 0x4c41e3866d06ee 0xf8419e85cf0446) (w 0x1ce1bb8017144e 0x73403985eb03e1 0xa3c111806100da 0xddc2a28531002e)))) (q (q (q (w 0x57c3af40618b1e 0x1b600d833d03d6 0x6c3058165011d 0xd7c0f58325035a) (w 0x33bc2a280611c1e 0x17f42fb801b0b1e 0x5c51381ad00da 0xf841bb8393064a)) (q (w 0x1b6308819680c3 0x52c40a801700c2 0x2752030c1ad0036 0x18400b858f00da) (w 0x1a541948358802f 0x17cc2fb860518ba 0x6c0b140618a7a 0x4c400b848b10d6))) (q (q (w 0x182c50b8798802f 0x7542e18a5480db 0xce416e81a50a96 0x1b0438a87d70b8e) (w 0x18d439b872d02ca 0x67c41985f70ad6 0xe341e8853d0312 0x1b42d8851b0036)) (q (w 0x5c05d804f0ae6 0xe4c1f084610766 0xc9411184a30916 0x163c30883970262) (w 0x173c0f3401786ee 0xd94019404f9812 0x13e02783b08067 0x2ba036c0c70fc1))))))) (q (q (q (q (q (q (w 0x99c02d83d7007a 0xecc4ab81730eda 0xddc24e88f508c2 0x5c09884a30b1e) (w 0x16e0ba8954807b 0x11841d98957007a 0x128c00b849d11ea 0x16c4ab403d8262)) (q (w 0x5c47a84610766 0x1ce098849d0946 0x181432a83570511 0x13541ab828a811f) (w 0xf4039808f1166 0x181409884a3002e 0x15142f4858f13aa 0x1b7201ec3770b1e))) (q (q (w 0x1ce1358201037e 0x1db424e817311e9 0x5c4ab84a3089e 0x23e23083b30262) (w 0x1ef204ec67f111d 0x3de27080c782d2 0x3dc27a83bf00b5 0x23d423083b312ae)) (q (w 0x16e32684a3093a 0xcec19c806d1235 0x17e422b88b30066 0x11841d989571022) (w 0x23c122805b04d6 0x67c251848b11ce 0x4c400b8397007a 0x16e1f083770b1e)))) (q (q (q (w 0x16c44783bf018d 0x23d423083b312ae 0x4c42518017093a 0x2a412985f280b7) (w 0x2ec0e082b30402 0x31742f9406d84d6 0x4d2054c0a90552 0x1dc05b87bd014a)) (q (w 0x31741eb82dd02de 0xf8403085f3009e 0x23d42c7839306ee 0x25542fb848b093a) (w 0x128c45983b308c2 0x353a027c0170262 0x2d40e582dd016e 0x13c34a866b0ba2))) (q (q (w 0xcc45980a90506 0x127425180170726 0x19341bb83970262 0x17f413580bb033e) (w 0x16c2fb853500da 0x163c01e8197011e 0xcec34a403387c2 0x17dc29a806d0066)) (q (w 0x12741f0808f00b6 0x19341bb858f072e 0x4c4251803d032e 0xcf463f89548067) (w 0xc644a9891b065a 0x5d44ab404f92ae 0x128c00b849d11ea 0x16e1d984610262))))) (q (q (q (q (w 0x122c47384f91761 0x128c00b849d11ea 0x6ac6c440618262 0x14b42118751034a) (w 0x13bc43e809302a6 0x63c567898d022a 0x1db43f082670cfe 0x1ef407a817302be)) (q (w 0x16c447806102d2 0x20f402789570192 0xcc43a803d032e 0x239c1bb858f072e) (w 0x5c24e88f50916 0xf841c981310946 0x1db2019c3b308c2 0x23d4019844f02e6))) (q (q (w 0x5c4ab849d0946 0xce09884610766 0x204401ec4f1018d 0x24642d8853d0c06) (w 0x255c2c783770066 0x127447a84610766 0xce09884a3002e 0x11841d9803d12ad)) (q (w 0x128c00b849d11ea 0x174c2f9403d8262 0x5c01e85d8809f 0xf601981310946) (w 0xa4202dc6170065 0xddc02d89190b62 0x4c425180170b1e 0x1a242ec403d807a)))) (q (q (q (w 0x2e0400b8bc680b7 0x122422982c6802f 0x66c145406184fe 0x15f403e8b9080db) (w 0x23e2778b5680ef 0x182c41f8ce101a1 0x18441a82511066 0x29430582a4814b)) (q (w 0x2a61408696814b 0x18441a80a50165 0x186305883f1846 0x1a3441a40a59c2a) (w 0x18441e80a50172 0x296312841280c3 0x184418868103b9 0x2cc03082288167))) (q (q (w 0x2ce05d83c080c3 0x2d602b80e1020d 0x105205bc5930a91 0x187446c4005800a) (w 0x31e30787d48173 0x2f6a068c50510f9 0x6c58240f7883e 0x11bc44b817a8263)) (q (w 0x54e1218c7b079e 0x147c459841d14fd 0x5340aa8119022a 0x1bc038808482c7) (w 0x206c67c84628337 0x266a0d6c2b504d6 0x22ca0d6c1ad0822 0x196030806500b2)))))) (q (q (q (q (q (w 0x7364bf80e90f09 0x8ea0eec60f0f11 0x79e238875f0036 0x381c2b480330f0d) (w 0x10440e640338f22 0x2ec6ef82b50b82 0x3982019c26b0066 0x142c6ae41cd8176)) (q (w 0x18343c7819f0f0a 0x1e343c081650eea 0x7ae135828b0d0e 0x1e34100cd5d0f01) (w 0x1e2c0f5830d1416 0xc3410041eb83ce 0x6fc19f875c8447 0x14e42d041bf81e2))) (q (q (w 0x16dc27685f316e6 0x27bc2ee8c850896 0x75c28c85130482 0xd940d2848703aa) (w 0x3c4229863112d6 0x6fe0df818900c2 0x6fc19c80bd1cc1 0x1dd436082230516)) (q (w 0x122c31a81650e6e 0x9ac3c087790c66 0x282c3c681cd0066 0x3c4318821f056a) (w 0xce0f3878b03d6 0x11a46598ca91cb1 0x3c422986310066 0xce0f3878b03d6)))) (q (q (q (w 0x1e5a0dfc6bd0f1d 0x7743cb41cd8c16 0x7ae307886883ab 0x88e24a89e711cd) (w 0x309a114c68f1105 0x78447342398122 0x267c1cf8c4483c3 0x11744a6803906c6)) (q (w 0xb142c183930d56 0x114c2478b030cee 0x123c34d8b3c8073 0xd4401c8b0308a6) (w 0xbf409084b28073 0x19dc254836301ea 0x123c0dc8b03130e 0xb146144121858a))) (q (q (w 0xe0c01c423b891e 0xd44581823b0242 0x4860fb80608073 0x23b2122c6150055) (w 0x15d42b78061084a 0x94607a828c8493 0x94e347839b11e9 0x94a138c26d04bd)) (q (w 0x182c01540398072 0x9fe302826884a7 0x182131c26300c1 0x1a4c01c4281832e) (w 0xa4630382688073 0x95a152c26f0511 0x8ec1844257860a 0xaa11dc2c5091e))))) (q (q (q (q (w 0xb7630582c78d12 0x65c2c889c303ed 0xd3c01841978ab2 0xa720fbc2dd0063) (w 0xd440fb802b0476 0x123c14e41f785ba 0x305c3b641b98372 0x6e40ad87e08477)) (q (w 0x3d401587bd058a 0xe41a881f70426 0x384459403985ba 0x1a3c01c40d781ae) (w 0xdc14884828073 0x21f201bc0e1021a 0x30c42f2410d8882 0x5520dcca810afa))) (q (q (w 0x26c1f281f79a06 0x3d401c8471003e 0x206c0f6809105fa 0x22426a808a803f) (w 0x7c220844b0bda 0x185446c83930256 0x149c3b68b2b032e 0x206c17e87df058a)) (q (w 0x1ef200fc2131232 0x2e8a044c0f502da 0xc1448c8089003e 0x6745d1401f8426) (w 0xcdc136825f1286 0x246416285a31036 0x3646ea40898d12 0x11c41018c290962)))) (q (q (q (w 0xac30580888117 0xb1401c808b0036 0x9a413889428117 0xb14310808a8257) (w 0x22c12b812a8117 0x22e2d18181058a 0x222095c6890489 0x49415140898116)) (q (w 0x36d4030408b826a 0x168c580808a824b 0x5b634780888117 0x65e43389490fa5) (w 0x11e41c788af10e1 0x80c48f8afc8407 0x19943a189e5032e 0x21b20cbc4711a36))) (q (q (w 0x34b2101c7d91296 0x273c10181970af2 0xc6472a834d0346 0x2ac136825f06b6) (w 0x11840ef83370b76 0x192423884b10202 0x604162867f04fe 0xe42d1802102da)) (q (w 0x30a43108856848b 0xb14344802b048a 0x68a122c5a30042 0xc6472a819703d2) (w 0x80c12f804106b6 0x1164136841b15be 0x11840ef83370156 0x91408381110962)))))))) (q (q (q (q (q (q (w 0xe4238816d0d1e 0x604162827f0c92 0x1ef2020c67f0b46 0x182c0b6c7e102b6) (w 0xe410188f88303 0x21a44908926832f 0x77c0d286150faa 0x2240cb80391362)) (q (w 0x7a633f80410d1e 0x80e3ea894b10d1 0xe4c136808b0301 0x4ac1018621066e) (w 0x2240cb82c503d2 0xe433f80410d1e 0x104305891a8083 0xb1c22c867f0d1e))) (q (q (w 0x301434540418d26 0x23d2044c46f08d2 0x52c460401f803e 0x22e47c886d11a2) (w 0x3484349865f032d 0x1a3c0b6414b8d26 0x182c0a5804101ea 0x52e02082130056)) (q (w 0x1a4c16e867f003d 0x7e347814b0082 0x4ac0a5c47711b1 0x4ae16e801f01fa) (w 0x10b403988a105a5 0x1aac0448c0508ea 0x3f446489570726 0x3d4109803908e2)))) (q (q (q (w 0xca412181df08c2 0x19dc0f6832f060a 0x9ac16280410256 0x1ce34782dd003e) (w 0x1a8c05582e30d51 0x84c015861311fe 0x3d43de824308c2 0xcbc3478907071e)) (q (w 0x104095867703da 0xb7400f826b058a 0x1a3c47a803900e6 0x18200fc69305ba) (w 0x166c030403980ba 0x1760d587128083 0x23d2039c1f300c1 0x2346d640898c1a))) (q (q (w 0xdd2095c15502a2 0x9ac2d582a90366 0x18c0534181856a 0x35411a87d100fa) (w 0x60439482a901be 0xdd431483ef032f 0xeac315826b05d6 0xadc1358269056e)) (q (w 0x65a0efc3ab0e9e 0xf6410f83750676 0x1d3c0ef87e10e02 0xa3c1d582b70c76) (w 0x48c315865f04d6 0x1f40108c40832f 0xe841ec87850bca 0x11cc17082a901ca))))) (q (q (q (q (w 0xd0c315826b0572 0x7a621680a683bf 0x179404881b3045a 0x1e1415784bd00fa) (w 0x258415480eb01ca 0x7b61a1862b04d6 0xb4048822d0375 0x183c3c4802d89de)) (q (w 0x13ec1428c850106 0x48c315826b0562 0x27a0ddc7970686 0x29c2ed8067096a) (w 0x244094807d047e 0x147411e814483e7 0x19c1418b92828b 0x321425a813f06fe))) (q (q (w 0x1dc03e809f047a 0x1e1430787890252 0x6ec07780eb01ca 0x35740ef879703da) (w 0x5dc0cb8c7f0e96 0x48c293816f02ca 0x19ec0e64067869e 0x19c3c6867501f6)) (q (w 0x2042668226813f 0xa220cbc1ff05d6 0x6ee15b826b0322 0xfb413280a11a19) (w 0x354208806f0ff6 0x6ec19d83ef0552 0xd3c091862b04d6 0xcc415b83ab00ce)))) (q (q (q (w 0x5843e840a1813e 0xadc10f41bb8ea6 0x6ec06a81df8c56 0xcc41d5834f0822) (w 0x235a050c09f0142 0x2a840ddc4a1095a 0x18ac2c383f10396 0x305a0f6c2b70756)) (q (w 0x37c06a87d10376 0x5643ec874f03da 0xadc1d5806702d6 0x1f6a0ddc0a1013e) (w 0x1f442c481ff8c26 0xbe406f80d501f6 0xeac3ec879d03da 0x80e11d88b283db))) (q (q (w 0x5444b872f0cc1 0x1d82113c0d501be 0x4441138c17045e 0x19ec101860f056e) (w 0x8ee06a80df056e 0x182c46c86a31ad5 0x12b409e82f901f6 0xd3c091823b0942)) (q (w 0x2840dd81ed02c2 0x35e211dc09f00ce 0xcec39482a90dfa 0x1fec03e819700c6) (w 0x35411d87b50eca 0x48c315826b01be 0x58415b83ab069e 0x27c05081bb03da)))))) (q (q (q (q (q (w 0xd4083406780ce 0x19c2c383f10396 0x18ac04f82b70142 0x183c01688d080cf) (w 0xa1447a8d370106 0xd0c44c84fb05c2 0x1ed440587650fb2 0x5d40b8826b0cfa)) (q (w 0xb6033816702ba 0x72c25e809103d1 0x3ac135829f18ba 0x7ca04fcce900fa) (w 0x9ac15482b90afa 0x1b2050c3430c56 0x234405085e506ea 0xaa415c88f50c1e))) (q (q (w 0x202c315826b013e 0x27e0778ce90686 0x27c15a8181060d 0x1d943ec8ce90686) (w 0xb433e862b0f6a 0x5c40ba815d02ce 0x1dd2016c06701fa 0x1dca033c16702b2)) (q (w 0x1e32033c067038a 0x27e63f87d902ba 0x1dc04d844b1a6d 0x2e0c01f86470286) (w 0x183c4688129028a 0x202c47a8ce900fa 0x40b881750eca 0xb433e809f0686)))) (q (q (q (w 0x2867308796807f 0xb405d8001007e 0x195c1a08462807f 0x151c135803f056e) (w 0x5943ce403f805a 0x5643da414382de 0x3f41d58143040e 0xfc33e865f051e)) (q (w 0x35746f6878c828b 0x19f401f8145032f 0x51633e8196807f 0x2044a2806d0f09) (w 0x17943c681770e96 0x1fea0ddc375013e 0x1d94040894500da 0xdd40dd817102ea))) (q (q (w 0x27cc44c81830bca 0x19f404f83430326 0xb401f826b028a 0xb61a7803f03be) (w 0x12b409e815911ad 0x18c3a7403f8942 0x1b63ce87d102d6 0x58400a80630e99)) (q (w 0x44406a806d02b2 0xadc01f810b1852 0x1db43078760802b 0xdb419f85d4807f) (w 0xadc00a834f04d6 0x5406d82b7020e 0x36c15b810680db 0x18841ec8316828b))))) (q (q (w 0x22cc3d28511023a 0x1254250834f0c1e 0x27c208ec063095a 0x15ec1ec81890672) (w 0x60e39b86c104d6 0x22f40c9c32b0aea 0x32bc030811d0296 0x12ac09e816b007e)) (w 0x2bdc0bd84a1095a 0x36c0368145008e 0x48c15b826b002a 0xac34f01fa))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2040039),(2,819742003801809029),(4,119860593524869),(5,136901614182452),(7,119860593524871),(9,119860593524883),(10,8301859077673282183220),(11,1035945023558852713),(12,25388475337673277540737030),(13,139102516093015),(15,12953264180),(20,136899801382942),(21,138548733771828),(22,140200013996084),(23,55616232946437636764188688),(24,16980123768),(25,5152358501369786958547311617540120),(27,609131789255613014816194617396),(28,84121834545192),(30,15369674953),(31,136353670103056),(32,16712015912),(33,9076798002144061153427),(34,36890438091371539232572340068531896455),(36,8707894651364685422644),(37,127008962355252),(39,8707908152267560583343),(40,9150485859658302169097),(45,136352394838069),(46,2109625638609076444636702149255176),(48,1376296),(50,9150242665829321605160),(51,86871888822337),(57,8560118003803140194344),(59,631411987924170235802385686580),(60,963854440950579265),(63,8449572657244570042420),(66,9335079439123485098071),(67,712789),(68,136354475057248),(69,628942759225107183849964208200),(71,959379433189515409),(75,6862963503626974257287),(76,8301967165713808564359),(77,7674683293264038183045),(78,140204376522816),(79,123155906756673),(80,136354743910424),(81,138546787385408),(82,1121523865061089332),(84,626472017524212379006812201012),(85,139649050722388),(86,102266460979345),(89,71939794170730649237487668),(90,968375085223256199),(91,9187509991233014669364),(92,136353669906485),(93,127008962437172),(94,1139536611752910900),(95,986405427054092428),(96,123709756711065),(98,76170222711481077169332276),(99,116558836736030),(102,140204644991072),(104,74961702855361106359713912),(107,9150553418602596302968),(115,8191327264457341788307),(118,125359359688800),(121,138552693170260),(122,106115556941876),(123,9076843046387410673871),(124,8322211925),(125,138546787024920),(127,51510160965147787008143367013698682896),(129,936843840786145422),(134,9150566960191360868472),(137,136902620020800),(143,117658012852310),(144,8560118009300698333224),(145,12886237208),(146,9187586560124268249128),(148,1148538315798208669),(149,5030587284512900177438913567162488),(151,1144052860663316669),(152,139103522725975),(153,117658012811350),(161,86871888371777),(164,1035927981531652233),(169,4564086919728764849666207499100212),(171,549708248595942827329437540497),(177,23204104089961263087852693993514557089405612376184),(182,1116979579476443233),(188,89464311009554755215458329),(189,7785390790849468743732),(190,1139534415213011097),(191,116561655931021),(192,74355948520328650103693364),(193,62643601717866254158833699666440560648),(194,9298194951023394496617),(195,8449478081654073696308),(197,139098421985304),(198,1139536058171293783),(199,986405429000265885),(200,95119098552372),(201,30575955985151166396836233113885810696),(202,92919806599220),(203,123155772538945),(204,126457260597391),(205,76472970765273749857050711),(206,125905692565556),(207,125905155432500),(208,774711505958502453),(209,1026915284316102788),(211,315820422504798833245773783998715251843097),(214,74960153085633745264771124),(215,10847144907794660253702),(216,139101643276352),(220,631412290155625139459679387700),(222,1031443076353794181),(223,125358553890840),(224,8449478085502699847732),(225,9076843046387410395271),(227,819750800968704134),(228,7010605008561659625614),(229,1035923583082487942),(230,136349643415576),(232,4464575984432985858073),(234,136353670168600),(238,116558434082840),(240,136353804877910),(241,38387195238940657437827097),(242,4685968447312595968073),(243,83571004596248),(245,116560447348790),(250,139101643669576),(251,614085361879016132741713395832),(252,977398225181523992),(254,139103590449315),(255,125354929791006),(256,864776900563443736),(257,614083548268898756466844827664),(261,571997517233665424539738456211),(262,102266259734690),(264,85771571437633),(265,139101174472756),(266,968384431474811025),(268,8744788131264694026292),(269,8043730788922128744582),(270,38387453524891682856165417),(271,9076662876560906436660),(273,5030594720313163676065938511486998),(274,9408956492909435781240),(275,557128332012102706636218073116),(276,136903559659584),(277,8523368657784918974599),(279,64382088985431893978685492),(280,574474001812039479450957791369),(283,609138438975003871660595593416),(284,6457121621556275019912),(287,71937838568131166416920721),(289,100616321048628),(292,554652753611440387053167648820),(293,138552828133500),(296,869295894159401012),(297,138548733747252),(300,7563881222285657440391),(302,477898356109135971996419629198),(305,12953460776),(308,103366442500148),(309,12282388532),(310,12550823988),(311,12013690932),(314,8191322758108935544991),(315,123159530176599),(316,138548129767440),(318,9408879935014238273736),(320,125905154768936),(321,103916265316404),(323,65289927291497307480203399),(324,101167016476724),(325,103366039732276),(326,103366442385460),(329,572010482681241625),(331,123159530414176),(332,7969961827575354613913),(333,8191210155471250104462),(334,136353669947512),(338,101166076813364),(339,855785096552431766),(343,828757449729155124),(345,106115288719412),(346,101717107875892),(347,101717107744820),(348,136901614297140),(349,923334690366128264),(350,1022615248536987143355796742169),(353,106115288604724),(356,101716168220724),(357,9335092958719668560078),(358,136901614051380),(359,16913301557),(360,92914571714612),(362,7859029134062751211572),(363,7084382990302365024309),(364,9150449853405433495605),(367,4464440867097980248089),(370,75264709041973067997454471),(371,8523364153085175996551),(372,139652339056725),(373,103915459944500),(374,1026900988382969977),(375,9224385467181551575197),(377,9076653869361651695668),(378,59847953106111429574983815),(379,138555176222816),(380,1139511321576022068),(383,103916399468596),(384,138555175993397),(385,455613017328971890674704285712),(388,65289927318511757613383732),(390,139100905775156),(391,1008893187614048321),(392,1139511873076699188),(393,7933045821429597528223),(394,76170444067899767201562677),(397,123159664599136),(398,846777897297674292),(400,1135037413527888044),(401,139102583242838),(402,1031441426146074720),(403,136903559659573),(405,206716306792489),(409,138552828133497),(412,860288145685758111),(418,1121499673590530100),(419,138552692867125),(420,9076626847212521046068),(421,76775866208405513500278836),(426,116558702518300),(430,9113547359708362563741),(432,1135044010932404277),(433,887298196832829572),(435,950348591616016516),(436,124804368744580),(438,855785096552194183),(439,1121516718168203417),(442,851275997957562420),(448,71335183677961896652873934),(450,954875284611965060),(451,1026932878649892996),(452,1026937276964839556),(454,9335016377178527531072),(456,9372022455321329352886),(457,125908377215129),(458,137455463973027),(461,123159530381408),(464,136901479923764),(468,846777894210412596),(470,8486484173537817460935),(471,1035945575462789254),(478,138551418126456),(479,106115154288692),(481,74356059178275094828253334),(482,106115153993800),(485,1139527816062410804),(486,5131994374424140835062396730089526),(488,1139537163924217958),(490,1139533865389334624),(492,101167016550452),(495,76169411045734638318485556),(496,125908377215139),(497,15053020595190753755202),(499,923326993851793540),(500,1139514621251829812),(501,103366442541108),(502,932334193106534532),(505,986377388634980484),(506,140203236565190),(507,1139528367697477686),(508,9076626847213594787892),(511,1116972980930379861),(512,9335034403677772824780),(513,1022420481855488052),(515,124806919127092),(516,16644735101),(517,968361341596360756),(518,1121496367135899673),(519,120411020501149),(523,1121518367436087494),(524,76472417308913291784069273),(528,932341889620869256),(533,9298280537012460027928),(534,8412544057810801991732),(537,9076667383459068690484),(541,136903559741526),(543,1139516820879081524),(545,8302034751047589240989),(547,5152341173534668555024111376777366),(548,9298127371192272715900),(559,869298640253255708),(561,6789203555527171481652),(569,1121500773101920308),(571,1121512867729408024),(574,75263565330339593451896860),(575,999917878962077846),(578,1013428127551529110),(585,8449437548707335872564),(587,557139516457718228401601708084),(601,968358592548855860),(603,136902083084341),(604,15302557821),(605,9298280511169976664088),(606,1031425481684066356),(607,127008962699471),(609,140203236565127),(610,5152356036976606814653965145800890),(612,74959046177398833338679416),(613,7969961827575153287321),(615,1010196854899879905402200621122),(616,127008962617545),(618,8560320691626237272116),(619,2150173130585465956269840052797468),(622,1013431426018943109),(625,1139540462795194525),(641,564565947324812473158914457652),(645,959367336615452819),(648,945840594210676788),(650,16710893621),(651,1139528367697264668),(653,1139536613296603300),(658,1071984270166769830),(660,1121512867729973332),(667,118761551593619),(676,1121523864993734708),(679,116556286443604),(681,138551887462453),(686,1013428127954034847),(687,1026874047126208537),(689,9298194966416557285481),(701,101167352021044),(702,77075551877505264414498868),(704,9187523500929902125108),(707,9076622339214444511284),(708,1031424930250530868),(718,136904500314208),(722,136903425425461),(723,954868680629059609),(724,16979329088),(726,140203236565158),(733,9372053976120137269300),(734,12618144960200965808201),(735,8523251547150365147188),(747,93695551342177160307925014),(748,138555109081141),(753,69219231389185426411004063),(755,1139533859148005463),(760,5152286701149666038393783142457480),(784,103366442246196),(795,1491011),(799,1335320),(802,125356540403766),(804,135802304004148),(805,1144052860663316666),(808,125357211492416),(809,6789185535631103860788),(810,103365100068916),(817,12349366324),(819,68916741670855888661446813),(820,138555311210687),(823,65289779514856343205986449),(824,16711442556),(834,1026900988382969941),(840,135802035404852),(843,139103724937380),(844,1134993975838253121),(846,1139511871801630772),(847,1139511871331786804),(848,549700692145365843257385468049),(850,1842008532686258180),(851,8560320698774203703348),(854,188570405363750),(855,1860056472474886199),(856,136903560691836),(857,7674561686727914750087),(858,9150598491985956544632),(860,3350823),(864,3547433),(865,14228414585),(867,15237582615368918556697),(868,16912769145),(869,1139536614974365860),(870,9076622332068021608500),(872,1044961022799355956),(873,16710631477),(874,3137847),(877,3547447),(879,102815344336948),(880,3547457),(881,75264044945690460454854788),(882,138551350698048),(886,3481929),(887,3514697),(889,1139531116677685405),(890,8523364128893101547655),(891,123709488275613),(892,1026900988382969956),(893,1134990677303369793),(897,572004986129932319),(899,549710363957796167558068674705),(900,9371954918371362455710),(903,628940642424331266672783704206),(906,3383655),(907,3449191),(908,3481959),(909,89464975092337560468619289),(911,954843394345042004),(913,864771401797632064),(917,1134987379439861884),(920,1139534415280120018),(924,1143994578694602878),(925,963850593599782998),(927,3383679),(928,1144037465621373086),(930,923334691171475592),(931,129757876101316),(937,657604719426961424),(942,7932955736241568268438),(949,8597155632980245938341),(955,631424986976031819071848169606),(962,684627416702812184),(977,9076784491345179041942),(978,1139547059529613432),(982,819735405523927094),(999,1139534415213011140),(1000,711649014467035166),(1007,869299742987010207),(1011,1400689310483095607),(1013,628933990896997336276363714585),(1014,572023680109625406),(1019,1035908187637710950),(1021,1008886589873487968),(1022,1071983720276877513),(1033,1121514519010779269),(1038,1040449724912705683),(1067,1116972980930379901),(1073,139654621462654),(1085,1026939476592099475),(1086,1117012568181407864),(1102,9076770979995400216723),(1104,1135030266232430748),(1108,65289853509024612403519621),(1111,572008833883758614),(1113,1116972980930379896),(1116,7969880750134456926341),(1126,8043748802220925706402),(1144,1031448024223228109),(1145,954843394345042045),(1159,76473265944715673285705885),(1161,9335092958719869878472),(1162,7674764365205096071313),(1167,1540287703718486089),(1171,1720444883153903647),(1175,180875971715142),(1179,1139536064413335652),(1180,188579062997086),(1181,138003475005653),(1182,3468379737512246435871),(1183,9408839395470833500310),(1186,846764151657357452),(1187,689133764974657566),(1189,69824827285535),(1190,972894631594893445),(1193,4685909891718998056985),(1195,977347095474798616),(1196,7674633757517367353480),(1197,977365239832772680),(1199,8191322753158112985223),(1201,69823657410009289765077124),(1205,7932955736241568268447),(1207,1013428127148531847),(1208,1720444882952658999),(1211,609136020532996765652469620886),(1212,631425288912419899384035377314),(1213,8781663611061588770958),(1218,7933005284632488460420),(1219,120960709206169),(1220,116561118437440),(1221,1139529467276443805),(1222,990895282786115731),(1223,136353670496320),(1225,1121523864859762841),(1229,9150409306713055330424),(1234,1013406133157740684),(1235,1139537157682937943),(1238,968358042658701342),(1247,118761685950660),(1248,125354527137816),(1250,9187433413538822389784),(1251,1121498015665127448),(1252,138548666081304),(1253,1396185707835744294),(1254,136903425425472),(1256,42207532655818064223487422192606650504),(1260,8560262140434176311432),(1263,711652310518341656),(1267,572004985794191382),(1268,4685936913317500559391),(1269,210560637919270),(1270,572008833883758630),(1274,3514711),(1275,2810167),(1278,572008834085085222),(1280,116558433525784),(1281,116558434115608),(1286,9076816018191838306482),(1293,139654687866944),(1298,1031445275444158597),(1302,139654687867004),(1303,16711139452),(1305,1139538264443338916),(1306,7379454324941129851014),(1308,990895282651799685),(1313,864776896872185881),(1317,4685909874125201203225),(1318,136897519951897),(1319,138553766936629),(1327,8560320698775009263749),(1328,1121523864994226360),(1329,71939646587759314225987749),(1332,7748456757111532208275),(1335,9187586561773334364313),(1337,981897982156128310),(1338,89464347903039054343880729),(1340,954848889419759681),(1344,936844940431990920),(1352,900799093062967305),(1354,9187586560124268388536),(1364,8523224525002509770911),(1365,1612398074985766950),(1371,1035937873579024425),(1373,16913170553),(1379,1040457422433992870),(1380,99135754568056224505733137),(1381,74355727132375417770549383),(1395,990895283188768901),(1398,532369834232725859626782916743),(1409,118211795779737),(1410,15302557817),(1414,138553766936697),(1415,16913301625),(1417,8117540287060575830148),(1418,15237582618668124790857),(1426,3837386676580274069545),(1433,13208337187766832390185),(1435,9150589481488032718968),(1438,8412688192243150422148),(1439,4685909891719199383577),(1443,8707908164912011403409),(1444,68916889244808477935108253),(1445,120960709206217),(1448,9150553421901131186296),(1449,210015244132399),(1451,990904630581108881),(1452,9298127387684947132540),(1453,118759605084183),(1465,120960709206212),(1468,108312969494662),(1471,314467903397401870129397424169),(1480,932341890560434316),(1487,125358687854678),(1489,136354743689336),(1490,932332543772033160),(1491,140204376555640),(1492,9335169515514481582200),(1493,1139540462862303419),(1494,227053312335894),(1495,138553767657556),(1496,136352394887288),(1500,210022760964190),(1505,138553766740053),(1506,1139514613868953628),(1513,136903627808964),(1514,136903963369685),(1515,936844940431990924),(1526,8560262138234951311495),(1530,8560262142083443769477),(1534,936845489248256133),(1535,136903559970902),(1541,972888032779903109),(1543,1139534415280120004),(1546,7010591510958125006983),(1547,972878684850626693),(1551,4990042280206309504225034221305990),(1564,129757876101284),(1565,828746454143213701),(1568,6457112614357020278920),(1570,9076770979996407218326),(1573,6494042131301458346120),(1576,1121514519011074232),(1583,1540278906014588953),(1586,76472675441733133778788497),(1587,9371914347487110922366),(1590,9150598493085333971064),(1591,4685909891719199383574),(1596,86871083065409),(1597,1013430876733325465),(1604,1108012517094449353),(1608,8191345248066774179987),(1615,11437553330685045162015),(1617,9335178530960543547549),(1620,9076770979996205965462),(1623,828755250437603473),(1624,972864940955205767),(1625,118761551708365),(1629,1121518367436087431),(1631,8191327264457945768071),(1633,574473699433001609407595872390),(1636,4685936917165254303785),(1640,3800421132487614603286),(1641,14093884482798926438455),(1642,75264118773201901591314632),(1643,1121515609998917656),(1646,1139528917520589001),(1647,614085967227608363417778438289),(1648,1139528917520195737),(1652,8264965591174996852832),(1655,125907840344228),(1658,120960776315027),(1661,11806488200064943972400),(1663,1540287703248609302),(1665,9150301217023463555192),(1671,138555109965948),(1674,1121520014622662806),(1677,1144031963700273247),(1678,138555109965944),(1679,1121513419298078873),(1682,136354744500320),(1684,8264857501485405077600),(1685,138553498476640),(1686,9076843046387410395302),(1687,136354475253856),(1688,1116978477548707905),(1691,1008926177124515936),(1698,968384431072133265),(1702,70125556787483129102409863),(1705,933476915841682148304714448951),(1707,3800421132487614603289),(1712,9076870068535266394247),(1715,9150337241971252297848),(1717,136354743648341),(1719,628940642424331268322051145870),(1722,1139547060267106424),(1723,89464975227449398050234376),(1727,127007486189734),(1728,38387859353261304466300969),(1734,115461677083684206663426110),(1736,139104864944248),(1738,136899398729752),(1742,13909417045358889328681),(1743,1860043277261791305),(1746,138553498271829),(1749,138555109081173),(1752,1035927981732978822),(1760,139104864895072),(1766,125354929463326),(1769,972861642219069573),(1771,9150296695277598728215),(1773,8412724196295184293984),(1779,128108607766600),(1780,7969822189595405615158),(1784,1121515066753278105),(1788,8486511172590022500448),(1799,124809201172684),(1800,136354743648309),(1801,125359358738485),(1803,139098422444056),(1808,1107986675685154966),(1809,557121078272726585324201902213),(1811,8191286718314182787217),(1812,8301967182756440096913),(1815,1116998268758007833),(1816,139103254282336),(1820,1117015860943790105),(1824,1031444175731146949),(1827,1031441426817859781),(1832,125354929758238),(1835,711652309847171095),(1840,125354527105048),(1844,136354744402004),(1848,515045625780947561594412564625)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2713732 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x54036c2f904a5 0xdb41ec8338823b 0x1a44179413d84d6 0x22cc15780210672) (w 0x5ec534811d027a 0xadc06d8d15020e 0x541a780fd0246 0x52e15b834a828b)) (q (w 0x246c4ad89e9120d 0x10b403f860b0fc2 0x125429382b704d6 0x1f5416887d68377) (w 0x514037803f02c2 0x42c24a84a11a2a 0x52c31781bb056e 0xb41a78d150216))) (q (q (w 0x5417c802b056e 0x584101414b828a 0x183c11341bb8fc2 0xfc0b080c6838b) (w 0x6ec0e28063045e 0x37c06a81010d1a 0x3f409182b70296 0x51400a8127069e)) (q (w 0x1f84111891a802b 0x44406184ad023a 0xb40a28015020e 0x279c47c4015856e) (w 0x31e00a802d02ca 0x129c2c48dcd08ed 0x3f406387e10fa2 0x35406f80db0186)))) (q (q (q (w 0x1f4203cc0e300f2 0xc3a063c7fb02ca 0xf54129410198f2 0x305c03c80e302ca) (w 0x37c06a80c70202 0x394415b801501b6 0x16240808c1700f2 0x36c06f80d5018e)) (q (w 0x1ed203cc015056e 0x194c108876502d6 0x18c01086910b0e 0x3f409182b7020e) (w 0x31e03c8015069e 0x5ec09e8a690ff5 0x3f409182b7020e 0x9240c1832a81bf))) (q (q (w 0x48c09e87fb008e 0x18415b834f01fa 0x51631285ba823b 0x230408e814b91ea) (w 0xadc0838caf00e2 0x1ed40b58765005a 0xd3c03c80c701be 0x37e00a87d9002a)) (q (w 0x1843d781930f79 0x50c108830300e2 0xd3c07e8123051e 0x41c023817702de) (w 0xadc03c80df028a 0x1b6036811d805a 0x4f419f809102c5 0x118c03687e10eda))))) (q (q (q (q (w 0x3f4091826b091e 0x41c0bb8015069e 0x1e406f81450216 0x1b608e802d056e) (w 0x51466f86310695 0x29a43a94161856e 0x1b40b08101027a 0x5dc083817b023a)) (q (w 0x48c15b802d01be 0x1e400a834f01fa 0x514697406d818e 0x5943da82f90056) (w 0x5403c806d02b2 0x77200ac02d056e 0x27c0f3878b0dee 0x1b60ae80150282))) (q (q (w 0x182c03cc6870fc5 0x3ac60a406d80da 0x11b4348833f16f2 0x13a433184630a16) (w 0xcca063c5f904d6 0x18c403680c70622 0x37e0f3878a818f 0x1c7c0758acb0d65)) (q (w 0xabc1758081128a 0x388c09a410184d6 0xdd208ec07d0752 0x1c7c03e811d17ae) (w 0xce417980eb01ca 0x1aca080c8030202 0x183c0804135806a 0x1b4319803f08a2)))) (q (q (q (w 0x5406f8171018e 0x29c54881d68203 0xd9c39b80250d82 0x8d4116846d0c6a) (w 0x125c00b8a35034a 0x6041548b7900c2 0x2aa419f818901d6 0x142c144834904d2)) (q (w 0x404274866308c6 0x1b400a826b01be 0x124c5824017818e 0x1bdc71082f30672) (w 0x1b4063801701de 0x1d2c0ba8764802f 0x5c40bb878c804b 0x31e1308aec80db))) (q (q (w 0x1fea080c26b0f0a 0x2040808175018e 0x38841798339055e 0x9ac31880ef0816) (w 0x5c0368025013e 0x5d418d40c7802a 0x5c00a80c701be 0x31e0a28796802f)) (q (w 0x5c016814b02ea 0x31041544101802a 0x1f419c83750042 0x18941ec82690512) (w 0x48c3cb87850043 0x84674413d84d6 0x4f40ba880b11ea 0x9408080eb01ca)))))) (q (q (q (q (q (w 0xd3c135809f00da 0x2692010c017002a 0x266a072c09100fa 0x4f607281018d1a) (w 0x4061ba811d0201 0x4f4080868d1035 0x1f840ae87968203 0x84080868d023b)) (q (w 0x1e5a080c015002e 0x8400b80150d1a 0x5c4346876c827b 0x8400b8101027a) (w 0x5c40a2876c8203 0x31c0808017005a 0x40400b8015005a 0x5063468020818f))) (q (q (w 0xdb463680830d65 0x23408183390d42 0x21f20a2c4511036 0x72c1778bd70106) (w 0x38a40d685f50bf2 0x114417985bf054e 0x1884459414b828a 0xcfc19c8375055e)) (q (w 0x1f8440d81450296 0x31c09e815d0282 0x5e00b80210202 0x863de81670f2d) (w 0x31e3d9801b06a9 0x31c31880ef05e5 0x5c033860b0f7e 0xd52080c167002a)))) (q (q (q (w 0x31c1ef413d8aba 0x9ac0b38101027a 0x5c0cb8067069e 0x67458240c7802a) (w 0x182c07d83e9063a 0x15741fc82f30672 0x48c06f863101de 0x65c033834f018e)) (q (w 0x65a033c015002e 0x5c03380210d1a 0x182c0104017802a 0x19e00a80170572) (w 0x59c03386870f7d 0x65a033c015032e 0x3ea063c0150d0e 0x19c06380df8c16))) (q (q (w 0x5c15c80150042 0x5c15c81cc80cf 0xcc0ee40c7802a 0xd3c01680c701f6) (w 0x5c15c80150f2e 0x31e361881a8067 0x110c3d1821b0901 0x14344b784850922)) (q (w 0x1ec26e8a388203 0x40c0588b91011a 0x204228826105d6 0x102c080850d0e0e) (w 0x31c01f863101de 0xad415c80150dee 0xcc0b88067002e 0x1a841758a38807f))))) (q (q (q (q (w 0x4d445940b18256 0x20c5eb83751472 0x38a435a80b118da 0x2c6228826b0562) (w 0x2e440a386b50275 0xdd404082610206 0x31e228833f0672 0xd740418bd70419)) (q (w 0x2340588c6d0206 0x28e4459899b0256 0x31b2058c0c708a2 0x55c04889a50106) (w 0x26a080c45106ea 0x38a4049899b0536 0x114427586b518da 0x26c4c680b08137))) (q (q (w 0x26e3b680c70202 0x2c60758e29001d 0xd9c307846d0e3d 0x4fc04180b106c6) (w 0x263451c81390232 0xce4040813e8163 0xa8430440b18162 0x4bc0a6801306ce)) (q (w 0x4b4041800f1c1e 0x2694072850f0a0e 0xdd419c81570122 0x31e228826b05d6) (w 0x31c05884e90665 0xcc0b8809b0d0e 0xfc00b82b900ce 0xae404d8279005a)))) (q (q (q (w 0xcc0b88067002e 0x1b2440d403f8d0e 0x1a1c00b82b9007e 0x5c15c8089007f) (w 0x8fa044c03302ea 0x1b7c1ba80ad1772 0x29d40c481a50516 0x1cb4360873f0e36)) (q (w 0xc94460832b0e6e 0x202c15a806104d6 0x23b41cd82b911ea 0x5c401280670112) (w 0x23d401688f9002a 0x5d400b82b9007e 0xd4c3f640898066 0x23d401688f90112))) (q (q (w 0x5d400b82b9007e 0x13cc632402d8066 0x2041308b911a6e 0xf54379870703f6) (w 0x34ac40582b911ea 0x94033802d09ee 0xfc47a801502e2 0xcc0ba80170572)) (q (w 0x376c05d8df8805b 0x5d401f88f5005a 0x5c15c82b50066 0xb4305811c805b) (w 0x1e400a80170572 0xb404f803302ba 0x6c1fb4015802a 0x2043ef401790d6))))))) (q (q (q (q (q (q (w 0x23412e8155014e 0xc2c51c87ad00ae 0x1eb2016cc910fe2 0x324416c8c3b016a) (w 0x1202016c0dd005a 0x37424d86230cde 0xe9417a40339922 0x15c0aa8a730466)) (q (w 0x4fc3d680910106 0xb41868a3918ca 0x1bcc3f88c910066 0x20c12c402d81ba) (w 0x1bcc28c8a7300ae 0xc3411c82d88067 0x374c51c80630936 0x1eb201fc0dd1876))) (q (q (w 0x319409b803f022a 0x29cc04187f10066 0x4fa019c6f30a32 0x29cc04180330616) (w 0xeb2019c6f30a32 0x11411c89590106 0xcc4af802d0dea 0x319404680570de6)) (q (w 0x129c43a403f8fe2 0x32c401f83f7002e 0xf34042403f80ae 0x11bc33787ad0706) (w 0x21d4253898b19ea 0x21ac1fb80170832 0x3192022c03f0fe2 0x1eb4037807d0472)))) (q (q (q (w 0x1140198c91005a 0x215a016c7f1007e 0xfec26b40338d1a 0x116342871e807f) (w 0xd8c0198687103d 0x19e340881a8067 0x19c403cc6130df1 0x2161b182ed1036)) (q (w 0x163451986170e55 0x2261b48b79010a 0x188c1ca86790989 0x246000820908a6) (w 0x198c0f182b90fe1 0x1a3c04487390fea 0x18fc01987fb0cf2 0x24439d80010fee))) (q (q (w 0xda45bc8a3307c2 0x23cc1b180850b1a 0xda42c68a330e56 0x1c8a042c08516f2) (w 0xcc3fd81750d12 0x182c1b1863f103e 0xbb2019c0851166 0x19c395803303fa)) (q (w 0x1a343fd40678e56 0x226344872a810b 0x347c39d801b1165 0xd9c39580331606) (w 0x1a0443e409180ce 0xf9c1f683f30036 0x1e12033c72b00ce 0x1f3c3fd809102ea))))) (q (q (q (q (w 0x1cac01980890e46 0xa62033c0670e76 0x146465f40898932 0x9603680248123) (w 0xa1a036c00119a9 0x1894172409b8932 0x29e00f8152813f 0x18203bc00700ed)) (q (w 0x64403040ad84b6 0x31e2ca80608163 0x182072c59f00c1 0x15fc03040eb8b22) (w 0x48e2c280608203 0x182095c2bf00c1 0x994030412d8586 0x4de1278060826b))) (q (q (w 0x18209dc24d00c1 0x1d4030406f80de 0x1a6034806080eb 0x18202cc05900c1) (w 0xad4030413d832a 0x5060d98060827f 0x1820a2c1b500c1 0xb240304147836e)) (q (w 0x2e00580608297 0x1820a6c1ef00c1 0x73c0e3406183e2 0x55e0e781ca82a7) (w 0x6820b0c1cf0345 0x73c16d4163839e 0x1ee0e7807a82f7 0xb620c0c1cf05ad)))) (q (q (q (w 0x19c0224183839e 0x14f42c683fe808b 0xcc1b480450b62 0x11639580670e3e) (w 0x112033c1c10865 0xa042a041918c16 0x65630b80448327 0x1c7a0d0c6150089)) (q (w 0x64445981a117a6 0x3ac2a041a18066 0x11414080788347 0x54a03cc0450c2e) (w 0x3ac0c941ad8466 0x6860d0873a8327 0xcc1b38d1f11e5 0x64445980fd0c7e))) (q (q (w 0x1a3c3914033808a 0x1fdc33c873903c6 0x21401987850002 0xd140ab80788067) (w 0x192c09782a9040a 0xd9c1f986090cd2 0x189415c86790cc6 0xda401987ad04d6)) (q (w 0x22cc00080450c9a 0x182c019c1a1032a 0x4b40624045808a 0x21601e8a4e80f3) (w 0x2242097c1350575 0x68634781918d02 0x40d9c68f1111 0x2b409b820c836b)))))) (q (q (q (q (q (w 0x34628480d0815b 0x6de2d9837d0a89 0x21d427b80c30d41 0x206c62f891f19fe) (w 0x6c45e41bb871e 0x3640698044838b 0x13bc1be846e838f 0x115c04f80328397)) (q (w 0x307c622409f8c0e 0xdcc2c789d8839f 0x7a61c18b0283bf 0x14fa0f6c2810b01) (w 0x23da0f7c1210bd6 0x27c3b541f18d02 0xe8204fc0a50486 0x39431e41f39026))) (q (q (w 0x114c0e740e58256 0x73e01189be8257 0xa220fec2b70b75 0x52c43d826f0502) (w 0xaac11981568407 0x27e2c4809e840f 0x35413982070559 0x402f806b0ff6)) (q (w 0x7c206ac2c10c4a 0x31c0f641f18c2e 0x9dc0f8859d03db 0x4846d88072840f) (w 0x45c04b803280e7 0x25e0a88155022a 0x12bc54a8a6f01d9 0xdec709869081db)))) (q (q (q (w 0x3640698cc316f2 0x252c3ec810f1a52 0x187c31288f910da 0x12bc000847101da) (w 0x9bc28140d98b32 0x3b625785330c36 0x3b44768393052d 0x23dc4a587d91a52)) (q (w 0xcc33c88f90d02 0x17c06a806b10da 0xce103863301b2 0x186c476839304ed) (w 0x279a019c033059a 0x1b340fe87d90186 0x23e434788851016 0x334202fc6250cf2))) (q (q (w 0x2344253810b0186 0xb3402f886d010e 0x23bc01988c1040e 0x15ea019c1f10002) (w 0x11c418d405f8502 0x392035c03311ea 0x48206ac6250946 0x51401a820d0162)) (q (w 0x158c01e81848163 0x48c0a38d2c81b3 0x2ce2d880b281cb 0x112058c0b10299) (w 0x26009800f0012 0x4e01c80690329 0x22076c06b11bd 0x1a4022410f8e8a))))) (q (q (q (q (w 0x1b7c09b80b10242 0x52c15280eb0ca6 0x19cc55d41158502 0x48e0a5807e822f) (w 0x1120a8c0930011 0x1e0088007001a 0x1e32006c1370241 0x34c009401181da)) (q (w 0x9b414440d38222 0xa04072820d030b 0x65600385310096 0xa2a0abc23502ad) (w 0x175c3c041f195ce 0x9b450642078f22 0xee01d81568413 0x55e2d684c30359))) (q (q (w 0x1de03b8063021d 0x261c32c80370611 0x137c0044037891e 0x184433980de821f) (w 0x3ac03041ad82ea 0x19cc69542118502 0x20c09741ad835a 0x19cc0d688908107)) (q (w 0x4be33e867f0c16 0x32ca0d6ce4116e5 0x37a10dc453091e 0x56c3e640df8c22) (w 0x2ba111c1430f52 0x220a8c74502a2 0x1d140a882278882 0xb43ac422d826a)))) (q (q (q (w 0x3bc3ba402d90ee 0x180432e422f81c6 0x8ee01e8e108473 0x178a080c1010a7d) (w 0x185c5d3423d8a32 0x185c3408908847f 0x1a1c2ec42438002 0x1bc041424591ea)) (q (w 0x92633e891a8107 0x312a126c61d068d 0x131c43e413b8276 0x22127cca90902) (w 0x21f2129c4ef09c2 0x5bc44742579722 0x16c71742598f7a 0x223a12dc8f50f2e))) (q (q (w 0x1e8c004405b80b6 0x181c01d875c84bb 0x83201dc19904ea 0x1c3ef420d800e) (w 0x996003837484bf 0xfb2134c00707d1 0x1c231426f800e 0x9d600388cc84e3)) (q (w 0x15f213bc00712c5 0x1c4874279800e 0xa16003833884ff 0x8c2143c00718c9) (w 0x1c1054231800e 0x70600381c08417 0x19ba148c00712f1 0x1c5894297800e)))))))) (q (q (q (q (q (q (q (w 0xa6e00389848533 0x6e2033c00700cd 0x1c05341b9800e 0x25e0038096814f) (w 0x2b208ac0070229 0x1c05840ad800e 0x1764343825a800f 0xee01d81548163)) (q (w 0x96e32084c10cb9 0xa7e1228d3100b5 0xa5a150cce10bb1 0x2c214bc97708b6) (w 0x2e605c829f0542 0xa7e47f85b109c5 0x76201dc0ef0075 0x9ba077c1a916a6))) (q (q (w 0x32cc00441a98122 0xa86294886883b3 0x9be13780e11951 0x482021c0430f09) (w 0x2e20a4c14d0292 0x12dc05c42a38d1e 0x5d418042a38546 0x1a0412642a78d02)) (q (w 0x1a0430b84ba849b 0xa9c500858d14c2 0x1e8c65481d88557 0x6040b28775045e) (w 0x188c229848d14c2 0x1a343c6858d069e 0x60615582a71402 0x2e40c08681059d)))) (q (q (q (w 0x32cc00741818546 0x4229812b1952 0xdbc06e849b0c46 0x185c34c400f849a) (w 0x145400786d30d02 0x35141bd8448801f 0x1dbc038844f07ba 0x185c30d81771202)) (q (w 0x3c2cc86810936 0x60434083010da6 0x14c4080400f8172 0x40604388d88173) (w 0xa1a032c0650459 0x97c04b412b93a2 0x9ec00c83b8812f 0xe3c6cf86cf0dd6))) (q (q (w 0x15dc49783b68033 0x27f40d786b90e3a 0x6448385250716 0x14cc07580610312) (w 0x1154236836b070e 0xe44119807d0862 0x88409d8a81045a 0x20c037812b040a)) (q (w 0x5dc3b68135050e 0x3e414784f901fa 0x31bc06780cb0186 0x1ef448c87a509e2) (w 0x252c3f088c902de 0xd3c00788e70a4e 0x66058891b00b6 0x8b4030c1770ed9))))) (q (q (q (q (w 0xbc44c6818f0026 0x24643d284f10032 0x252c3f0816f0f7a 0x246c02d800f11ce) (w 0x58c34b40138162 0xa1c61d819b03f6 0x241c030810709e2 0x1ef40098b7f0306)) (q (w 0x252c06187e102de 0xd3c05888c918de 0x246c02d828f11ce 0x8ec00789190f4a) (w 0x185c00789190f4a 0x660b7805a8027 0x94a031c0630991 0x1d1412b406f974a))) (q (q (w 0x20e05f831504c2 0xa1a05fc33f0be1 0x1bc041410789e2 0x722037c05b069e) (w 0x22cc142820d011a 0x41c037807d0102 0x23642858063017e 0x1f843b680db010e)) (q (w 0x21d4058816502ee 0x149c00788e70026 0x4e00c87bd00b6 0x4a00cc4411ce1) (w 0x172009c245047e 0x222a02dc56d071e 0x4cc3c5405d8d1e 0x1f6069810a80df)))) (q (q (q (w 0x1e22040c7eb1215 0x3c19340838542 0x68400940b18026 0x21c05840bf8c2e) (w 0x2fc0ba82f6810f 0x2c630b80130d02 0x4a069c6810025 0x1a3447740db8486)) (q (w 0x4c0698300820f 0x22a45f680448257 0x2142a9413b889e 0x2302042c61701a6) (w 0x4ea0b1c03d0d1a 0x129c03e413b8716 0x1a0405887990976 0x4c2d286170026))) (q (q (w 0x21844c9878080fb 0xa41c787030d1e 0x1bc4e681b51436 0x4c020800f0162) (w 0x264c4a588708053 0x43c8890b0fba 0x1f8c4a588768303 0x277c4c986170307)) (q (w 0x3c058806f0d02 0x21e20cdc0130082 0x1e6c3f28993127a 0x1040c0838f0336) (w 0x1f40148d1b0026 0xa600780b100de 0x23743ea894b0105 0x1bc009807d0052)))))) (q (q (q (q (q (w 0x2722014c00f0162 0xb203ec0b101a6 0x1e9a016c87709e2 0x5dc5bf802d02de) (w 0x37c400780b100de 0x36c30b8013094e 0xb603e80bf0052 0x446a8b7f0105)) (q (w 0x60c1b0842a80fb 0x3c058806f0026 0x1f401680d30c2e 0x1bc05f80290026) (w 0x4a007c00f0162 0x19e40078617145e 0xf43c7400f8026 0x3c04240298f0e))) (q (q (w 0x42007c0130b4a 0x3c09540138d1a 0x2422007c611010e 0x6c3d9402d87a2) (w 0x4bc48e40858f7e 0x6941c58ac6810f 0x6241b581d705be 0x15d42d886970e8e)) (q (w 0xcac39b86c100aa 0x2fe2f388f68163 0xf0a00bc01710ed 0x34e31880e904e6) (w 0x43a06dc4bf0595 0x4bc48140e989da 0x4ae142896a821f 0x60643f83c510cd)))) (q (q (q (w 0x60e45f80f91179 0x133a0cdc1c5117d 0x39c02241a189a6 0xde413a85190122) (w 0x2d2c23584df01d2 0x23a2048c4530916 0x1082073c0ed0d0e 0xba446e41af804e)) (q (w 0x22412e41c5822e 0xe22044c49901ba 0x1d04214809b0ffa 0x3841738277088e) (w 0xe7431684990006 0x24666e80908007 0x1cc204dc3a30995 0x22070cc0f1c8e))) (q (q (w 0x28ca0e4c18f011e 0x3ac0a581d9880e 0x1ee2102c00f0502 0x5bc55b87a71b02) (w 0x886007802b19c2 0x32a42fd86590515 0x118411080ab18ce 0x261c0748453091e)) (q (w 0x8b6007812f0056 0x24c117c9150e1d 0x26b43e68441047a 0x1bbc564815b0eb6) (w 0x21fc3d486350e6a 0x36c1028ab7045a 0x7a410d8393003e 0x261c07484df19c2))))) (q (q (q (q (w 0x4bc581836b0056 0x1a44137415b801e 0xe4c140814b0406 0x3c0f48453091e) (w 0x23e46c088ee8407 0x56c55b888510da 0x137c0be839301b6 0x261c0748203025e)) (q (w 0x56e007801f0056 0x8ac1d1889d0089 0x38c0fe42038c5a 0x4bc0ad80e38c62) (w 0x1a0412c415b801e 0x7f60078ce1003e 0x3c1668623006d 0x5f40fe88f4806f))) (q (q (w 0x3c015815b006e 0x56e2ba8d80806f 0x13c407482410031 0x424023823103b6) (w 0x13dc1198e268213 0x36344b88381041a 0x119432e86410c86 0xa0c1be89470212)) (q (w 0x1a5c3a380490312 0xb42bc85310096 0x5dc3eb876302b6 0x39c00b831f02ca) (w 0x1cfc39b86c10b62 0x1fc15b86350e5a 0x66c2ba801f071a 0x6c091839308c2)))) (q (q (q (w 0xc8c00780370056 0x3c01b802b0036 0x3c1868ca281cf 0x42418682188213) (w 0x3c0f64123801e 0x17346b08b7882fb 0xc3413f898d0bea 0x34c4007810909e2)) (q (w 0x14c402586970e8e 0x16c448387e10af2 0xe4c0fa8b7f1296 0x34c20c4c00f040a) (w 0x1a040c4887505f2 0xe4c04f4189801e 0x364204fc00f094e 0x340a0c4c1890d02))) (q (q (w 0x62409940498092 0x1f844a58d748313 0x29c09188750132 0x1cc449d8a250532) (w 0x139c34180e1181e 0x4cc0c480ed0942 0x1a0444740a7801e 0xac01b80e7014e)) (q (w 0x822015c00f003e 0x39041068037801e 0x12c25f80e50326 0x29e007862d0a62) (w 0x29a070c02b0df5 0x36646580d90aea 0x23a437b81670f7d 0x38447b802b0f32))))))) (q (q (q (q (q (q (w 0xa2c17f808481cb 0x51c2fd8167041a 0x317c1c585250aaa 0x1b643f389f50b86) (w 0xb4298804b052a 0xf407588cb03a2 0x32418f828108e2 0x3c015879901ca)) (q (w 0x247407080cc805b 0xaf4396402d805a 0xf4465832b0cfa 0x1e6407280e111ee) (w 0x17a016c02d0056 0x5400b405f827e 0x3c0728471005a 0xd41528044802f))) (q (q (w 0x98c26a814d0242 0x4b4016c28101d6 0x21600b8891001e 0x1b6c488817301fd) (w 0x1cb439f80ef0356 0x1546bb8179041e 0x28c19587370d82 0x117c0e4876e80ab)) (q (w 0x5a40b987e30f7e 0x12fc051800f0526 0x232c06c80551212 0x5c4488799007a) (w 0x214015808711d2 0xacc25e8b5880ab 0x21dc318826b00ce 0x5c44888e900aa)))) (q (q (q (w 0x1b1c0514055801e 0xcac33f872d123a 0x21dc03c803d1196 0x224423880c50566) (w 0xac3cc8055002e 0x65c0c54017801e 0x3ac51985fd0212 0x3c14086870b62)) (q (w 0xa2a02ac02b002e 0x5d40d84067801e 0x5a444240798116 0x4243438197178a) (w 0x17f430280670426 0xa042d880eb1466 0x15400b802b001e 0x51402c821080ab))) (q (q (w 0x17a02cc00f026e 0x14cc014405f801e 0x2a406d40298056 0x21600785b10c5a) (w 0x1184343803d00f1 0x5c014828f025e 0xa1411e803a8053 0x3a455583128077)) (q (w 0x4ac0d2803b16e6 0x1c541358453017a 0x3c55b86350e5a 0x219c00a81808077) (w 0xa60078029007a 0x2143c8815b0315 0x1dd203cc12f0f36 0x1a243c081650076))))) (q (q (q (q (w 0x1dfc05d87910766 0xa400b800f00f2 0x1e3203cc02b00aa 0x5c01580790d0e) (w 0x5ec1e58a4280f3 0x1a24007828f0c66 0x3c00a408582ea 0x22e0ba8078810f)) (q (w 0x22240af803b0f99 0x2c404283b310c2 0x1e401586890116 0xa600b802900aa) (w 0x59c0bd83cb0f69 0x3c1478633069e 0x21c2d4403b8b52 0xac343803b10da))) (q (q (w 0x5c02a80790052 0x5d4344838c8053 0x5c230801b0f16 0x237a01dc02b0052) (w 0x6c014803b0d0e 0x2c0924017802e 0x38417b4029801e 0xee44880171232)) (q (w 0xee01d80170779 0x15624686230051 0xec00b802b1c2d 0x5c6e080171c5e) (w 0xae01d86810076 0xac01d80170061 0xae5d3891a802f 0x231446081e310cd)))) (q (q (q (w 0xee30580168063 0x3ac08a86d1062d 0xa34144826d001e 0x5c326814b080e) (w 0x73400780798502 0xec3cb4085802e 0x21400f81cc8117 0x1a52042c00f002e)) (q (w 0x5c326865f0a4e 0x2a6305888e8147 0x11410582031c81 0x2c0c24784530456) (w 0x8bc3f040b183d2 0x6640b581590eda 0x30423f87bd075a 0x23d406880d70dee))) (q (q (w 0x86c0f480b10c16 0xe4c32f828f091e 0x28c00b811f002e 0xb52054c0170152) (w 0x1d1408640b1801e 0x1c3c6b781191502 0x17e46b040bd829e 0x31b46eb847a818b)) (q (w 0x1284274852f09ee 0x24c0b5876c819b 0x31b404c83af12f6 0x3343de81590fc2) (w 0x6ac10e86ad0b86 0xc7c2388907071e 0x304004843d1192 0x31ec06282988133)))))) (q (q (q (q (q (w 0x14c425084e9144a 0x1c3c2f58048818b 0x1db40498019122a 0x5643f08c6d02d6) (w 0x12c2bc80c50f7a 0xa3c04c85310b96 0x10f41c9803b0cbe 0x128447880c10012)) (q (w 0x26600780a300d6 0x642f580491add 0x31b40b5876d0126 0x3143de81590fc2) (w 0x241c29885cb0096 0xa3c04c85610ada 0x23c406080090cbe 0x2324051806b0942))) (q (q (w 0x6600783930076 0x2a400c803b111d 0x72200cc08b010a 0x22a024c00f01ea) (w 0x660078019003e 0x1ae007801f00f1 0x15c0dc8745044d 0x1dc0e380b1008a)) (q (w 0x15e007812904f2 0x7a411280d7127d 0x1bc0fc84530436 0x11c40b280ec80ef) (w 0x3c00f888f0492 0x14c123805a80f3 0x15c6984053886e 0x223c48d80530eda)))) (q (q (q (w 0x297a029c00f003e 0x7dc02bc00f033e 0x9f42bc8423084e 0x241c29883f502ae) (w 0x246c464828f00a6 0x11c407680790fc2 0x246c03b867d0726 0x22c00c806b0076)) (q (w 0x3c09682508033 0x19341a7869480a7 0x55202dc0170cbe 0xcd411a8b51166e) (w 0x5240a684d502da 0x223c096805304c6 0xec47a828f00b6 0x29c14080eb036e))) (q (q (w 0x4d41084053801e 0x11e007804700a2 0x274028c1750031 0xec47a80531236) (w 0x6407e802080a7 0x16e37b8693111e 0x14e01d88e700a6 0x14601d805111e9)) (q (w 0x532035c00f0549 0x98c26a81211ace 0xa04096806b01d6 0x14403bc88f001e) (w 0xc7c12440518076 0x19540c7806480f3 0x27dc0dd4065801e 0x8403282eb052a))))) (q (q (q (q (w 0x5c43b680fd023a 0x14c00780c91192 0xa0403c8019007a 0x216007803b00a2) (w 0x1bac327803f0771 0x14941c58bad0e7a 0xbc41328147008e 0x59c3b680650bbe)) (q (w 0x13fc3f081710042 0xdac457894b0a02 0x19f40d185af1236 0x21448385310172) (w 0x5c23080eb00f2 0xa0407e828f0c6e 0x14c06488c9121a 0x149c00c803b007a))) (q (q (w 0xec03b800f00a2 0x8340e180448043 0x6b409c80370236 0x15c02580f504a6) (w 0x18b425f85310af2 0x1bdc71c4037801e 0x25a01fc03b0032 0x11040818bfd16a2)) (q (w 0x23c0248b370126 0x1f840b9876d04ce 0x3d437b88f51496 0x2ec400781ab0f7a) (w 0x11c01b8906808f 0x1ef4010803f111e 0x640b4803b0032 0x223a01bc03b11ce)))) (q (q (q (w 0x16c47a403f8d26 0xde01d88e7006e 0x1ec01a83a70a49 0x99c2208150806b) (w 0x223c3f081730eda 0x298a023cb3f1296 0x1ddc03585370522 0x55c0bd80f7034e)) (q (w 0x19fc31384c307ea 0x15c01a80471236 0xa3c02585790b96 0x846ab89070a62) (w 0x72c20780091192 0xdc2388527096a 0xec01e801901fa 0x170c3574047801e))) (q (q (w 0x9c429d8b468093 0x17e42fd869108da 0x54a028c00f0af2 0x358401a85571502) (w 0x9940e44035846e 0x14401a85cd0b96 0x1f840b8876d08a2 0xa3c1a7815d02f6)) (q (w 0x15e402b84e901fa 0x11c47a84710a62 0x6401b8d57120e 0xec01e88c90042) (w 0x11c47a803f001e 0x1a4c47a40218076 0x59c447803582d2 0xec00c80210f7a))))))))) (q (q (q (q (q (q (q (w 0x8600780e28033 0x223a016c00f0059 0x6443a801f002a 0xde007803b0f2e) (w 0xec00c801510e9 0xd401b403f801e 0xfc44783bf0f7a 0x3c00c803b10ea)) (q (w 0x1dd465d80428033 0x188c332892709ee 0x1e4418f81ab13d6 0x45308549138e) (w 0x15243c04035801e 0x64007858d0d1e 0x152401a878c806f 0x1540de868d0b1a))) (q (q (w 0xd601b800f0032 0x163433c85490f35 0x335c0378035001e 0xd600c863308c2) (w 0x11a420581a904a5 0x1f6401bc00f08a6 0x5d40b3815d0f6a 0x1a3400c848d037a)) (q (w 0x1a44014403b8032 0x3c00c82810016 0x640ba843a8053 0x220a01dc0350076) (w 0x6402a800b005a 0xdc3e6403f801e 0x6ac0b48a4b0f52 0x221444988611112)))) (q (q (q (w 0x1a3433c81bd0d1e 0x6401a8001091a 0x64114803b007e 0x16413240358076) (w 0x1140be8197004a 0x31c26a828100d6 0xde00780190016 0x99417f8137000d)) (q (w 0x127c01b4007801e 0x2c0148281051a 0xba01bc00f0032 0x2dfc64f8787059a) (w 0xee00786330356 0x1e441668b5b115d 0xc7c00084610076 0x1d2436d84f902ee))) (q (q (w 0x1eba01dc00f19a6 0xec009403f82de 0x58c00c404388e2 0x1466ab8106808f) (w 0x10c4a98001008e 0xd400c8037007a 0x2dfc0084043863e 0x11e23889570f22)) (q (w 0x254c0188d5711dd 0x10c253849f008e 0x18cc0008461007a 0xc7c01b80350032) (w 0x1e6c05585808063 0x64230858d0cf2 0x14e0188043801e 0x14c01e86790101))))) (q (q (q (q (w 0x401a80370062 0x37a43e540318032 0x1a3426a803302ca 0x1dfc25389c70b1a) (w 0xc401a800f0032 0x64018840c8067 0xb43c040318066 0x3c00c817d0016)) (q (w 0x75c00e83ba8067 0x7637586bb009a 0x16f437f87191665 0x684295843507c6) (w 0x1714386801d0d4a 0xe3c27c81e51b3e 0x32c067856d0356 0x44c0198cd10086))) (q (q (w 0xd431b8017007a 0x6401881b500ba 0xa340038a42802f 0xb403584d5008a) (w 0x5c01882810016 0x1e00780190b1a 0x1c0898d570365 0xc400c8001007a)) (q (w 0x2212003c035002e 0x2c0168029093e 0x6200bc00f0032 0x44c00b80510026) (w 0x11c400c8001007a 0x1e0188035000e 0x1c00c868f10c1 0x3c00a80078062)))) (q (q (q (w 0x11414284728027 0x1f343d4850b0926 0x4c6ca815f02d2 0x12f4319809f0d1e) (w 0x6400382b904d6 0x33a410f4013801e 0x2214008815d0fb2 0x1634347868d14c2)) (q (w 0xae413584bd0c4a 0x3c00980070032 0x1c0a581d4800f 0xa040ec4011801e) (w 0x2b2009c00f01d6 0xa0401c8121030a 0x1ca00ac00f01d6 0x5400bc04500d2))) (q (q (w 0xa041528691032a 0x3ec0e6800f01d6 0x4e00780110026 0x1a9c04480030089) (w 0x14c431684d1103a 0x2aea001c00f0b1e 0x56c46a4015800e 0xa7200cc8dd117a)) (q (w 0x3c00380fb002a 0x11fc06e87d4803b 0xe2c4f684f709fa 0xc7c2b581ab164a) (w 0xa630788dd11aa 0x149c0018499000e 0x1cb2016c00703d6 0x6419580b30092)))))) (q (q (q (q (q (w 0x3c00388dd117a 0xce5d5820c8063 0x1a5c02585cd0506 0x16c400389130166) (w 0x183c0184035801e 0xb6003802d03d6 0x93c24184b30535 0x17dc301837b01ae)) (q (w 0x12643658cef0a36 0x96c2884031801e 0xf6c14d827508b6 0x16c4038844f03be) (w 0x184007858f0932 0xc40cf828301ae 0x10843b64031801e 0xe143768ac90046))) (q (q (w 0x2ea436b836b02fe 0x28cc2a185ef09e6 0xa2c30282391396 0x1c46485b1061a) (w 0x15b40d58d31001e 0x41405740239192 0x2542fa8441052e 0x9fc32e800904aa)) (q (w 0x2cdc05e403796ae 0xdc031808d09e6 0x5943f0840b008a 0x6742d88533053e) (w 0x8c0cf80d70506 0xd448381770eda 0x3c1a788751236 0x7401680311a62)))) (q (q (q (w 0x185407d401d8026 0x45c339802391b2 0x760078007003a 0x45c00184990051) (w 0x1c0f58527000e 0x6630780188007 0x1c08b85b11872 0x6608b80188053)) (q (w 0x2cc2e682690065 0xa40ce80191226 0xc00380150b62 0xe00381eb001e) (w 0x3c00380130046 0x5dc05a876c8033 0x1a7434f819f008a 0xc00c8d31001e))) (q (q (w 0x1c0f08013003a 0x2622001c00703aa 0x7740078007003e 0x660018013800e) (w 0x763cb801f111d 0xe00780030032 0x100c01c800d04d1 0x3ac34b8a33002e)) (q (w 0x2aec0078281054a 0x269a006c0070022 0xc7c31a8d9d1aa6 0x145c17884e28023) (w 0x1b84200816f19f6 0x6940e987491afe 0x269c26889ed12e2 0x13e42c780110ad6))))) (q (q (q (q (w 0x182c12585b1063e 0x4200bc00708e2 0x2dfc2ba89a70af2 0x182c12580170306) (w 0x1c0f58471000e 0x1c238800d038a 0x3600181e70006 0x3400180070201)) (q (w 0xc00e80130007 0x3ca001c175001e 0x1c44080070d12 0x2362006c0030c1e) (w 0x1a2400680071b56 0xe0068003111e 0x36007868101f5 0x1d40f740118006))) (q (q (w 0xba009c00f0502 0x4c0d58177193e 0x17dc66987490db6 0x19e454a807f11ba) (w 0x1e244e28957016e 0x1c2a789cd0106 0x3c2c983b30c66 0x4e00880030c2a)) (q (w 0x237403e811514f1 0x1fc00389cd117a 0xb3433c858d0a92 0x440098615001e) (w 0x440038a030006 0x4452680028023 0x185400385a68027 0x4c00180110d1e)))) (q (q (q (w 0x4600782888007 0x9aa009c00f0565 0x3c0cf4017801e 0x7600782128033) (w 0x271a00fc00f0619 0x3c1ec4023801e 0xb600783ea8053 0x10fa017c00f0865)) (q (w 0x3c2af4031801e 0xd600782708067 0x140a01bc00f08f9 0x3c2c04039801e) (w 0x10e00785ba807b 0x702024c00f0c91 0x3c05d404b801e 0x14600780a4809b))) (q (q (w 0xf2a029c00f01f5 0x3c0c34055801e 0x16600782cc80af 0x52a005c00f0015) (w 0x3c09e405b801e 0x18600781f280bb 0x42a007c00f03e1 0xe6a031cc0b038e)) (q (w 0x3692032c003000e 0x1c00188d10d02 0xe001806511ea 0x1a3434380151231) (w 0x1c20440158006 0xe00a80030d1a 0xa00ac2f71231 0x21c001405f80be))))))) (q (q (q (q (q (q (w 0x1a6003886280cb 0x11400c803101e5 0x34c318802f01e2 0x2364025801300ae) (w 0x5c0038881119e 0x36aa00cc0650006 0x223c009802d003a 0x6403280030c1e)) (q (w 0x194003898e8027 0x1a4c58a88d08033 0x45c0348019078a 0x23542b586350e5a) (w 0x17c001804d000e 0x4c080860f0026 0x1a043724003800e 0x19400180071102))) (q (q (w 0x1ba001c0030d1e 0xc0ff4007973e 0x221c306888e8027 0x4a00ec0030033) (w 0x13c4029801d02ca 0xc0508223130e 0x2664480088027 0x34940018013000d)) (q (w 0x183446c40138006 0xc0098e68803b 0xb63058ba28027 0xa4c3e6402f8006) (w 0x3494009817510c2 0x73c0d740138006 0x114c59e8667137e 0xc58740318006)))) (q (q (q (w 0x3a404d8220808b 0x261c247805b0122 0xc0228e610c9a 0x2242fd80388097) (w 0x123c06e88b9167a 0xc2298b030436 0xc0258e610073 0x2cf2025c003160a)) (q (w 0x5dc3b682151ba6 0x1e5c22981f901ba 0x12e001804b11b2 0x18a003c003000d) (w 0x12c003404d894a 0x4c0ba80030032 0x4e2788b48800f 0x1e00180070031))) (q (q (w 0x4e001801f0025 0x1e00180071a49 0x1a008c05d0021 0xcc3c04019810e) (w 0x6444288830042 0x1e001865f000e 0xc0038d6b0c1e 0x1c3448044800f)) (q (w 0x640018d1c8033 0x2eba003c0070d12 0xc5e140198006 0x10453080190c32) (w 0x2ffa00cc0070016 0x6400188e10c26 0x660038681000e 0x865ea88a100d9))))) (q (q (q (q (w 0xc229848d1679 0x25c436a8206808b 0xcc3c080230eea 0x3144001800100b2) (w 0xdc13a841709ee 0x32cc20781270032 0x11a41298ca90186 0x1c246862308a6)) (q (w 0x1e1c02c81108033 0x640228033039e 0x660018007091a 0x164011c0330401) (w 0x1c62880378006 0x12e003868f0032 0x64025803f10fd 0x9200cc0070d1e))) (q (q (w 0xcc0028781174a 0x16001800700b2 0x44401980250f01 0x1453085ef0062) (w 0x1840e780271952 0x188c0228bd30cce 0xecc003848d08a6 0x1c22002c0030032)) (q (w 0x8c01c89871142 0x1c32f8021006e 0x1c00286810006 0x1c34780190766) (w 0x6601981be800b 0x3f434084b900a5 0xc00c40218006 0x1600280070042)))) (q (q (q (w 0xc002859d000d 0x4cc019878a800b 0x1c00288df0c66 0x63406f40058006) (w 0x1e5a003c00311fe 0x96200cc05b03ce 0x1400c80550036 0x1c02980f9003a)) (q (w 0x140038613000a 0x660438874800f 0xc09880031619 0x1e00280071c5e) (w 0xc0038ba30c16 0x2422010c00d000f 0x84340889103c6 0x860038001000a))) (q (q (w 0x1a04448808710ed 0x13a010c0070042 0x4dc12983210872 0xd42348029167a) (w 0x2702011c0030022 0x1340a140258006 0x8c00880250dc6 0x18f42fc864d0bf6)) (q (w 0x4600180410016 0xc00884a71381 0x8400380030ca2 0x4459f86508023) (w 0x460018021000a 0x44012c0030971 0x35432240118042 0x18e401140278006)))))) (q (q (q (q (q (w 0x193400585f90bf6 0x24e415440238082 0xd4061814108f2 0x230c00b8043071e) (w 0xc32f88fb10de 0x401184f90c26 0x1912005c0270016 0x5bc3db40178006)) (q (w 0x194400586130006 0x840038003000a 0x1e01080250022 0x54c03381fb02c1) (w 0x10e4005cd4d0cb2 0x25340748d7f0732 0xc2fc85fb08d2 0x862dc81608023))) (q (q (w 0x180c22a83710011 0x2a004c46908de 0x322421c860517ea 0x240748d7f0732) (w 0x241c6f380030022 0xa3c1d984a51992 0x19c00780208013 0x4c2ff86070212)) (q (w 0x34c4001801f09e2 0x1400d84f90012 0x6c44787970032 0x26002800700a6) (w 0x2242005c0031a1d 0x240ba888f0036 0x7449b4009800a 0x11c407c80090496)))) (q (q (q (w 0x260178003000a 0x240c88175001a 0x1640248a6e801b 0x85c4a68160801f) (w 0x29bc01e800f0bf2 0x3e00180590946 0x166425180510efe 0x2c409d8b328023)) (q (w 0x8043a58e570ace 0x1664007878f0f22 0xc06184a30002 0xc7c3a188af0e2e) (w 0x13e4008817712e2 0x3e0048007000a 0x1401d84a7008d 0x623086330002))) (q (q (w 0x3c0008087002d 0x5d40068009000e 0x400186508003 0x11c43584001801a) (w 0x140048001004a 0x4344800a8003 0x43478003005a 0x1405f8e308003)) (q (w 0x23b4309800111ee 0x2402000c0030002 0x182c00180010d0e 0x23fc3468000800b) (w 0x1834002c003000a 0x149c3438014800f 0x143098001000e 0xc08788fe8003))))) (q (w 0x1e30680058002 0x184c00380010055 0x45168005800a 0xc00089030c26) (w 0x50cf2 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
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
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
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
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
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
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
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
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h44 h58 h74 h120 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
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
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2713732 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3995,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1064 85),(R u37 Z1914 37),(R u121 Z2941 121)⟩,⟨⟨Z287,Z4068,Z287,Z287⟩,Z1319,Z2219,(R u128 (R u120 Z3301 120) 128)⟩,⟨⟨Z600,Z4146,Z600,Z600⟩,Z1533,Z2399,Z3722⟩,⟨(R u85 (R u65 Z862 65) 85),Z1757,(R u120 Z2678 120),Z3925⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4015,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1129,(R u101 Z1988 101),(R u121 Z3027 121)⟩,⟨⟨(R Z352 u69 69),Z4085,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1377,Z2262,Z3322⟩,⟨(R Z668 u69 69),Z1562,Z2431,Z3820⟩,⟨Z930,Z1801,Z2697,Z3942⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4033,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1182,(R u120 Z2047 120),(R u121 Z3137 121)⟩,⟨⟨Z481,Z4105,Z481,Z481⟩,Z1430,(R u101 Z2311 101),Z3515⟩,⟨Z724,Z1597,(R Z2591 u122 122),Z3881⟩,⟨Z980,Z1845,Z2804,Z3960⟩⟩,⟨⟨⟨Z177,Z4050,Z177,Z177⟩,(R u120 Z1224 120),Z2117,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z547,Z4125,Z547,Z547⟩,(R u85 Z1478 85),Z2362,Z3619⟩,⟨(R u16 Z785 16),(R u37 (R u1 Z1672 1) 37),Z2647,Z3907⟩,⟨Z1020,(R u37 Z1879 37),(R u120 Z2889 120),Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3999,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1069 85),(R u101 Z1937 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R Z296 u69 69),Z4072,(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R Z1338 u74 74) u122 122),Z2250,(R u128 (R u120 Z3305 120) 128)⟩,⟨⟨(R (R Z613 u74 74) u80 80),Z4152,(R (R Z613 u74 74) u80 80),(R (R Z613 u74 74) u80 80)⟩,Z1539,Z2413,Z3746⟩,⟨Z883,Z1763,Z2682,Z3929⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4019,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1142 21),(R u101 Z1998 101),(R u121 Z3037 121)⟩,⟨⟨(R Z401 u80 80),Z4089,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1389,Z2266,Z3333⟩,⟨(R u16 Z684 16),Z1580,(R u16 Z2444 16),Z3830⟩,⟨Z943,Z1811,(R u101 (R u85 Z2742 85) 101),Z3946⟩⟩,⟨⟨⟨Z151,Z4037,Z151,Z151⟩,(R Z1206 u56 56),Z2052,(R u121 Z3150 121)⟩,⟨⟨Z522,Z4111,Z522,Z522⟩,Z1434,(R u101 Z2320 101),Z3525⟩,⟨Z766,Z1601,Z2613,Z3886⟩,⟨Z984,Z1856,(R u120 Z2837 120),Z3964⟩⟩,⟨⟨⟨Z181,Z4054,Z181,Z181⟩,Z1229,(R (R Z2166 u74 74) u122 122),(R u128 Z3241 128)⟩,⟨⟨Z554,Z4131,Z554,Z554⟩,(R u85 Z1488 85),Z2368,Z3649⟩,⟨(R u16 Z790 16),(R u101 (R u65 Z1704 65) 101),Z2655,Z3911⟩,⟨Z1029,(R u101 Z1891 101),(R u128 (R u120 Z2899 120) 128),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4003,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1102,(R u101 Z1941 101),(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z334,Z4077,Z334,Z334⟩,Z1358,Z2254,(R u128 Z3309 128)⟩,⟨⟨(R (R Z617 u74 74) u80 80),Z4158,(R (R Z617 u74 74) u80 80),(R (R Z617 u74 74) u80 80)⟩,Z1545,Z2420,Z3762⟩,⟨Z920,Z1774,(R u120 Z2686 120),Z3933⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4023,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1159 85),Z2011,(R u121 Z3041 121)⟩,⟨⟨(R Z405 u80 80),Z4097,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1393,Z2270,Z3341⟩,⟨Z707,Z1585,(R u121 Z2516 121),Z3861⟩,⟨Z962,Z1817,(R u120 Z2790 120),Z3950⟩⟩,⟨⟨⟨Z159,Z4041,Z159,Z159⟩,Z1216,(R u120 Z2057 120),(R u128 Z3187 128)⟩,⟨⟨Z533,Z4115,Z533,Z533⟩,Z1438,Z2333,Z3570⟩,⟨(R Z773 u80 80),(R u16 Z1609 16),Z2636,Z3898⟩,⟨Z995,Z1864,(R u120 Z2841 120),Z3968⟩⟩,⟨⟨⟨Z185,Z4058,Z185,Z185⟩,(R u121 Z1274 121),Z2170,(R u128 Z3291 128)⟩,⟨⟨Z558,Z4135,Z558,Z558⟩,Z1500,Z2374,Z3661⟩,⟨(R u16 Z794 16),Z1749,Z2662,Z3917⟩,⟨Z1038,(R u101 Z1896 101),(R u128 (R u120 Z2905 120) 128),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4011,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1108 85),(R u37 Z1970 37),(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨Z344,Z4081,Z344,Z344⟩,(R (R Z1366 u28 28) u59 59),Z2258,Z3318⟩,⟨⟨Z648,Z4165,Z648,Z648⟩,Z1553,Z2426,Z3789⟩,⟨Z925,Z1797,(R u120 Z2690 120),Z3938⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4027,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1169 85),(R u120 Z2043 120),(R u128 Z3084 128)⟩,⟨⟨(R u65 Z446 65),Z4101,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1424,(R (R Z2299 u41 41) u61 61),Z3506⟩,⟨(R (R Z720 u74 74) u80 80),Z1591,Z2583,Z3866⟩,⟨Z970,(R Z1840 u44 44),(R u120 Z2794 120),Z3954⟩⟩,⟨⟨⟨Z173,Z4045,Z173,Z173⟩,Z1220,(R u121 Z2102 121),(R u128 Z3200 128)⟩,⟨⟨Z543,Z4121,Z543,Z543⟩,Z1442,Z2354,Z3578⟩,⟨(R u16 Z780 16),(R u128 Z1650 128),Z2643,Z3902⟩,⟨(R Z1014 u28 28),Z1868,Z2851,Z3972⟩⟩,⟨⟨⟨Z190,Z4064,Z190,Z190⟩,Z1288,(R (R Z2195 u44 44) u59 59),(R u128 (R u120 Z3295 120) 128)⟩,⟨⟨Z563,Z4140,Z563,Z563⟩,Z1513,Z2388,Z3670⟩,⟨(R u16 Z798 16),Z1753,(R u120 Z2674 120),Z3921⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1906 37),(R u121 Z2937 121),Z3991⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3996,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1065 85),(R u101 Z1932 101),(R u121 Z2942 121)⟩,⟨⟨Z288,Z4069,Z288,Z288⟩,Z1325,Z2220,(R u128 Z3302 128)⟩,⟨⟨Z601,Z4147,Z601,Z601⟩,Z1536,Z2401,Z3724⟩,⟨(R u85 (R u65 Z868 65) 85),Z1758,(R u120 Z2679 120),Z3926⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4016,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1130 21),(R u101 Z1995 101),(R u121 Z3028 121)⟩,⟨⟨Z353,Z4086,Z353,Z353⟩,Z1384,Z2263,Z3325⟩,⟨(R Z669 u69 69),Z1563,Z2432,Z3823⟩,⟨Z932,Z1808,Z2700,Z3943⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4034,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1187,Z2048,(R u121 Z3138 121)⟩,⟨⟨Z512,Z4106,Z512,Z512⟩,Z1431,(R u101 Z2313 101),Z3517⟩,⟨Z761,Z1598,(R Z2592 u122 122),Z3883⟩,⟨Z981,Z1846,Z2806,Z3961⟩⟩,⟨⟨⟨Z178,Z4051,Z178,Z178⟩,(R u120 Z1226 120),Z2148,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z548,Z4126,Z548,Z548⟩,(R u85 Z1481 85),Z2365,Z3620⟩,⟨(R u16 Z786 16),(R u101 (R u65 Z1692 65) 101),Z2649,Z3908⟩,⟨Z1021,(R u37 (R Z1888 u5 5) 37),(R u128 (R u120 Z2890 120) 128),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4000,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1073 85),(R u101 Z1938 101),(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨(R Z298 u69 69),Z4073,(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R Z1339 u74 74) u122 122),Z2251,(R u128 Z3306 128)⟩,⟨⟨(R (R Z614 u74 74) u80 80),Z4153,(R (R Z614 u74 74) u80 80),(R (R Z614 u74 74) u80 80)⟩,Z1542,Z2414,Z3756⟩,⟨Z894,Z1765,Z2683,Z3930⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4020,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u21 Z1144 21),(R u101 Z1999 101),(R u121 Z3038 121)⟩,⟨⟨Z402,Z4090,Z402,Z402⟩,Z1390,Z2267,Z3335⟩,⟨(R u16 Z687 16),Z1582,(R (R Z2456 u44 44) u64 64),Z3854⟩,⟨Z945,Z1813,(R u101 (R u85 Z2745 85) 101),Z3947⟩⟩,⟨⟨⟨Z155,Z4038,Z155,Z155⟩,Z1213,(R u120 Z2053 120),Z3155⟩,⟨⟨Z528,Z4112,Z528,Z528⟩,Z1435,Z2325,Z3530⟩,⟨Z768,Z1603,(R (R Z2616 u49 49) u59 59),Z3895⟩,⟨Z985,Z1858,(R u120 Z2838 120),Z3965⟩⟩,⟨⟨⟨Z182,Z4055,Z182,Z182⟩,(R u121 Z1265 121),(R (R Z2167 u74 74) u122 122),(R u128 Z3245 128)⟩,⟨⟨Z555,Z4132,Z555,Z555⟩,(R u85 Z1490 85),Z2370,Z3652⟩,⟨(R u16 Z791 16),Z1712,Z2656,Z3913⟩,⟨Z1031,(R u101 Z1892 101),(R u128 (R u120 Z2900 120) 128),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4004,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1103 85),Z1957,(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨Z335,Z4078,Z335,Z335⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2255,(R u128 (R u120 Z3310 120) 128)⟩,⟨⟨Z618,Z4159,Z618,Z618⟩,Z1546,Z2421,Z3763⟩,⟨Z922,Z1788,Z2687,Z3934⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4024,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1166 85),Z2016,Z3052⟩,⟨⟨Z406,Z4098,Z406,Z406⟩,Z1421,Z2271,Z3412⟩,⟨Z717,Z1586,Z2541,Z3862⟩,⟨Z967,Z1818,(R u120 Z2791 120),Z3951⟩⟩,⟨⟨⟨Z160,Z4042,Z160,Z160⟩,(R u120 Z1217 120),(R u121 Z2093 121),(R u128 Z3188 128)⟩,⟨⟨Z539,Z4116,Z539,Z539⟩,Z1439,Z2343,Z3572⟩,⟨(R Z774 u80 80),(R u16 Z1614 16),Z2639,Z3899⟩,⟨Z996,Z1865,(R u120 Z2842 120),Z3969⟩⟩,⟨⟨⟨Z186,Z4060,Z186,Z186⟩,(R u121 Z1277 121),(R (R (R Z2191 u41 41) u44 44) u59 59),(R u128 (R u120 Z3292 120) 128)⟩,⟨⟨Z559,Z4136,Z559,Z559⟩,Z1503,Z2375,Z3663⟩,⟨(R u16 Z795 16),Z1750,Z2663,Z3918⟩,⟨Z1039,(R u101 Z1898 101),(R u120 Z2908 120),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4012,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1109 85),(R u101 Z1985 101),(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨Z346,Z4082,Z346,Z346⟩,(R (R Z1367 u25 25) u59 59),Z2259,Z3319⟩,⟨⟨Z651,Z4166,Z651,Z651⟩,Z1557,Z2427,Z3792⟩,⟨Z926,Z1798,(R u120 Z2691 120),Z3939⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4029,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1170 85),Z2044,(R u128 Z3097 128)⟩,⟨⟨(R u65 Z447 65),Z4102,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1426,(R u101 Z2304 101),Z3508⟩,⟨(R Z721 u80 80),Z1592,Z2586,Z3868⟩,⟨Z971,(R Z1842 u44 44),Z2796,Z3956⟩⟩,⟨⟨⟨Z174,Z4047,Z174,Z174⟩,(R u120 Z1221 120),(R u121 Z2106 121),Z3204⟩,⟨⟨Z544,Z4122,Z544,Z544⟩,Z1445,Z2356,Z3579⟩,⟨(R u16 Z781 16),(R Z1653 u80 80),Z2644,Z3903⟩,⟨(R Z1015 u28 28),Z1869,Z2852,Z3973⟩⟩,⟨⟨⟨Z191,Z4065,Z191,Z191⟩,(R (R Z1309 u25 25) u28 28),(R (R Z2196 u41 41) u59 59),(R u128 Z3296 128)⟩,⟨⟨Z564,Z4141,Z564,Z564⟩,Z1514,Z2389,Z3716⟩,⟨Z830,Z1754,Z2675,Z3922⟩,⟨(R u85 Z1060 85),(R u37 Z1907 37),(R u121 Z2938 121),Z3992⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3997,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1066 85),(R u101 Z1933 101),(R u121 Z2943 121)⟩,⟨⟨Z290,Z4070,Z290,Z290⟩,(R Z1336 u122 122),Z2221,(R u128 Z3303 128)⟩,⟨⟨Z611,Z4149,Z611,Z611⟩,Z1537,Z2409,Z3737⟩,⟨(R u85 (R u65 Z873 65) 85),Z1760,(R u120 Z2680 120),Z3927⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4017,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1131 21),(R u101 Z1996 101),(R u121 Z3029 121)⟩,⟨⟨Z391,Z4087,Z391,Z391⟩,Z1387,Z2264,Z3327⟩,⟨(R Z670 u69 69),Z1566,Z2433,Z3824⟩,⟨Z936,Z1809,(R u37 (R u21 Z2716 21) 37),Z3944⟩⟩,⟨⟨⟨Z139,Z4035,Z139,Z139⟩,Z1193,(R u120 Z2049 120),(R u121 Z3143 121)⟩,⟨⟨Z518,Z4107,Z518,Z518⟩,Z1432,(R u101 Z2316 101),Z3521⟩,⟨Z763,Z1599,(R Z2593 u122 122),Z3884⟩,⟨Z982,Z1848,Z2823,Z3962⟩⟩,⟨⟨⟨Z179,Z4052,Z179,Z179⟩,(R u120 Z1227 120),Z2154,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z550,Z4128,Z550,Z550⟩,(R u85 Z1482 85),Z2366,Z3632⟩,⟨(R u16 Z787 16),(R u101 (R u65 Z1698 65) 101),Z2650,Z3909⟩,⟨Z1022,(R u101 Z1889 101),(R u128 (R u120 Z2893 120) 128),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4001,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1939 101),(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨Z331,Z4074,Z331,Z331⟩,(R (R Z1340 u74 74) u122 122),Z2252,(R u128 (R u120 Z3307 120) 128)⟩,⟨⟨(R Z615 u74 74),Z4156,(R Z615 u74 74),(R Z615 u74 74)⟩,Z1543,Z2415,Z3758⟩,⟨Z895,Z1770,(R u120 Z2684 120),Z3931⟩⟩,⟨⟨⟨Z88,Z4021,Z88,Z88⟩,(R u85 Z1156 85),(R u101 Z2000 101),(R u121 Z3039 121)⟩,⟨⟨(R Z403 u80 80),Z4092,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1391,Z2268,Z3337⟩,⟨Z705,Z1583,(R u128 Z2464 128),Z3858⟩,⟨Z954,Z1814,(R u101 (R u85 Z2746 85) 101),Z3948⟩⟩,⟨⟨⟨Z157,Z4039,Z157,Z157⟩,Z1214,(R u120 Z2054 120),Z3158⟩,⟨⟨Z531,Z4113,Z531,Z531⟩,Z1436,Z2329,Z3545⟩,⟨(R Z771 u80 80),Z1605,(R (R Z2618 u49 49) u59 59),Z3896⟩,⟨Z988,Z1859,(R u120 Z2839 120),Z3966⟩⟩,⟨⟨⟨Z183,Z4056,Z183,Z183⟩,(R u121 Z1268 121),(R (R Z2168 u74 74) u122 122),(R u128 Z3247 128)⟩,⟨⟨Z556,Z4133,Z556,Z556⟩,(R u85 Z1493 85),Z2372,Z3656⟩,⟨(R u16 Z792 16),Z1726,Z2657,Z3915⟩,⟨Z1036,(R u101 Z1894 101),(R u128 (R u120 Z2902 120) 128),Z3984⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4006,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1104 85),Z1958,(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨Z336,Z4079,Z336,Z336⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2256,(R u128 Z3313 128)⟩,⟨⟨Z645,Z4160,Z645,Z645⟩,Z1548,Z2424,Z3784⟩,⟨Z923,Z1791,Z2688,Z3935⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4025,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1167 85),Z2022,(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩,⟨⟨(R u1 Z408 1),Z4099,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1422,Z2274,Z3424⟩,⟨(R (R Z718 u74 74) u80 80),Z1587,Z2574,Z3863⟩,⟨Z968,Z1825,(R u120 Z2792 120),Z3952⟩⟩,⟨⟨⟨Z161,Z4043,Z161,Z161⟩,(R u120 Z1218 120),(R u121 Z2096 121),(R u128 Z3198 128)⟩,⟨⟨Z541,Z4117,Z541,Z541⟩,Z1440,Z2344,Z3575⟩,⟨(R Z775 u80 80),(R (R Z1628 u28 28) u64 64),Z2641,Z3900⟩,⟨(R Z1011 u28 28),Z1866,Z2849,Z3970⟩⟩,⟨⟨⟨Z187,Z4062,Z187,Z187⟩,(R u121 Z1280 121),(R (R (R Z2193 u41 41) u44 44) u59 59),(R u128 Z3293 128)⟩,⟨⟨Z560,Z4138,Z560,Z560⟩,Z1511,Z2379,Z3666⟩,⟨(R u16 Z796 16),Z1751,Z2667,Z3919⟩,⟨Z1040,(R u101 Z1901 101),(R u121 Z2935 121),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4013,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1110 85),(R u101 Z1986 101),(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨(R Z347 u69 69),Z4083,(R Z347 u69 69),(R Z347 u69 69)⟩,Z1372,Z2260,Z3320⟩,⟨⟨Z656,Z4167,Z656,Z656⟩,Z1559,Z2428,Z3800⟩,⟨Z927,Z1799,(R u120 Z2692 120),Z3940⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4031,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1171 85),(R u120 Z2045 120),(R Z3102 u122 122)⟩,⟨⟨(R u65 Z450 65),Z4103,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1428,(R u101 Z2307 101),Z3512⟩,⟨(R Z722 u74 74),Z1595,(R Z2588 u122 122),Z3873⟩,⟨Z972,(R Z1843 u44 44),Z2797,Z3958⟩⟩,⟨⟨⟨Z175,Z4048,Z175,Z175⟩,Z1222,(R u121 Z2109 121),(R Z3209 u122 122)⟩,⟨⟨Z545,Z4123,Z545,Z545⟩,Z1446,Z2359,Z3613⟩,⟨(R u16 Z783 16),Z1659,Z2645,Z3905⟩,⟨Z1016,Z1870,Z2858,Z3974⟩⟩,⟨⟨⟨Z284,Z4066,Z284,Z284⟩,Z1315,Z2217,(R u128 (R u120 Z3298 120) 128)⟩,⟨⟨Z565,Z4143,Z565,Z565⟩,Z1527,Z2392,Z3719⟩,⟨(R u21 (R u1 Z836 1) 21),Z1755,Z2676,Z3923⟩,⟨(R u85 Z1061 85),(R u37 Z1910 37),(R u121 Z2939 121),Z3993⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3998,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1068 85),(R u101 Z1936 101),(R u121 Z2944 121)⟩,⟨⟨(R Z294 u69 69),Z4071,(R Z294 u69 69),(R Z294 u69 69)⟩,(R (R Z1337 u74 74) u122 122),Z2222,(R u128 (R u120 Z3304 120) 128)⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z4151,(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,Z1538,Z2412,Z3742⟩,⟨(R u85 (R u65 Z875 65) 85),Z1761,Z2681,Z3928⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4018,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1133 21),(R u101 Z1997 101),(R u121 Z3036 121)⟩,⟨⟨(R Z400 u80 80),Z4088,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1388,Z2265,Z3328⟩,⟨Z671,Z1572,Z2435,Z3825⟩,⟨Z941,Z1810,(R u101 (R u85 Z2736 85) 101),Z3945⟩⟩,⟨⟨⟨Z141,Z4036,Z141,Z141⟩,Z1199,Z2050,(R u121 Z3144 121)⟩,⟨⟨Z519,Z4109,Z519,Z519⟩,Z1433,(R u101 Z2317 101),Z3524⟩,⟨Z764,Z1600,Z2594,Z3885⟩,⟨Z983,Z1853,(R Z2829 u56 56),Z3963⟩⟩,⟨⟨⟨Z180,Z4053,Z180,Z180⟩,(R u120 Z1228 120),(R Z2164 u122 122),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z551,Z4130,Z551,Z551⟩,(R u85 Z1487 85),Z2367,Z3645⟩,⟨(R u16 Z789 16),(R u101 (R u65 Z1703 65) 101),Z2651,Z3910⟩,⟨Z1027,(R u101 Z1890 101),(R u128 (R u120 Z2894 120) 128),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4002,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1077 21),(R u101 Z1940 101),(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨Z333,Z4076,Z333,Z333⟩,Z1341,Z2253,(R u128 (R u120 Z3308 120) 128)⟩,⟨⟨(R Z616 u80 80),Z4157,(R Z616 u80 80),(R Z616 u80 80)⟩,Z1544,Z2417,Z3760⟩,⟨Z898,Z1773,(R u120 Z2685 120),Z3932⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4022,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1157 85),Z2009,(R u121 Z3040 121)⟩,⟨⟨(R Z404 u80 80),Z4094,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1392,Z2269,Z3339⟩,⟨Z706,Z1584,(R Z2483 u80 80),Z3860⟩,⟨Z959,Z1815,Z2753,Z3949⟩⟩,⟨⟨⟨Z158,Z4040,Z158,Z158⟩,(R u120 Z1215 120),(R u120 Z2056 120),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z532,Z4114,Z532,Z532⟩,Z1437,Z2332,Z3563⟩,⟨(R Z772 u80 80),Z1606,Z2630,Z3897⟩,⟨Z989,Z1860,(R u120 Z2840 120),Z3967⟩⟩,⟨⟨⟨Z184,Z4057,Z184,Z184⟩,(R u121 Z1271 121),(R (R Z2169 u74 74) u122 122),Z3263⟩,⟨⟨Z557,Z4134,Z557,Z557⟩,Z1496,Z2373,Z3658⟩,⟨(R u16 Z793 16),Z1737,Z2661,Z3916⟩,⟨Z1037,(R u101 Z1895 101),(R u128 (R u120 Z2903 120) 128),Z3985⟩⟩⟩,⟨⟨⟨⟨Z35,Z4008,Z35,Z35⟩,(R u85 Z1107 85),(R u37 Z1959 37),(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z343,Z4080,Z343,Z343⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2257,Z3317⟩,⟨⟨Z647,Z4161,Z647,Z647⟩,Z1550,Z2425,Z3787⟩,⟨Z924,Z1796,Z2689,Z3937⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4026,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1168 85),Z2029,(R u128 Z3083 128)⟩,⟨⟨(R u65 Z443 65),Z4100,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1423,Z2276,Z3471⟩,⟨(R (R Z719 u74 74) u80 80),Z1588,Z2577,Z3864⟩,⟨Z969,(R Z1839 u44 44),(R u120 Z2793 120),Z3953⟩⟩,⟨⟨⟨Z172,Z4044,Z172,Z172⟩,Z1219,(R u121 Z2100 121),(R u128 Z3199 128)⟩,⟨⟨Z542,Z4119,Z542,Z542⟩,Z1441,Z2351,Z3577⟩,⟨(R u16 Z778 16),(R u128 Z1645 128),Z2642,Z3901⟩,⟨(R Z1013 u28 28),Z1867,Z2850,Z3971⟩⟩,⟨⟨⟨Z188,Z4063,Z188,Z188⟩,Z1282,(R (R (R Z2194 u41 41) u44 44) u59 59),(R u128 Z3294 128)⟩,⟨⟨Z561,Z4139,Z561,Z561⟩,Z1512,Z2382,Z3668⟩,⟨(R u16 Z797 16),Z1752,(R Z2669 u56 56),Z3920⟩,⟨Z1041,(R u101 (R Z1904 u69 69) 101),(R u121 Z2936 121),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4014,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1111 85),(R u101 Z1987 101),(R u121 Z3026 121)⟩,⟨⟨(R Z349 u69 69),Z4084,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1375,Z2261,Z3321⟩,⟨Z657,Z1560,Z2429,Z3818⟩,⟨Z929,Z1800,Z2693,Z3941⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4032,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1180,Z2046,(R u121 Z3132 121)⟩,⟨⟨(R Z455 u74 74),Z4104,(R Z455 u74 74),(R Z455 u74 74)⟩,Z1429,(R u101 Z2310 101),Z3514⟩,⟨(R (R Z723 u74 74) u80 80),Z1596,(R Z2589 u122 122),Z3880⟩,⟨Z979,(R Z1844 u44 44),Z2798,Z3959⟩⟩,⟨⟨⟨Z176,Z4049,Z176,Z176⟩,(R u120 Z1223 120),Z2112,Z3211⟩,⟨⟨Z546,Z4124,Z546,Z546⟩,(R u85 Z1475 85),Z2361,Z3616⟩,⟨(R u16 Z784 16),(R u37 (R u1 Z1666 1) 37),Z2646,Z3906⟩,⟨Z1018,(R u37 Z1873 37),(R u128 (R u120 Z2887 120) 128),Z3976⟩⟩,⟨⟨⟨Z286,Z4067,Z286,Z286⟩,Z1316,Z2218,(R u128 (R u120 Z3299 120) 128)⟩,⟨⟨Z599,Z4145,Z599,Z599⟩,Z1532,Z2394,Z3721⟩,⟨(R u21 (R u1 Z842 1) 21),Z1756,Z2677,Z3924⟩,⟨(R u85 Z1062 85),(R u37 Z1913 37),(R u121 Z2940 121),Z3994⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
