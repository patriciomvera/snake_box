import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2695528 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139104127525053) (lf 57349) (lf 57349)) (node (lf 35736342749201) (lf 109961766567966) (lf 35736342749201) (lf 35736342749201)) (lf 139101174472877) (lf 6510338079)) (node (node (lf 110512261111943) (lf 3490077) (lf 110512261111943) (lf 110512261111943)) (node (lf 127005875364007) (lf 125358687682646) (lf 127005875364007) (lf 127005875364007)) (lf 125358017388676) (lf 128108608413863)) (node (node (lf 29138736029715) (lf 3293515) (lf 29138736029715) (lf 29138736029715)) (lf 16040452263) (lf 8707854109071898083468) (lf 13429734148748914294828)) (node (node (lf 32437673631771) (lf 3539321) (lf 32437673631771) (lf 32437673631771)) (lf 12282388631) (lf 52232641470487) (lf 2007267))) (node (node (node (lf 10000343173) (lf 141304224751841) (lf 10000343173) (lf 10000343173)) (node (lf 88521357598865) (lf 125355600674856) (lf 88521357598865) (lf 88521357598865)) (lf 4362592287) (lf 1008928926708908190)) (node (node (lf 1155085) (lf 3457321) (lf 1155085) (lf 1155085)) (node (lf 11342766245) (lf 138553901154406) (lf 11342766245) (lf 11342766245)) (lf 127008023044231) (lf 62129454243881)) (node (node (lf 810733705035423876) (lf 3293533) (lf 810733705035423876) (lf 810733705035423876)) (lf 62126769446929) (lf 16040714439) (lf 7584211047)) (node (node (lf 18143888236565) (lf 83572547584016) (lf 18143888236565) (lf 18143888236565)) (lf 16711688373) (lf 5839069209) (lf 8121131109))) (node (node (node (lf 4764852231) (lf 3260675) (lf 4764852231) (lf 4764852231)) (node (lf 29140078370853) (lf 117659958689846) (lf 29140078370853) (lf 29140078370853)) (lf 864796144299327662) (lf 9445746397716005126304)) (node (node (lf 96216999387271) (lf 3522869) (lf 96216999387271) (lf 96216999387271)) (lf 7315267629) (lf 128106595147913) (lf 108807751488355205353373736)) (node (node (lf 87421443301523) (lf 3359079) (lf 87421443301523) (lf 87421443301523)) (lf 1466419) (lf 101553310987325458780586000) (lf 62129856946225)) (node (node (lf 6936696433977169445004) (lf 86871619387416) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 12685107355) (lf 16846135515) (lf 16577781943))) (node (node (node (lf 13745036271623) (lf 3457297) (lf 13745036271623) (lf 13745036271623)) (node (lf 1026915284316102788) (lf 1638472) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 12953559201) (lf 130307766132933)) (node (node (lf 7674638256168252850312) (lf 3473729) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 4228259887) (lf 7315529805) (lf 128108474212521)) (node (node (lf 6715326495144419672198) (lf 3375473) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 11363716799950764785684) (lf 132506252353681) (lf 9445818464107210014928)) (node (node (lf 122606218076311) (lf 98966515908636) (lf 122606218076311) (lf 122606218076311)) (lf 68723839311925) (lf 12839366271999406604316) (lf 16980598971)))) (node (node (node (node (lf 1204357) (lf 9445872513899808129212) (lf 1204357) (lf 1204357)) (node (lf 35736342732825) (lf 125354929586206) (lf 35736342732825) (lf 35736342732825)) (lf 139100905971869) (lf 6376054815)) (node (node (lf 92919001325701) (lf 3522847) (lf 92919001325701) (lf 92919001325701)) (node (lf 1035923583082487942) (lf 138552827412566) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 56630687948871) (lf 9076870068535266394278)) (node (node (lf 29138736029701) (lf 3277139) (lf 29138736029701) (lf 29138736029701)) (lf 8781505959783715618958) (lf 7449747535) (lf 132507057823949)) (node (node (lf 87421711769747) (lf 3391869) (lf 87421711769747) (lf 87421711769747)) (lf 12953510069) (lf 118211661586583) (lf 2023651))) (node (node (node (lf 11074117765) (lf 141304224555201) (lf 11074117765) (lf 11074117765)) (node (lf 123708011454623) (lf 138549740404776) (lf 123708011454623) (lf 123708011454623)) (lf 34638307647519) (lf 53332690051153)) (node (node (lf 95118293082253) (lf 3195179) (lf 95118293082253) (lf 95118293082253)) (lf 11342749833) (lf 1646665) (lf 66528037642341)) (node (node (lf 30238650343447) (lf 3318163) (lf 30238650343447) (lf 30238650343447)) (lf 132503030849705) (lf 8781650092566125265038) (lf 7584210991)) (node (node (lf 51129505521685) (lf 100065222246416) (lf 51129505521685) (lf 51129505521685)) (lf 12953395353) (lf 8120967193) (lf 7852564533))) (node (node (node (lf 79187223900077411688054791) (lf 3350935) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 55528088969221) (lf 131953610063926) (lf 55528088969221) (lf 55528088969221)) (lf 35738356260913) (lf 6913040483)) (node (node (lf 927828394321764486) (lf 3473719) (lf 927828394321764486) (lf 927828394321764486)) (lf 11879686309) (lf 1044949476249747592) (lf 128108608659625)) (node (node (lf 100615985504407) (lf 3506535) (lf 100615985504407) (lf 100615985504407)) (lf 3959873587) (lf 114912858284177) (lf 13577312605488510795824)) (node (node (lf 8117414155484147122316) (lf 105563317338136) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 12550824091) (lf 14967070875) (lf 17249018103))) (node (node (node (lf 13745036271621) (lf 3227925) (lf 13745036271621) (lf 13745036271621)) (node (lf 30239321546759) (lf 126457259802696) (lf 30239321546759) (lf 30239321546759)) (lf 17248559265) (lf 8707908163813707907236)) (node (node (lf 1812111379) (lf 3178821) (lf 1812111379) (lf 1812111379)) (lf 3154436111) (lf 6241755149) (lf 136904835670185)) (node (node (lf 18143619768341) (lf 3482023) (lf 18143619768341) (lf 18143619768341)) (lf 12685058213) (lf 1728595) (lf 9445818464106941382832)) (node (node (lf 8191075032088930599054) (lf 1277980) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 33538661785629) (lf 123709890977949) (lf 68726792364093)))) (node (node (node (node (lf 1409359877) (lf 8255299647) (lf 1409359877) (lf 1409359877)) (node (lf 35736342700049) (lf 138549069316126) (lf 35736342700049) (lf 35736342700049)) (lf 1564735) (lf 123710025195679)) (node (node (lf 110511187435657) (lf 3227941) (lf 110511187435657) (lf 110511187435657)) (node (lf 57727112241189) (lf 136354475212896) (lf 57727112241189) (lf 57727112241189)) (lf 118211393167559) (lf 9076870067985174806694)) (node (node (lf 99516071190675) (lf 3178841) (lf 99516071190675) (lf 99516071190675)) (lf 35737416622097) (lf 7449862223) (lf 132507057627309)) (node (node (lf 120407060603027) (lf 3539325) (lf 120407060603027) (lf 120407060603027)) (lf 12953510057) (lf 1108007568553951382) (lf 2056403))) (node (node (node (lf 13221798021) (lf 141303419248833) (lf 13221798021) (lf 13221798021)) (node (lf 106113677893777) (lf 123157382692916) (lf 106113677893777) (lf 106113677893777)) (lf 96111964126363120197550110) (lf 12986944728738600452128)) (node (node (lf 918828891648401540) (lf 3326251) (lf 918828891648401540) (lf 918828891648401540)) (lf 385069) (lf 4899512329) (lf 66527500738601)) (node (node (lf 30238650327059) (lf 3228003) (lf 30238650327059) (lf 30238650327059)) (lf 132503030833321) (lf 62127843418185) (lf 132507192058063)) (node (node (lf 85837127663781805736280084) (lf 117657408552976) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 864791196094234776) (lf 1549304248285069336) (lf 16980549861))) (node (node (node (lf 13355786375) (lf 3547567) (lf 13355786375) (lf 13355786375)) (node (lf 10773348923201055662084) (lf 1572928) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 1441187619047702560) (lf 1876069)) (node (node (lf 44532435656713) (lf 3391803) (lf 44532435656713) (lf 44532435656713)) (lf 12684992677) (lf 181425459019852) (lf 136904835915977)) (node (node (lf 118209782161559) (lf 3178861) (lf 118209782161559) (lf 118209782161559)) (lf 12550856883) (lf 123709085556937) (lf 132507192107217)) (node (node (lf 52229017165847) (lf 123155503644696) (lf 52229017165847) (lf 52229017165847)) (lf 35738222026805) (lf 1810525) (lf 2056315))) (node (node (node (lf 40134926016521) (lf 3326231) (lf 40134926016521) (lf 40134926016521)) (node (lf 56628540137479) (lf 1753174) (lf 56628540137479) (lf 56628540137479)) (lf 55530236715013) (lf 1892455)) (node (node (lf 10403111059) (lf 3211591) (lf 10403111059) (lf 10403111059)) (lf 7449468943) (lf 15906513101) (lf 68727060930661)) (node (node (lf 1677910025) (lf 3539315) (lf 1677910025) (lf 1677910025)) (lf 9002857884217955877012) (lf 1522266157846519826) (lf 958515)) (node (node (lf 8191210140077751713934) (lf 126454307012636) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 95507501207548606221221916) (lf 139103322218653) (lf 14020088513050138345532)))) (node (node (node (node (lf 2483200005) (lf 210014909087806) (lf 2483200005) (lf 2483200005)) (node (lf 88521357631641) (lf 109962437656616) (lf 88521357631641) (lf 88521357631641)) (lf 35738356211743) (lf 122610245099679)) (node (node (lf 7379454313395251101828) (lf 3309863) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 10920940892388331929636) (lf 136354743648356) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 127007083520135) (lf 57731273498697)) (node (node (lf 99516071190661) (lf 3293529) (lf 99516071190661) (lf 99516071190661)) (lf 62126769446957) (lf 14966989007) (lf 1080994217999302828)) (node (node (lf 981886983952629915) (lf 3441023) (lf 981886983952629915) (lf 981886983952629915)) (lf 16711606441) (lf 6510272585) (lf 1728691))) (node (node (node (lf 2617319431) (lf 3187075) (lf 2617319431) (lf 2617319431)) (node (lf 123708011454617) (lf 138550545711156) (lf 123708011454617) (lf 123708011454617)) (lf 106115691372703) (lf 141302345490593)) (node (node (lf 43432789811215) (lf 3391797) (lf 43432789811215) (lf 43432789811215)) (lf 1532079) (lf 114912455614661) (lf 62129453998121)) (node (node (lf 47832447049751) (lf 3391845) (lf 47832447049751) (lf 47832447049751)) (lf 132503030800529) (lf 62128917192777) (lf 131957436235982)) (node (node (lf 86322065875085) (lf 131951059927056) (lf 86322065875085) (lf 86322065875085)) (lf 4228358203) (lf 6376087635) (lf 16712130791))) (node (node (node (lf 13355901063) (lf 3293449) (lf 13355901063) (lf 13355901063)) (node (lf 125905424130181) (lf 126456722931776) (lf 125905424130181) (lf 125905424130181)) (lf 12953575601) (lf 107598678076773038304280612)) (node (node (lf 6493974569610265067656) (lf 3211583) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 15906349229) (lf 14631420108) (lf 132506789388489)) (node (node (lf 100615985488007) (lf 3211631) (lf 100615985488007) (lf 100615985488007)) (lf 1482805) (lf 123709085556881) (lf 132507057856721)) (node (node (lf 86441664369572614550765582) (lf 136349643374616) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 68723570860085) (lf 68725987057741) (lf 1007707))) (node (node (node (lf 92918464454791) (lf 3522841) (lf 92918464454791) (lf 92918464454791)) (node (lf 127005338443943) (lf 1966192) (lf 127005338443943) (lf 127005338443943)) (lf 125907571875973) (lf 13208364209916567371846)) (node (node (lf 14161240211) (lf 3490121) (lf 14161240211) (lf 14161240211)) (lf 11879702671) (lf 13758931085) (lf 68727060930605)) (node (node (lf 10268893321) (lf 3424633) (lf 10268893321) (lf 10268893321)) (lf 1396149973036711958) (lf 119861130453138) (lf 811059)) (node (node (lf 35736342749213) (lf 92369580261406) (lf 35736342749213) (lf 35736342749213)) (lf 103916399665309) (lf 1826911) (lf 141304224719037))))) (node (node (node (node (node (lf 155653) (lf 9445872513900345131228) (lf 155653) (lf 155653)) (node (lf 53328528793617) (lf 1294366) (lf 53328528793617) (lf 53328528793617)) (lf 139101174472861) (lf 6376087639)) (node (node (lf 84122371432581) (lf 3359007) (lf 84122371432581) (lf 84122371432581)) (node (lf 127005338427527) (lf 126458199326806) (lf 127005338427527) (lf 127005338427527)) (lf 1630279) (lf 127008828350631)) (node (node (lf 29139004465171) (lf 3342667) (lf 29139004465171) (lf 29139004465171)) (lf 12819226767) (lf 1695823) (lf 13429788193594314162220)) (node (node (lf 50029859676187) (lf 3187075) (lf 50029859676187) (lf 50029859676187)) (lf 12819292327) (lf 52232641372183) (lf 2007251))) (node (node (node (lf 11074084997) (lf 141304224751809) (lf 11074084997) (lf 11074084997)) (node (lf 106113677910169) (lf 126455112319016) (lf 106113677910169) (lf 106113677910169)) (lf 34638576148511) (lf 1008928926440472734)) (node (node (lf 9887797121271134789636) (lf 3506473) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 11879653543) (lf 136355548954736) (lf 11879653543) (lf 11879653543)) (lf 963883583378350214) (lf 66527500755017)) (node (node (lf 1237015) (lf 3342685) (lf 1237015) (lf 1237015)) (lf 91882494582086001678942224) (lf 13893165199) (lf 62129856897103)) (node (node (lf 33537319477275) (lf 85771570872336) (lf 33537319477275) (lf 33537319477275)) (lf 12148088985) (lf 8120885273) (lf 8121131061))) (node (node (node (lf 2617434119) (lf 3293443) (lf 2617434119) (lf 2617434119)) (node (lf 55528357437477) (lf 123157516910646) (lf 55528357437477) (lf 55528357437477)) (lf 864796144299327646) (lf 1153045214564843680)) (node (node (lf 96217938927759) (lf 3359031) (lf 96217938927759) (lf 96217938927759)) (lf 4094009381) (lf 1044949476249747652) (lf 132506789404901)) (node (node (lf 100615582834835) (lf 3408231) (lf 100615582834835) (lf 100615582834835)) (lf 3691421747) (lf 101553901283135817486237712) (lf 62129856913457)) (node (node (lf 8117288054694580748428) (lf 92369177608216) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 16845873339) (lf 14832853147) (lf 16577650871))) (node (node (node (lf 22541129293831) (lf 3490065) (lf 22541129293831) (lf 22541129293831)) (node (lf 1368103) (lf 117661166649416) (lf 1368103) (lf 1368103)) (lf 17248559293) (lf 130307497435301)) (node (node (lf 7674638256168252833928) (lf 3506497) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3288719375) (lf 6241755205) (lf 136905372803273)) (node (node (lf 7895918115861830975622) (lf 3408241) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 11363716796102272647188) (lf 8855446076609906966728) (lf 9445818464107210014896)) (node (node (lf 105014032031887) (lf 100066027552796) (lf 105014032031887) (lf 105014032031887)) (lf 35738221912093) (lf 12839492374438441861148) (lf 16846119099)))) (node (node (node (node (lf 1204359) (lf 9335178535360133824700) (lf 1204359) (lf 1204359)) (node (lf 35736342732817) (lf 126454441230366) (lf 35736342732817) (lf 35736342732817)) (lf 139100905906333) (lf 6375989279)) (node (node (lf 110511187370117) (lf 3293473) (lf 110511187370117) (lf 110511187370117)) (node (lf 1035927981128999046) (lf 125359358771296) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 56630687883271) (lf 8781695141208057757862)) (node (node (lf 29139004465157) (lf 3359063) (lf 29139004465157) (lf 29139004465157)) (lf 1450033) (lf 5436465167) (lf 132507057823917)) (node (node (lf 102815008792731) (lf 3416479) (lf 102815008792731) (lf 102815008792731)) (lf 12282405033) (lf 122609976533143) (lf 2023635))) (node (node (node (lf 13221601413) (lf 141303956250849) (lf 13221601413) (lf 13221601413)) (node (lf 88521223381137) (lf 100067638165556) (lf 88521223381137) (lf 88521223381137)) (lf 4228309039) (lf 6510338129)) (node (node (lf 112710479126669) (lf 3244331) (lf 112710479126669) (lf 112710479126669)) (lf 11879653513) (lf 40136939708425) (lf 62129454227529)) (node (node (lf 47830836387863) (lf 3342687) (lf 47830836387863) (lf 47830836387863)) (lf 132504104607919) (lf 1712209) (lf 7449927759)) (node (node (lf 51131384602653) (lf 105562780467216) (lf 51131384602653) (lf 51131384602653)) (lf 16711688361) (lf 8120770585) (lf 16980582645))) (node (node (node (lf 9597689991) (lf 3416479) (lf 9597689991) (lf 9597689991)) (node (lf 55528894341157) (lf 136351656640566) (lf 55528894341157) (lf 55528894341157)) (lf 35738221944865) (lf 194620404039779)) (node (node (lf 927837190414786694) (lf 3506487) (lf 927837190414786694) (lf 927837190414786694)) (lf 12685025453) (lf 1044949476249731208) (lf 136905372803303)) (node (node (lf 118208171548823) (lf 3539303) (lf 118208171548823) (lf 118208171548823)) (lf 3691405331) (lf 132506252353743) (lf 13577312605488242360368)) (node (node (lf 8117414157133615890572) (lf 109961363914776) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 16845856923) (lf 14698569883) (lf 17249018101))) (node (node (node (lf 22541666164741) (lf 3211543) (lf 22541666164741) (lf 22541666164741)) (node (lf 56628540153895) (lf 131954818023496) (lf 56628540153895) (lf 56628540153895)) (lf 9445602264933595480224) (lf 9003056068993060733092)) (node (node (lf 10134659219) (lf 3227973) (lf 10134659219) (lf 10134659219)) (lf 7449468967) (lf 7315496973) (lf 9150666052579048063144)) (node (node (lf 13745439023113) (lf 3539313) (lf 13745439023113) (lf 13745439023113)) (lf 12685058197) (lf 6107619411) (lf 9445818463007429755056)) (node (node (lf 8191210140627843104918) (lf 117658213859356) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570810925) (lf 139103053766813) (lf 14020088513050675347548)))) (node (node (node (node (lf 2483101701) (lf 8255168575) (lf 2483101701) (lf 2483101701)) (node (lf 53330676293657) (lf 98967321215016) (lf 53330676293657) (lf 53330676293657)) (lf 35738356244535) (lf 123710025162959)) (node (node (lf 110512261177481) (lf 3309861) (lf 110512261177481) (lf 110512261177481)) (node (lf 57727649128487) (lf 138553498501216) (lf 57727649128487) (lf 57727649128487)) (lf 127007486189767) (lf 1908841)) (node (node (lf 99516339626131) (lf 3211609) (lf 99516339626131) (lf 99516339626131)) (lf 62126769446959) (lf 6375989263) (lf 139104127590605)) (node (node (lf 120409073885339) (lf 3359103) (lf 120409073885339) (lf 120409073885339)) (lf 12953510041) (lf 1108003719927611542) (lf 2056371))) (node (node (node (lf 7231862348606289805445) (lf 1157563659344281792) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 123705863938193) (lf 125356405981236) (lf 123705863938193) (lf 123705863938193)) (lf 106115691405495) (lf 141302345490653)) (node (node (lf 918828892453732493) (lf 3457327) (lf 918828892453732493) (lf 918828892453732493)) (lf 163831125229612) (lf 7047094345) (lf 57731139051561)) (node (node (lf 47832446984211) (lf 3309923) (lf 47832446984211) (lf 47832446984211)) (lf 132504104607917) (lf 62128917192781) (lf 132507192058031)) (node (node (lf 88521223397525) (lf 123154966773776) (lf 88521223397525) (lf 88521223397525)) (lf 1116998272919437480) (lf 12691900407449786056728) (lf 16980549813))) (node (node (node (lf 11208351879) (lf 3383707) (lf 11208351879) (lf 11208351879)) (node (lf 125905692598437) (lf 117660629778496) (lf 125905692598437) (lf 125905692598437)) (lf 11806208975238779502624) (lf 59930430971941)) (node (node (lf 44533509398537) (lf 3522875) (lf 44533509398537) (lf 44533509398537)) (lf 11611185293) (lf 1695949) (lf 136904835915945)) (node (node (lf 100615985488019) (lf 3309933) (lf 100615985488019) (lf 100615985488019)) (lf 12282388627) (lf 132505178579145) (lf 132507192107185)) (node (node (lf 52229017165839) (lf 125354526933016) (lf 52229017165839) (lf 52229017165839)) (lf 35738222026781) (lf 68725987057755) (lf 1024123))) (node (node (node (lf 40134926082057) (lf 3375385) (lf 40134926082057) (lf 40134926082057)) (node (lf 10846928735012546469894) (lf 1835104) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 1459208065542299652) (lf 61029942616103)) (node (node (lf 12013723795) (lf 3227975) (lf 12013723795) (lf 12013723795)) (lf 91277957943850287122137102) (lf 14027432077) (lf 62129722662989)) (node (node (lf 2214797333) (lf 3252619) (lf 2214797333) (lf 2214797333)) (lf 1499191) (lf 14698602707) (lf 1007715)) (node (node (lf 1318945) (lf 131951865233436) (lf 1318945) (lf 1318945)) (lf 95509714830349899919622172) (lf 139103053652125) (lf 114852565098911132447113276)))) (node (node (node (node (lf 4630683653) (lf 210014908956734) (lf 4630683653) (lf 4630683653)) (node (lf 88521357631633) (lf 1376296) (lf 88521357631633) (lf 88521357631633)) (lf 4362592311) (lf 122609976598687)) (node (node (lf 7379454317793297612932) (lf 3375401) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 10920940888539839889416) (lf 138553766936676) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 127008023109831) (lf 57731273498665)) (node (node (lf 99516339626117) (lf 3342681) (lf 99516339626117) (lf 99516339626117)) (lf 35737416572945) (lf 16040730831) (lf 1135039063399170220)) (node (node (lf 981886983818403986) (lf 3473791) (lf 981886983818403986) (lf 981886983818403986)) (lf 16711606425) (lf 8120967255) (lf 9224480056518695862450))) (node (node (node (lf 4764803079) (lf 3195139) (lf 4764803079) (lf 4764803079)) (node (lf 123708011454609) (lf 105565330604086) (lf 123708011454609) (lf 123708011454609)) (lf 106115691307167) (lf 1153045214564942032)) (node (node (lf 9961593105863934074886) (lf 3424565) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12483674284) (lf 128106595147973) (lf 66527500509225)) (node (node (lf 47832446984199) (lf 3424613) (lf 47832446984199) (lf 47832446984199)) (lf 132504104607889) (lf 53331750363153) (lf 131957436039342)) (node (node (lf 103914386186389) (lf 136349106503696) (lf 103914386186389) (lf 103914386186389)) (lf 4094124083) (lf 104576584825608357357961242) (lf 16712130775))) (node (node (node (lf 13356032135) (lf 3293453) (lf 13356032135) (lf 13356032135)) (node (lf 125906229502117) (lf 131954281152576) (lf 125906229502117) (lf 125906229502117)) (lf 12953575585) (lf 107598382910851810972958756)) (node (node (lf 7674566190327676371080) (lf 3375425) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 15906218125) (lf 1679437) (lf 132506789388457)) (node (node (lf 118208171532423) (lf 3244399) (lf 118208171532423) (lf 118208171532423)) (lf 33538661720085) (lf 132506252353737) (lf 141303419347153)) (node (node (lf 88521357615255) (lf 138548666662936) (lf 88521357615255) (lf 88521357615255)) (lf 68723570860061) (lf 53332555702301) (lf 1007675))) (node (node (node (lf 110510650499207) (lf 3162395) (lf 110510650499207) (lf 110510650499207)) (node (lf 127005875314855) (lf 2031736) (lf 127005875314855) (lf 127005875314855)) (lf 125907840311429) (lf 13208364209916567371814)) (node (node (lf 7748434236364146507923) (lf 3162443) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16040468655) (lf 15906611405) (lf 62129722466349)) (node (node (lf 10268876937) (lf 3449251) (lf 10268876937) (lf 10268876937)) (lf 1396146124410372118) (lf 1761367) (lf 13651140117477859147826)) (node (node (lf 53328528793629) (lf 98966650126366) (lf 53328528793629) (lf 53328528793629)) (lf 139100906021045) (lf 6510338139) (lf 141304224653533))))) (node (node (node (node (node (lf 141838207991812) (lf 9445872513900345131196) (lf 141838207991812) (lf 141838207991812)) (node (lf 53330676293663) (lf 117658348077086) (lf 53330676293663) (lf 53330676293663)) (lf 103915996946589) (lf 6376087583)) (node (node (lf 92918464454789) (lf 3440927) (lf 92918464454789) (lf 92918464454789)) (node (lf 127005875298439) (lf 131955757547606) (lf 127005875298439) (lf 127005875298439)) (lf 56630687899719) (lf 131407143297191)) (node (node (lf 15944596496389) (lf 3293521) (lf 15944596496389) (lf 15944596496389)) (lf 16040583343) (lf 5436465223) (lf 13429788191944442740780)) (node (node (lf 32437539397651) (lf 3219847) (lf 32437539397651) (lf 32437539397651)) (lf 12282290327) (lf 12617996332616565440534) (lf 2007219))) (node (node (node (lf 13221568645) (lf 141304224686305) (lf 13221568645) (lf 13221568645)) (node (lf 123705863954585) (lf 131952670539816) (lf 123705863954585) (lf 123705863954585)) (lf 4228341815) (lf 1004422578034032798)) (node (node (lf 86321394720901) (lf 3522857) (lf 86321394720901) (lf 86321394720901)) (node (lf 11342766217) (lf 138554572243056) (lf 11342766217) (lf 11342766217)) (lf 1035941177416278150) (lf 66527500754985)) (node (node (lf 30238247673875) (lf 3211615) (lf 30238247673875) (lf 30238247673875)) (lf 91882494649641645491191824) (lf 16040845519) (lf 62129856897071)) (node (node (lf 51129505521691) (lf 86871082516496) (lf 51129505521691) (lf 51129505521691)) (lf 16711590057) (lf 8120967241) (lf 8389566565))) (node (node (node (lf 4764917767) (lf 3318163) (lf 4764917767) (lf 4764917767)) (node (lf 29139809902597) (lf 125356540198966) (lf 29139809902597) (lf 29139809902597)) (lf 864796144030826654) (lf 1153045214430625952)) (node (node (lf 113810124972175) (lf 3408183) (lf 113810124972175) (lf 113810124972175)) (lf 7315234853) (lf 936859236700815496) (lf 136904835916005)) (node (node (lf 118207768879251) (lf 3424615) (lf 118207768879251) (lf 118207768879251)) (lf 3959857203) (lf 123709085573321) (lf 13577312605488510992464)) (node (node (lf 8117414157133615939732) (lf 98966247473176) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12819325083) (lf 14967070931) (lf 2039929))) (node (node (node (lf 22541666164743) (lf 3522833) (lf 22541666164743) (lf 22541666164743)) (node (lf 30239724216359) (lf 123158724870216) (lf 30239724216359) (lf 30239724216359)) (lf 12953460897) (lf 9003074085041039229124)) (node (node (lf 1204243) (lf 3522881) (lf 1204243) (lf 1204243)) (lf 7449485359) (lf 7315497029) (lf 136905372803241)) (node (node (lf 7896026202252887867526) (lf 3441009) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 11363716799950764670996) (lf 8855378520966094717072) (lf 8892402629997261095088)) (node (node (lf 122608365592719) (lf 105563585773596) (lf 122608365592719) (lf 122608365592719)) (lf 68723839311917) (lf 12839492374438441746460) (lf 138555311210682)))) (node (node (node (node (lf 9798992004) (lf 9445872510601273245884) (lf 9798992004) (lf 9798992004)) (node (lf 53328528777233) (lf 131951999451166) (lf 53328528777233) (lf 53328528777233)) (lf 7084401006900703232156) (lf 105784551419033653416149022)) (node (node (lf 110512261111941) (lf 3178789) (lf 110512261111941) (lf 110512261111941)) (node (lf 1384489) (lf 126458870415456) (lf 1384489) (lf 1384489)) (lf 12027664488512367419398) (lf 9076843046387410583718)) (node (node (lf 10182728842672787832836) (lf 3424599) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 35737416622121) (lf 6375989319) (lf 139104396091597)) (node (node (lf 120407194837147) (lf 3441021) (lf 120407194837147) (lf 120407194837147)) (lf 12282405017) (lf 1108007568553951430) (lf 2023603))) (node (node (node (lf 11074183301) (lf 141303956250817) (lf 11074183301) (lf 11074183301)) (node (lf 106113677893785) (lf 105565196386356) (lf 106113677893785) (lf 106113677893785)) (lf 4228309023) (lf 6510338081)) (node (node (lf 112710479093893) (lf 3260715) (lf 112710479093893) (lf 112710479093893)) (lf 15637749897) (lf 5436416071) (lf 62129454227497)) (node (node (lf 30238247673863) (lf 3490145) (lf 30238247673863) (lf 30238247673863)) (lf 132503030849681) (lf 62128917192783) (lf 7449927727)) (node (node (lf 33537050976269) (lf 109960827043856) (lf 33537050976269) (lf 33537050976269)) (lf 16711688345) (lf 1549304248956272712) (lf 16712114405))) (node (node (node (lf 10134560903) (lf 3449251) (lf 10134560903) (lf 10134560903)) (node (lf 55528894275589) (lf 138550679928886) (lf 55528894275589) (lf 55528894275589)) (lf 11806208975238779502624) (lf 15504023779)) (node (node (lf 927837191354310790) (lf 3522871) (lf 927837191354310790) (lf 927837191354310790)) (lf 11879686285) (lf 647245) (lf 132506789404873)) (node (node (lf 100615582834823) (lf 3178857) (lf 100615582834823) (lf 100615582834823)) (lf 12282405043) (lf 123709085573265) (lf 13577312604388730732592)) (node (node (lf 1302559) (lf 1245208) (lf 1302559) (lf 1302559)) (lf 9224227824150620029082) (lf 16846119067) (lf 17249018089))) (node (node (node (lf 40134925950981) (lf 3277079) (lf 40134925950981) (lf 40134925950981)) (node (lf 56627600613383) (lf 136352864600136) (lf 56627600613383) (lf 56627600613383)) (lf 1613893) (lf 9003074083391570215076)) (node (node (lf 12013707411) (lf 3293509) (lf 12013707411) (lf 12013707411)) (lf 4228243471) (lf 14027432133) (lf 8855486620552901755048)) (node (node (lf 1677910037) (lf 3359091) (lf 1677910037) (lf 1677910037)) (lf 12148056213) (lf 5839151123) (lf 1007733)) (node (node (lf 8191210140627843104910) (lf 123155772080156) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 68723570810909) (lf 139103322218701) (lf 14020088513050675347516)))) (node (node (node (node (lf 4630585349) (lf 7449862207) (lf 4630585349) (lf 4630585349)) (node (lf 53330676293649) (lf 100066832859176) (lf 53330676293649) (lf 53330676293649)) (lf 4362592315) (lf 123710025162911)) (node (node (lf 110512261243017) (lf 3211559) (lf 110512261243017) (lf 110512261243017)) (node (lf 26940786647049) (lf 126459138850916) (lf 26940786647049) (lf 26940786647049)) (lf 127008023060679) (lf 62129454243941)) (node (node (lf 86321931657349) (lf 3227993) (lf 86321931657349) (lf 86321931657349)) (lf 35737416605737) (lf 7449731087) (lf 139104127590573)) (node (node (lf 120407194820755) (lf 3383707) (lf 120407194820755) (lf 120407194820755)) (lf 16711688375) (lf 1108007568553853078) (lf 1859795))) (node (node (node (lf 1105927) (lf 1157563658807279808) (lf 1105927) (lf 1105927)) (node (lf 123708011454621) (lf 126455917625396) (lf 123708011454621) (lf 123708011454621)) (lf 106115691405471) (lf 123710025212065)) (node (node (lf 918828892453707908) (lf 3178801) (lf 918828892453707908) (lf 918828892453707908)) (lf 1433773) (lf 5436416009) (lf 66528037642313)) (node (node (lf 30238650327047) (lf 3342691) (lf 30238650327047) (lf 30238650327047)) (lf 132503030833297) (lf 53331750395921) (lf 132507191861423)) (node (node (lf 88521223397517) (lf 125353990062096) (lf 88521223397517) (lf 88521223397517)) (lf 1116998272919339160) (lf 1794139) (lf 16443547829))) (node (node (node (lf 13355835527) (lf 3522823) (lf 13355835527) (lf 13355835527)) (node (lf 99517145063557) (lf 123158187999296) (lf 99517145063557) (lf 99517145063557)) (lf 1441187619047604256) (lf 59930162274341)) (node (node (lf 82209907429036952849072136) (lf 3178813) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 15906218149) (lf 1794253) (lf 128108608430249)) (node (node (lf 118208171532435) (lf 3342701) (lf 118208171532435) (lf 118208171532435)) (lf 12550824083) (lf 114912724066449) (lf 141303419363537)) (node (node (lf 86441664369572614550798358) (lf 126454038577176) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 68723839311931) (lf 53332555816989) (lf 8389615707))) (node (node (node (lf 79791760533807327459983364) (lf 3408153) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10847144907794660253702) (lf 1867876) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 125907840344261) (lf 61029808365639)) (node (node (lf 14161207443) (lf 3293511) (lf 14161207443) (lf 14161207443)) (lf 11879702695) (lf 14832738501) (lf 62129722662957)) (node (node (lf 10330320810210796666888) (lf 3375481) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 34638307581975) (lf 14430134419) (lf 1007699)) (node (node (lf 18144022470681) (lf 136349911810076) (lf 18144022470681) (lf 18144022470681)) (lf 95509714816837451367415836) (lf 1008927827197264028) (lf 14020088509751603462204)))) (node (node (node (node (lf 4630814725) (lf 210014103650366) (lf 4630814725) (lf 4630814725)) (node (lf 106113677910173) (lf 117659019165736) (lf 106113677910173) (lf 106113677910173)) (lf 35738356146207) (lf 1008928926708973774)) (node (node (lf 7379454317793767399558) (lf 3408169) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 10920940892388331929608) (lf 131956831289446) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 118211393151111) (lf 66528037642343)) (node (node (lf 810733705035423890) (lf 3440987) (lf 810733705035423890) (lf 810733705035423890)) (lf 62126769446953) (lf 14027448463) (lf 1135037413527748780)) (node (node (lf 981886983952621714) (lf 3506559) (lf 981886983952621714) (lf 981886983952621714)) (lf 12953493673) (lf 6510272537) (lf 2007157))) (node (node (node (lf 1543626759) (lf 3227907) (lf 1543626759) (lf 1543626759)) (node (lf 7084274890716363292816) (lf 109963377180726) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 105015911309471) (lf 1013431976714698912)) (node (node (lf 9961593105864873598982) (lf 3473717) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 3288703013) (lf 110514274869385) (lf 108807751488355205487820872)) (node (node (lf 84023517438318590189256710) (lf 3457381) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 7084346957107568115856) (lf 62127843385361) (lf 131407076245678)) (node (node (lf 103914386186381) (lf 138548129792016) (lf 103914386186381) (lf 103914386186381)) (lf 94905178124558541550665754) (lf 14967087323) (lf 16712130743))) (node (node (node (lf 7305658333200028598407) (lf 3211535) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 125906229436549) (lf 136352327729216) (lf 125906229436549) (lf 125906229436549)) (lf 17248559295) (lf 107598678058756990325784612)) (node (node (lf 7674638247921714299016) (lf 3408193) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1433647) (lf 5436448837) (lf 136904835899593)) (node (node (lf 118209782210711) (lf 3285391) (lf 118209782210711) (lf 118209782210711)) (lf 11363464594523139899412) (lf 123709085524113) (lf 141303419314385)) (node (node (lf 122606352326811) (lf 86871887822876) (lf 122606352326811) (lf 122606352326811)) (lf 35738221977645) (lf 68725987057693) (lf 8255135803))) (node (node (node (lf 92919001325703) (lf 3244315) (lf 92919001325703) (lf 92919001325703)) (node (lf 127004935774343) (lf 2064508) (lf 127004935774343) (lf 127004935774343)) (lf 125358017413317) (lf 13208337187768711561254)) (node (node (lf 1220629) (lf 3195211) (lf 1220629) (lf 1220629)) (lf 12819226791) (lf 14832738445) (lf 68726792429645)) (node (node (lf 720660063086346376) (lf 3473785) (lf 720660063086346376) (lf 720660063086346376)) (lf 1396149973036613654) (lf 6376054807) (lf 2023669)) (node (node (lf 18144022437905) (lf 100066161770526) (lf 18144022437905) (lf 18144022437905)) (lf 139100906021021) (lf 6510338135) (lf 141304224653501))))) (node (node (node (node (node (lf 1106053) (lf 9445872513900345000124) (lf 1106053) (lf 1106053)) (node (lf 18143888220177) (lf 123155906297886) (lf 18143888220177) (lf 18143888220177)) (lf 139100905971885) (lf 6376054863)) (node (node (lf 110510650499205) (lf 3490079) (lf 110510650499205) (lf 110510650499205)) (node (lf 819750800968704134) (lf 136353804124246) (lf 819750800968704134) (lf 819750800968704134)) (lf 56629748359175) (lf 9076870068535266394310)) (node (node (lf 29139004497941) (lf 3227987) (lf 29139004497941) (lf 29139004497941)) (lf 16040452239) (lf 6376005711) (lf 139104396091621)) (node (node (lf 10404369013426366930962) (lf 3375485) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 9076653868811560468630) (lf 122609976631495) (lf 2056439))) (node (node (node (lf 10000375941) (lf 141304224686273) (lf 10000375941) (lf 10000375941)) (node (lf 123705863954577) (lf 136350717116456) (lf 123705863954577) (lf 123705863954577)) (lf 4228341791) (lf 1843297)) (node (node (lf 112709673787525) (lf 3162411) (lf 112709673787525) (lf 112709673787525)) (node (lf 11879653541) (lf 138555109113976) (lf 11879653541) (lf 11879653541)) (lf 1035945575865442438) (lf 57731273269289)) (node (node (lf 47830433718291) (lf 3244383) (lf 47830433718291) (lf 47830433718291)) (lf 97318524493969) (lf 16040714383) (lf 7584211023)) (node (node (lf 51129237069845) (lf 92368640737296) (lf 51129237069845) (lf 51129237069845)) (lf 16711590041) (lf 6510157849) (lf 8389566517))) (node (node (node (lf 4765048839) (lf 3326211) (lf 4765048839) (lf 4765048839)) (node (lf 55528894308389) (lf 126456051843126) (lf 55528894308389) (lf 55528894308389)) (lf 1581121) (lf 1859683)) (node (node (lf 783713206245908614) (lf 3424567) (lf 783713206245908614) (lf 783713206245908614)) (lf 7315365933) (lf 1044945627757707400) (lf 128108608659657)) (node (node (lf 87421443301511) (lf 3457383) (lf 87421443301511) (lf 87421443301511)) (lf 3557187603) (lf 132505178595529) (lf 13577312605488510992432)) (node (node (lf 8117414157133615939724) (lf 100065759117336) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 16845889723) (lf 16846151899) (lf 206716307144808))) (node (node (node (lf 40134925950983) (lf 3178773) (lf 40134925950983) (lf 40134925950983)) (node (lf 56628003282983) (lf 125357748158536) (lf 56628003282983) (lf 56628003282983)) (lf 17248559281) (lf 9003074085041039229092)) (node (node (lf 1543675923) (lf 3547567) (lf 1543675923) (lf 1543675923)) (lf 4228243495) (lf 7315628109) (lf 132506789159081)) (node (node (lf 1253401) (lf 3457393) (lf 1253401) (lf 1253401)) (lf 12148170901) (lf 8855446076609906966672) (lf 9445818464107209818288)) (node (node (lf 7010483411371519295630) (lf 109961632350236) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 68723839311901) (lf 139103322218715) (lf 2072701)))) (node (node (node (node (lf 1089541) (lf 8255299679) (lf 1089541) (lf 1089541)) (node (lf 53330676293661) (lf 136350046027806) (lf 53330676293661) (lf 53330676293661)) (lf 9298023808194401697964) (lf 123710025195735)) (node (node (lf 92919001391241) (lf 3195173) (lf 92919001391241) (lf 92919001391241)) (node (lf 26940786663461) (lf 131956428636256) (lf 26940786663461) (lf 26940786663461)) (lf 12027736550504854511622) (lf 9076870068535266164902)) (node (node (lf 86321931657363) (lf 3490135) (lf 86321931657363) (lf 86321931657363)) (lf 62125695688745) (lf 7449731143) (lf 139104396091565)) (node (node (lf 102814874558611) (lf 3473789) (lf 102814874558611) (lf 102814874558611)) (lf 16711606453) (lf 999917328870719638) (lf 2056419))) (node (node (node (lf 13221666949) (lf 141303956119745) (lf 13221666949) (lf 13221666949)) (node (lf 123705863938201) (lf 1474612) (lf 123705863938201) (lf 123705863938201)) (lf 4228243487) (lf 6510321697)) (node (node (lf 112711552966797) (lf 3309867) (lf 112711552966797) (lf 112711552966797)) (lf 8560081976655523119240) (lf 5436416069) (lf 66527500738633)) (node (node (lf 47832447000599) (lf 3514795) (lf 47832447000599) (lf 47832447000599)) (lf 97318390276241) (lf 53331750395977) (lf 13503521126143398363182)) (node (node (lf 51131384569877) (lf 1179664) (lf 51131384569877) (lf 51131384569877)) (lf 16711491737) (lf 1549291054145536024) (lf 16712114357))) (node (node (node (lf 11208302727) (lf 3514795) (lf 11208302727) (lf 11208302727)) (node (lf 10773132750418941878276) (lf 109964048269376) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 1441187619047702576) (lf 15436906723)) (node (node (lf 1187857) (lf 3359035) (lf 1187857) (lf 1187857)) (lf 15906250925) (lf 745549) (lf 132506789404841)) (node (node (lf 118207768879239) (lf 3260777) (lf 118207768879239) (lf 118207768879239)) (lf 12148170899) (lf 132505178595473) (lf 141303419363565)) (node (node (lf 52229017165851) (lf 117657945423896) (lf 52229017165851) (lf 52229017165851)) (lf 1548349) (lf 9224371956933029675162) (lf 1153058410315284712))) (node (node (node (lf 22541666230281) (lf 3293463) (lf 22541666230281) (lf 22541666230281)) (node (lf 56628540203047) (lf 138551887888456) (lf 56628540203047) (lf 56628540203047)) (lf 55530505183301) (lf 9003074085041038983332)) (node (node (lf 14161191059) (lf 3342661) (lf 14161191059) (lf 14161191059)) (lf 7449600047) (lf 14832771277) (lf 1941613)) (node (node (lf 18143619768329) (lf 3391859) (lf 18143619768329) (lf 18143619768329)) (lf 103915996881045) (lf 6107586579) (lf 958563)) (node (node (lf 8191210140627843072142) (lf 125354795368476) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 68723570745373) (lf 123709890863261) (lf 14020088513050675216444)))) (node (node (node (node (lf 1409392645) (lf 210014909087838) (lf 1409392645) (lf 1409392645)) (node (lf 87046200935750735069642768) (lf 105564391079976) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 35738356211759) (lf 123710025097375)) (node (node (lf 6198790635083801870468) (lf 3227943) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 57727649128485) (lf 131956697071716) (lf 57727649128485) (lf 57727649128485)) (lf 118210990497927) (lf 66527500755045)) (node (node (lf 99516339658901) (lf 3277145) (lf 99516339658901) (lf 99516339658901)) (lf 62125695672361) (lf 14027448519) (lf 139104127393965)) (node (node (lf 837756402579759250) (lf 3408255) (lf 837756402579759250) (lf 837756402579759250)) (lf 12282306713) (lf 9076798001593970114710) (lf 1859763))) (node (node (node (lf 1543577607) (lf 3162371) (lf 1543577607) (lf 1543577607)) (node (lf 123705863905425) (lf 131953475846196) (lf 123705863905425) (lf 123705863905425)) (lf 106115691372719) (lf 141302345490641)) (node (node (lf 25840603766799) (lf 3375413) (lf 25840603766799) (lf 25840603766799)) (lf 1532077) (lf 99135754491495030974873608) (lf 66528037642281)) (node (node (lf 47830836371463) (lf 3375461) (lf 47830836371463) (lf 47830836371463)) (lf 132504104607913) (lf 62127843418129) (lf 131407143362735)) (node (node (lf 103914654638235) (lf 126453501706256) (lf 103914654638235) (lf 103914654638235)) (lf 1116998272785121432) (lf 6376104027) (lf 1135043461982748852))) (node (node (node (lf 11208417415) (lf 3178761) (lf 11208417415) (lf 11208417415)) (node (lf 125906229469349) (lf 125357211287616) (lf 125906229469349) (lf 125906229469349)) (lf 1441187618913386528) (lf 107598678076773038304280644)) (node (node (lf 82209907429036952849055752) (lf 3277117) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12684992653) (lf 1794255) (lf 136905372803301)) (node (node (lf 118209782145171) (lf 3162479) (lf 118209782145171) (lf 118209782145171)) (lf 837769598330101906) (lf 132506252353741) (lf 141303419363505)) (node (node (lf 86441664369572614550798350) (lf 131951596797976) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 33539064504349) (lf 68725718605853) (lf 8389615675))) (node (node (node (lf 84122371432583) (lf 3490073) (lf 84122371432583) (lf 84122371432583)) (node (lf 10847144912193109417990) (lf 1884262) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 112713432342661) (lf 61029808136231)) (node (node (lf 12013756563) (lf 3342663) (lf 12013756563) (lf 12013756563)) (lf 12819243183) (lf 15906480325) (lf 68727060930637)) (node (node (lf 10268893333) (lf 3408249) (lf 10268893333) (lf 10268893333)) (lf 1396149973036711974) (lf 14698569875) (lf 1007667)) (node (node (lf 18144022470673) (lf 138548935098396) (lf 18144022470673) (lf 18144022470673)) (lf 139101174472891) (lf 1135028616763637916) (lf 139105067180221)))) (node (node (node (node (lf 9463472261) (lf 141304224751857) (lf 9463472261) (lf 9463472261)) (node (lf 123705863954589) (lf 123156577386536) (lf 123705863954589) (lf 123705863954589)) (lf 4362592303) (lf 1008928926708973726)) (node (node (lf 7379454317793767399556) (lf 3424553) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 10920940892388331913224) (lf 136354877866086) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 127007486173319) (lf 62129454243913)) (node (node (lf 810733704834072708) (lf 3178845) (lf 810733704834072708) (lf 810733704834072708)) (lf 62125695639569) (lf 14966972615) (lf 1957999)) (node (node (lf 1286173) (lf 3539327) (lf 1286173) (lf 1286173)) (lf 12953493657) (lf 8120885321) (lf 8389599349))) (node (node (node (lf 2617368583) (lf 3252619) (lf 2617368583) (lf 2617368583)) (node (lf 1351717) (lf 1490998) (lf 1351717) (lf 1351717)) (lf 105015642808479) (lf 1153045214564941984)) (node (node (lf 87420906365063) (lf 3506485) (lf 87420906365063) (lf 87420906365063)) (lf 4094042157) (lf 128107132035271) (lf 108807751488355205487591464)) (node (node (lf 84023517546408279781031942) (lf 3539301) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 8855301943827497320616) (lf 62128917192721) (lf 1974385)) (node (node (lf 121506572181645) (lf 85772107743256) (lf 121506572181645) (lf 121506572181645)) (lf 12819341499) (lf 14832853203) (lf 16577781975))) (node (node (node (lf 1122313) (lf 3244303) (lf 1122313) (lf 1122313)) (node (lf 810742502202318980) (lf 138551351017536) (lf 810742502202318980) (lf 810742502202318980)) (lf 12953559217) (lf 107598678076773038304034852)) (node (node (lf 7674638256168252850316) (lf 3440961) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3288719399) (lf 6241787981) (lf 136904835899561)) (node (node (lf 118209782145159) (lf 3342703) (lf 118209782145159) (lf 118209782145159)) (lf 11363716799950764785700) (lf 132505178546321) (lf 132506789224625)) (node (node (lf 122606352326807) (lf 92369446043676) (lf 122606352326807) (lf 122606352326807)) (lf 35738221977629) (lf 68725718491165) (lf 16980599003))) (node (node (node (lf 110511187370119) (lf 3277083) (lf 110511187370119) (lf 110511187370119)) (node (lf 100617059360903) (lf 123159664394326) (lf 100617059360903) (lf 100617059360903)) (lf 112163609419908) (lf 13208364209916567142438)) (node (node (lf 15944596496403) (lf 3244363) (lf 15944596496403) (lf 15944596496403)) (lf 11745419407) (lf 15906480269) (lf 68726792429613)) (node (node (lf 1269787) (lf 3506553) (lf 1269787) (lf 1269787)) (lf 12282388647) (lf 5839052823) (lf 2056437)) (node (node (lf 35736342749209) (lf 105563719991326) (lf 35736342749209) (lf 35736342749209)) (lf 139101174472885) (lf 6510338127) (lf 141304224522429))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2aa60fc841908a1 0x29ca555c5a514c1 0x32556ca710b36 0x206a557c0770106) (w 0x2ace2168ab18fa6 0x323bac7751035 0x24e255ac07f0116 0x2ade4b189399316)) (q (w 0x2026406877f1011 0x230a406c9951215 0x1804559490b932a 0x2aee4c589889573) (w 0x2af627c84f50391 0x19a633487810cdd 0xacc215826506ed 0x20fc44688ab04a2))) (q (q (w 0x1441b883d1072 0x2afe39088188cdf 0x206c560c77706f1 0x2b1630884d89587) (w 0xd0c1bc4ac78c2e 0x264a565c1391593 0x2b3e4c38acd932a 0x5060a081470019)) (q (w 0x163e2c7878b0b29 0x258a2cac6130922 0x1d143f58ad19576 0x2b56083836095a7) (w 0x2b5e52e83af142d 0x2b6642989931039 0x29e453e870714e9 0x1ebc3d98aa695b7)))) (q (q (q (w 0x2b7e3c3880295bb 0x10d621a843b0575 0x25d2570c6490cf1 0x29ea571c993132a) (w 0x2b6446d4ae5874e 0x2972573c44d15b3 0x283e5488a0f0452 0x2b5a574c98b11b9)) (q (w 0x261447e4aeb875a 0x2bac1d48a2695db 0x156c31d4a2795ae 0x214c4b6877a95af) (w 0x2bae3d587ce92db 0x236c42989931035 0x22ee4bd88ba95df 0x22da578c69d0e95))) (q (q (w 0x1c1c3324af39216 0x2bde370866495eb 0x1a3257cc853116d 0x24bc4964afb892a) (w 0x2bf657488b8925b 0x276257fc4950b25 0x289c4e189c90756 0x2c0e3e988169603)) (q (w 0x1642582c01106c5 0x1f4c40c4b078c2a 0x2c2e24b858e9613 0x1f4c586c41b1035) (w 0x2c4613e805c961f 0x1152589c99511b5 0x2c564c9885311b6 0x242c46d4b179032))))) (q (q (q (q (w 0x2c6e10c81e69633 0xdda435c86b0279 0x1152174c2ed05d2 0x230c1bb42ed8836) (w 0x2c7e2ad8644963b 0xd72590c34306c5 0x25821aec3650ee2 0x2c8e4a08365932a)) (q (w 0x1ddc40c4b258e96 0x2ca63838808964f 0x2202422c84510dd 0x1eac53d486f909e) (w 0x2cae56d88089103 0x2bc2596c7b3145d 0x24a44804b2f8e42 0x2cc615984d1115e))) (q (q (w 0x201a599c4970019 0x21244584b3587fe 0x1e0c2c948b18566 0x22e44c58976966f) (w 0x2cee3bc865c9673 0x2cf620487b3100d 0x27a459fc117145d 0x2d0e390881c9683)) (q (w 0x2d1626384ed0991 0x22e2438c84910e1 0x1c344044b479316 0x164a5a5c5f31693) (w 0x2c4c4c94b4d892e 0x2d3e58a881c9627 0x29425a8cafd08ad 0x164a5a9ca730472)))) (q (q (q (w 0x8645034b558f32 0x1bbc4044b57845e 0x2d6e4bd897896b3 0x2d7e3e38b5d91be) (w 0x18542c74b6188aa 0x2d964ca894096c7 0x1f6440d4b67926e 0x2dae383876096d3)) (q (w 0x19f25b6c7771035 0x1f7c2e74b6f96ce 0x2dce2f6863a96e3 0x264a457c8af0565) (w 0x2dd640c836586ca 0x1cf259ec5f11679 0x20c43b44b778a42 0x2dee27b876096f3))) (q (q (w 0x147c2de84f509b1 0x173a5bec6430c8a 0x20725bfc5770322 0x250433c4b818e3e) (w 0x2c5455f4b8390a6 0x2e1e0a08a02970b 0x50e0a681430019 0x26325c4cb1908a1)) (q (w 0x1fbc1b08b8b9176 0x1e9c08385dd07da 0x2e3e4bd898c971b 0xd745c8cb8b0fdd) (w 0xc745a8835c9727 0x106c2284b51848e 0x22e442588dd172b 0x1fba5cbc34306c2)))))) (q (q (q (q (q (w 0x17043cd4b998bba 0x2e7624a8a709737 0x5f25cfc5a714c2 0x1f4c3f74ba18122) (w 0xc2c0f984569747 0x2e9e3e987ec974b 0xae45d4c5c70fc9 0x1bbc3338a749757)) (q (w 0x2b3c3f64bad848e 0x79c0c48aae975f 0x279c50080e10296 0x242c4c34bb1935a) (w 0x214c4c98ab89767 0x18bc3f74bb591b6 0x265446d898708a2 0x1f4c20d83771186))) (q (q (w 0x2ede3d3862f87c2 0x27341d38a7d145e 0x1fbc5d983769773 0x28ba5d9c7d30836) (w 0x2ef64e68bbb874e 0x2ee61318bb90686 0x27164e2838f138d 0x27141cd83a71455)) (q (w 0x28ae1cd8a3e938b 0x2ee65dc8bbf939a 0x1f442f984f11015 0x279c5d8881b0ac6) (w 0x83c102862d079e 0x115422781f3042a 0x214c42688db1332 0xc741bb88c3118e)))) (q (q (q (w 0x98c3138a6b0836 0x1d3411f8bac8c5b 0x214c44d89610532 0x1ae418e83771186) (w 0x18b453c841b0a72 0xbd45178a3f0686 0xe9c14382ff05fa 0x1f2c14682630736)) (q (w 0x16c5dc89cd103e 0x2eb620d83768c5b 0x325d8c8531186 0x29425dcc115021e) (w 0x2f0e4e68bc1875a 0x2e74538849b0c5a 0x18b63408683173e 0x1a0e20d8b8906ed))) (q (q (w 0x26225cec3af1435 0x2f162288ae995d2 0x18b45e3cb9d1399 0x18bc528462d973e) (w 0xe6c51f862f8686 0x29f451789cd075a 0x1f3c3ce87ab0f5e 0x98c3dc8b9f0c5a)) (q (w 0x18bc53e462d8d02 0x2ef41d6879d0f56 0x273413187cf177e 0x2f264c5889c973f) (w 0x25ec46f4bcb9172 0x10845014bcd913e 0xeb43d3862e979f 0x98c53e8bbf177a))))) (q (q (q (q (w 0x18be316859d139a 0x36458d81b902f9 0x27a450181230122 0x83c1028585135e) (w 0x11543ba81f3042a 0x213c46d8999121e 0x231c4658853109a 0xbfc17e82f51186)) (q (w 0x286c1438377063a 0xebc20d85fd0686 0x29e45df8bbd0736 0x18bc411881f14a2) (w 0x120c53089cd173e 0x1a0402d82630f72 0x6e6316859d0b32 0x79c28f85c90c39))) (q (q (w 0x2ec446d461d83de 0x1f8c3cd462d85da 0x1a0642889908c5f 0x21362688aed12b1) (w 0x8fc14c484f8e5e 0x24364bd890c921f 0x2e7e102842108a9 0x1a0646686810fd9)) (q (w 0x231e4cc897b118d 0x26825d8c81b06ee 0x25cc41e4bd180e2 0x1c6a5e9c0051156) (w 0x2f56332866b05aa 0x227a5ebc4070575 0x2f664b2889f92f6 0xfec5eb4bdb8532)))) (q (q (q (w 0x2f761a1835e97af 0x2c725efc7730cb1 0x17ac2e74b1d90a6 0x1c4c3324be1831a) (w 0x2f963bc837697c7 0xaea5f3c34306ed 0x11021fec3fd0816 0x102e0f781e9078a)) (q (w 0x3ea220c849108d 0x44c0064847869e 0xf844e248498236 0xd443cd4be986e6) (w 0x2fb604384ca97d7 0x1ab45f7c2470531 0x2fce3e987ea97e3 0x1e6a5fac41b17cd))) (q (q (w 0xf3c2354bf78fbe 0x29143788a4888d7 0x2fee5e287ee97f3 0xd845fecafd08a1) (w 0x1da4167876097ff 0xa1a600c7610e3a 0x1fb2151c2f50546 0x1e9c22b8c0395d2)) (q (w 0x1be43f64c0587c2 0x23e649788f8980f 0x21e2604c7410fd9 0x20f4002487990a2) (w 0x1eb4332483d907e 0x302e0c581ea907f 0x30362fe86011409 0x18ba607c12306f9))))))) (q (q (q (q (q (q (w 0x1bbc3b24c118ae6 0x305627287ea9827 0x2332452c8511149 0x305e1bb88cd90a2) (w 0x230260cc2790575 0x2f4c159485190a2 0x22ae45582b29183 0x2a5a5e9c7730cad)) (q (w 0x23fc2684c1b8d66 0x10141fc82ba91ff 0x259e4b4896687f3 0x2fc260ec18d0b9d) (w 0x3dc1ab4c1f863a 0x30863bb8b0c81ef 0x199a611c0a50395 0x4a41be4c258e2a))) (q (q (w 0x30a65b68bac984f 0x20de41c88370009 0x228241cc42d184d 0x26245d148a192d2) (w 0x30b646e8c2b9096 0x63426c4c2f972a 0x30ce20c837c9863 0xdea487c90f0cd5)) (q (w 0x1dc45fd4c358686 0x30de3e986830836 0x30e612386b30535 0x214e42988c306f5) (w 0x1fba61dcb8917cd 0x22e44c483610eee 0x260c43d484b9096 0x22e61858c1290f7)))) (q (q (q (w 0x3ea609c33501bd 0x1f4c3f84c3d8312 0x30fe4ca889a8fe3 0x207c3b448c39186) (w 0x310e20c8be69883 0x1faa5fecbfd06bd 0xf243cd4c458de2 0xfac3f643cb8796)) (q (w 0x2eac3cd4c478df2 0x134457689249893 0x103e1e0840e924b 0x115a576c2ff0195) (w 0xd943a34c4b8636 0x2bcc1b04c4d902e 0x115458c837c989f 0x7ac2918c3098a3))) (q (q (w 0x18f2629cac703de 0x13dc3334c558c2a 0x316628b863c98af 0x115a62dc0230995) (w 0x206a62ec3e70412 0x196262fc6090842 0x318e1b18c618ef2 0x31963b484f10ec5)) (q (w 0xa72633c2ff0199 0x31ae35c8c6980e6 0x205a5bacb750e8d 0x60c5984c6d8e42) (w 0xd943a541838302 0x25ec4cc4c6f902e 0x1b14326868c98e3 0x184c2c64c738f72))))) (q (q (q (q (w 0x15cc307858c98eb 0x31e62ba859298ef 0x3263dc7c302ae 0x1bc4d64c7d82ae) (w 0x4ac50149ad80e6 0x31fe390867e8257 0x1cea4c4cbc91311 0x1cb45984bc98a42)) (q (w 0x2c8c33c4c818e56 0x19343444c838e8e 0x1d1c4bd8964990b 0x1c84378867b128a) (w 0x182455949658c92 0x322655b8746990f 0x1d1a645c7210cf1 0x1dcc33c4c8d8e42))) (q (q (w 0x17b42a88644991f 0x24ee4bd893a9923 0x20124c9caf91325 0x31c44a24af98dde) (w 0x31be3e98c6e98e3 0x251a1b7c36f0cd9 0x1854321494792d2 0x152c30986429927)) (q (w 0x325e2f78644992b 0x326630785e90c7d 0x29e24a0cc3f1281 0x326e5308c3f8dc6) (w 0x1fb205bc0b70305 0x25a449e4c9d8de2 0x25e65c78978927b 0x13125c7c18b0799)))) (q (q (q (w 0x11b432e4c9f88da 0x328e04b84c89943 0x329635d86a514d1 0x2012653c79f14f9) (w 0x1c8453b4ca98e0e 0x1443464cab94f2 0x32be2fc81ee995b 0x32c63f58ad10e99)) (q (w 0x1da2659c4f10c89 0x1265ac6d90ab6 0x1f4c65844418882 0x1b0c3df868c996f) (w 0x30c0f74cb98c9a 0x32f629586429977 0x19ea573c72115cd 0x12642644cbf8c92))) (q (q (w 0x18242108ae69983 0xc7418d89b895cf 0x33161e1879a9987 0x114c472c8e711c9) (w 0x14f43a64cc7933e 0x332e01481ca9993 0x1214666c6490cf9 0x268418f89d6999f)) (q (w 0x334e062852899a3 0x33564d7831f14f1 0x335e2ad86cd0991 0x207266cc5a114d9) (w 0x25ec4a24cdb98e2 0x1c2423a8664928b 0x33762fc863e92f7 0xfde20083f70575)))))) (q (q (q (q (q (w 0x1a4266fc64d0d0d 0xc7c52d4ce18e3e 0x317a672c9ab19c7 0x331e21087d3198e) (w 0x2ac2444c8e71111 0x126466b4baf975e 0x33a63e98c5e99cf 0x33ae55083e713e1)) (q (w 0x2c52676c8e508a9 0x29aa58acce90842 0x19b2677c6bb0d6e 0x982678c8030f1e) (w 0x319a679c02905a6 0x14c5764c6780a6 0x3de1e480f695db 0x30921e4c7a31641))) (q (q (w 0x1a646674b218f62 0x309609c8c328d33 0x2caa619c7b119e1 0x87c6294b2b8fce) (w 0x259634a896498a7 0x12421c8430009 0x2104002483b9076 0x12642a8048800b)) (q (w 0xaca420c8a70565 0x22b415948559152 0xbce45982f28567 0xef2453c8cf0779) (w 0x234c1de48a991a2 0x22b647d84d0877b 0x1342459c8fd09a1 0x240c26848cf9202)))) (q (q (q (w 0x2346483857089a3 0x16ea2b8c9090ae1 0x24c432545bb923a 0x23ee49a864a91a7) (w 0x1dea325c9330c95 0x25c43bd48fd92de 0x220e4ca88828ef7 0x22a2453c995114d)) (q (w 0x262c47e48a99316 0x21864b4886091fb 0x218a179c96905e5 0x24bc43b4863925e) (w 0x221e497888690ef 0x122432c8e710c9 0x239c1de404991ce 0x239e4c18956877b))) (q (q (w 0x22b2420c9831081 0x261444748ad9306 0x20ee4c2883a911f 0x22ca42ac98510a9) (w 0x25cc43448b3930a 0x22464b9889090d3 0x23aa44bc973112d 0x25cc47948eb92e6)) (q (w 0x24064b9891491e7 0x234a468c97311a1 0x25744a748d392e6 0x164ae80049207) (w 0x2162159c95d0565 0x24a442d48599252 0x222e494888a90b7 0x23d2476c92911d9))))) (q (q (q (q (w 0x24a448248f59252 0x241e4948918920b 0x210a484c9291241 0x24a446748439252) (w 0x24561238c62919f 0x113248ccb5f08ad 0x247620c8acb1632 0xd7a490c2470cbd)) (q (w 0x2d82494c2471676 0x1fc673492f8842 0xf7c1f089f69263 0x1aec3588a669267) (w 0xd1c1a288c0926b 0xd741b08245129f 0x2d1c49c892892af 0x11e426549298f52))) (q (q (w 0xd7a4aec6d90ab6 0x2634428893b18c2 0x1ab437887ed1322 0xde24b4c7a7048e) (w 0x32724b7c4190272 0x1f0434649718f4a 0x267c466837892e7 0xd0c2168c871307)) (q (w 0x155c3b049858272 0xb64403498b8e12 0x10b456549958e32 0x1f1c59c836093ef) (w 0x2d742284b398686 0x31861ef89189677 0x108459dcb3b0f8d 0xc843788cc898c7)))) (q (q (q (w 0x156c37384c8990f 0x33262cf8a60993b 0x2d82667c7a114e9 0x2d7c5544b618642) (w 0x1aa435a8a6696bf 0x29d43578a6099cf 0x29d43548a788d5f 0x1a5c3548a9c99e3)) (q (w 0xf841f389e099eb 0x26564ca880299ef 0x33e63cf87a11535 0x195a67dc54b0c75) (w 0x2dc0ec4cfd88da 0x2de0ec80b903aa 0x1d3205cc3df1239 0x24f432c491d97b2))) (q (q (w 0x25a41af8773117a 0x1bc412387a90d5a 0x2ac2aa80e297b3 0x25a43bb8bd899ff) (w 0x2f6638f881892d3 0x11ca680c30701b1 0x9b44604d0391d2 0x49441e4d0584ce)) (q (w 0x1c84135867a9a0f 0x342e53b8d098c92 0x1342686c5fb16d1 0x202a687c52d0a66) (w 0x2ac1b887190f26 0x1ecc0e58cf30152 0x344e3c885929a23 0x2b0a68ac26b197d)))))))) (q (q (q (q (q (q (q (w 0x115a68bc42d0252 0x16a453d4d19863a 0x18642b98be09a37 0x21e44b54be18fbe) (w 0x15d40aa80fa9a3b 0x347e0898189069e 0x348646789530e09 0x494691c34b06f1)) (q (w 0x1adc3568a989a4b 0x34a63f088069a4f 0xfd446bc2b311ad 0x1f442fc881a87eb) (w 0x9ac33e4d2b8b22 0x2072697c6491a5b 0x2b0a698c42d0c02 0x16342c985f90246))) (q (q (w 0x34d630c84d89a67 0x3fc4214d378c36 0x1c845928d089a73 0x34ee3248c8a964b) (w 0x34f62418495153e 0xdea69fc77706ed 0x21c0714d4184d2 0x109c40d4d43814a)) (q (w 0x341e0968d069a8b 0x351e4f3849513e1 0x2c2a6a4c12906f1 0x1bc432b4b0b82b6) (w 0x35363e989709a97 0xfc26a7ca7d14ea 0x56c5a643f191aa 0x2d3630d858e91ab)))) (q (q (q (w 0x2fca6a8c7d70fdd 0xa726a9c7a50de2 0x56c0064d5584ca 0x57c63e4d5782aa) (w 0xb8417288189ab3 0x22b44a887029ab7 0x35761098a5092a3 0xb8416f8d3f1ab5)) (q (w 0x22d642088b49abf 0x12542c64325864a 0xb043814d618f7e 0x11cc22088ee9ac7) (w 0x19f26b2c01b11df 0xb841bb4d678ef2 0x116022867c9ad3 0x35ae17282df197d))) (q (q (w 0x1126b6c93d12f9 0x137423940458086 0x35c632486569adf 0x197a6b9c18703ad) (w 0x201a6bac4e309ce 0x1ecc1ff83710f26 0x35e645889549aef 0x1f6c40d4d639ac6)) (q (w 0x1a1a6bec4151af7 0xafc3f64d7f892a 0x10542284d818dfe 0x2f4e5e987ec9b07) (w 0x35ca6c2c0310019 0x6414d42e385c6 0x924035829e9ae7 0x36263d98a7c9b0f))))) (q (q (q (q (w 0x163a6c5c15d070d 0x48c6c6c4830bf2 0x107620e84549b1f 0x19726c8c7db1031) (w 0x153c06f4d938c8e 0x254c3804d95818a 0x257c3974d97919e 0x360e1ea8d8292bf)) (q (w 0x36661868315115d 0x366e39982810d11 0x367622a8bcd0539 0x1f0c24b815f0b25) (w 0x368647284509b3f 0x1142577caef08a1 0x17ac26c4da391be 0x1f844054da58be6))) (q (q (w 0x36a666d8d149b4f 0x242c5668c2106f1 0x36ae22a88db1843 0x1fca6d6c9410539) (w 0xa6a3f9c6590ee6 0x143c33e4daf84d6 0x9ac324869b1a2a 0x36ce24a84c89b63)) (q (w 0x36d609184830b1d 0x13626dbc6cd1b65 0x2ae26dcc5470aa6 0x2e8a6ddc839118e) (w 0x1f844024bc5978a 0x1c7c1858c409b7b 0x36fe466894a9883 0x2fee2ee83e717f5)))) (q (q (q (w 0x233a601cc0308a1 0x23fa6e0c5ff0bf6 0x196a6e1c5ff0bf6 0x2c7444d465b8ede) (w 0x11365e6844c963b 0x30a64858acd1851 0x371640f84091695 0x19241358dad0cf9)) (q (w 0x21dc0ba4dad8d36 0x37262d38a609b8f 0xaea60dc6b91835 0x1a326e5c3330656) (w 0x195a6e6c5970f2a 0x124426c4dcf9272 0x1f4c20d8bfa9ba3 0x33cc0e04bfb8f4a))) (q (q (w 0xcb406f4cf386e2 0x150c48288ae9ba7 0xd2437e86ff0a16 0xde40ec87eb0c62) (w 0x23344448abb125a 0x9944cf8997133a 0x1e943e98dbb1566 0x142e21681290c02)) (q (w 0x191c3f4829319f9 0x1a3422884550986 0x239449c8a51092a 0x9ac4cf899714ee) (w 0x36ec559850b04c6 0x10b430084a90f4a 0x26ba285c73f14fa 0x28fc53a850b0abe)))))) (q (q (q (q (q (w 0x1f341c787bb103e 0x142e68d8dc91406 0x180453c831d1b55 0x28fc528842d0252) (w 0x280c1c7850b0a87 0x242c1bc450b9a36 0x18046104cfd91b6 0x11dc2654dab8832)) (q (w 0x115a6ebc5551bab 0x12542c74dd995d2 0x124430d858c9bb7 0x377e03d84c89bbb) (w 0x136424885490991 0x46c68885f31bc3 0x131a688c409010e 0x28fa6f1cb450902))) (q (q (w 0x379e68d8de5871e 0x164c6f4c1550019 0x106c6104deb8f76 0x157c04384c89843) (w 0x1a1c18082869bdb 0x37b44d74def8d1a 0xfe40e04ded801a 0x86c6a1818d065a)) (q (w 0xac2af89e909b2 0x21c2658477005e 0x124400689af0abe 0x347c4f44d439bda) (w 0x189c41a8d431bdb 0x86c5f08d109a87 0x1632688c9e9135e 0x37c63ca84d90c32)))) (q (q (q (w 0x326ebc0871bad 0x207c6f6828d1a22 0x2d12688c7cd1a86 0x350e4d784d900f6) (w 0x37b603d855f0991 0x163c2b9861b1a85 0x1eec24b815b11aa 0x37ae2ba8dea9a87)) (q (w 0x29d45288bfb14f9 0x37ac0064bfb903e 0xc743568b249bd7 0x29d45288a7914ee) (w 0x15246f88def164b 0x21c6eb84c90a56 0x37ae3dd8deb051a 0x106c35687211b51))) (q (q (w 0x29d45288a7914ee 0x1254592862b1b53 0x34445fd89af1bd6 0x37242858de71a86) (w 0x142e68d87cd071e 0x18ae2648b450acd 0x18ae31585190991 0x130a5fdc0971bc5)) (q (w 0x151c688c4c9004a 0x164c2c785730c42 0x350e5fd800902c2 0x1bc18d8dad14ed) (w 0x29641358dba9bd7 0x12546f589ff14be 0x12042614a5f8906 0x188426985471bd7))))) (q (q (q (q (w 0x1342c9858f0ae6 0x297c6a180071bc6 0x189c0b3881f14ea 0x297e06787bb051a) (w 0x379c52f85431405 0x346c3e6838f1b92 0x1a6c6ce45438a16 0x297e53b841b04d6)) (q (w 0x16326a1c57309b1 0x154c69b84d90ae6 0x59c5fd8d110a8e 0x29d269bc0cf051a) (w 0x9ac5504a5f94be 0x236c5668c291562 0x294418d841b08aa 0x1e5402785f90d1a))) (q (q (w 0x56c46a8de30b1e 0x297a614cd37000e 0x1254528806f0636 0x30a63dd881f1852) (w 0x34ca671c31b19c5 0x1e5446d890b159a 0x2c9420d8def08aa 0x2fec688852b051a)) (q (w 0x36a2592c28d02ce 0x1e5402785f90d1a 0x56c46a8de30b1e 0x338c0678b25000e) (w 0x2c9424a8a5e964b 0x379c6148ce314a2 0x1f34285806f0a86 0x346c6e487bb071e)))) (q (q (q (w 0x10843008b4e8a17 0x297e1358c508a87 0x163a592c26b1b39 0x15542624bfb981e) (w 0x2e12614c08708ee 0xf3c57c4b858fa6 0x142c61f87ce95f3 0x346c3d787bb1b92)) (q (w 0x2d946858a74987f 0xc7420d845511b6 0x1b446f38693187e 0x1eec6e4850b0f9e) (w 0x142e5288d1b0f5e 0x1d1a61fc5c10fc9 0x259c32c8cbf051e 0x125c0af858e99c7))) (q (q (w 0x34ce2ba800c9a17 0x142e68d83a10a15 0x346c28583a11ab9 0x34de05581ca8a17) (w 0x357619680c301bd 0x2d3a6d4c5a714c5 0x142c5384de78842 0x37c628d873a8a17)) (q (w 0x115220ec3110839 0x1bf432b4df39ad6 0x12326fac7a508de 0x9c41bd4df7808e) (w 0x22ac4218d071bf3 0x141433c4dfb915e 0x7c06f45058a12 0xf843f64dfd81c2))))))) (q (q (q (q (q (q (w 0x147c2c584a29bff 0x15143214e0180b2 0x2b4a702c6171c07 0x32a703c7210fa6) (w 0xc0e0f581e90606 0x3132704c4d70c22 0x1112626c7210fa6 0x2d2221c4430572)) (q (w 0xb3401384fd037e 0x129a0dfc0db01c2 0x1f4c5ba44458a3e 0x125463d44fd8de2) (w 0x382e412880296eb 0x1d2a706c7071005 0x1442524e0f92ce 0x384e0a58b069c23))) (q (q (w 0x19a2656c04f1959 0x1c243b54e158e12 0x3386670881c9c2f 0xa2270cc1510b21) (w 0x1a1602d83010d0a 0x2d0a70dc07f0019 0x7ba70ec4210c02 0x96c33340cb8196)) (q (w 0x6e43444e1f8e16 0x19343334e218d0e 0x1b14326883e9c47 0x1b143268e209c4b) (w 0x38a65118e278f72 0x352e32487a51a95 0x1d12715c4950985 0x1c84636836586ca)))) (q (q (q (w 0x38be17a82889c5b 0x2062718c55b0ed5 0x1a5432c4e3398e2 0x7840e14e358c92) (w 0x11a431e41df83be 0x38de30985450c76 0x25d271cc55b0c85 0x19343cd4e3b9216)) (q (w 0x106c1bc4e3d8f5a 0x39061f089689c7f 0x2062721c82f0c7d 0x83c5ca4c099812) (w 0x35b432b4b9587be 0x124c3434d6d8f8e 0x31663098c589c8b 0xeca723c7bf1afd))) (q (q (w 0x25da724c17d012a 0x7ba615c7c71856 0x39363218e4b8a3a 0x164a727c54d0c85) (w 0x1efc57f4e518f7e 0x394e24a84c695ff 0x1c346f5cd111bd5 0x5f272ace310ab6)) (q (w 0x395e08a81cb003e 0x24fa59ec8211679 0x147c2c94e5990a2 0x8845d04e5b8b22) (w 0x397e30b8e4e9cbb 0x2b2a730c3431a91 0x1ee43e74e63919a 0xa7a733c6d11ccb))))) (q (q (q (q (w 0x26445d14e69913a 0x39b667e84509cd7 0x2d12737c31b08a9 0x1f3a738c4950da2) (w 0x3992739c7b90d96 0x7cc65e4e758d8a 0x39de2168e60997b 0x39e62c680590b21)) (q (w 0x56c73dc49d0b1d 0x106410284549cfb 0xa0c292873a9cff 0x350a740c68d0d0e) (w 0x2d142c9858f0a32 0x13c02b87bb0992 0x1eec41587ce9a87 0x163c3c18e811d07))) (q (q (w 0x128434680570b26 0x1c1c3334e818f76 0x3a1e117863e9d0b 0x2ade32b8ab70e89) (w 0x1e043d68cad1bc5 0x1c36884990f9e 0x87c31f4e898f72 0x3a362fc863a9d17)) (q (w 0x252c747c8cd1759 0x3a4e2fe8b0e9d23 0x3a561a187a706c1 0x5f274bc3df06c1) (w 0x125c5a24e9988d2 0x3a7624c84c69d37 0x39e2706c7b11c19 0x202274fc7870f22)))) (q (q (q (w 0x1db43e34cb39966 0x18fa750c41b157e 0x1142751c8290472 0x18545854ea58412) (w 0x3aa61a183609d4f 0x47a755c5570c79 0x18f2756c17d073e 0x7fc2284eaf8aa2)) (q (w 0x3ace4ba87c69d63 0x39ea6dec7071b79 0x3ad63098e7b829e 0x1c6a75bc08b12b9) (w 0x19343354eb985b6 0x3af630b863c9d77 0x2cd275fc60f16e1 0x1ec46544b359052))) (q (q (w 0x3b0620d844e9953 0x1312761cb4706c1 0x12543474ec58116 0xf946034ec78f7e) (w 0x3b261a18e3e980f 0x1a5469d4ecb825e 0xc8429e874a9a77 0x3b3e18e874a9d9b)) (q (w 0x1a32768c57515fd 0x12543dd8def1a86 0x3b4e3268d438da2 0x389a76ac4091651) (w 0x124c2644bd997b2 0x1fc28c84c49daf 0x5f276cc14f0b1e 0x12942c64edb80fe)))))) (q (q (q (q (q (w 0x3b7e20883869dbb 0x24ba770c2630539 0x15cc2c84ee38402 0x3b9e17d873c9dcb) (w 0x1d32774c55b0995 0x2ca2775c80b0dde 0x1f0c1c34eed904a 0x3bc62de86209ddf)) (q (w 0x1882779c3df18c5 0x17e431e4ef589aa 0x3be644b82769def 0x3ea77dc2d304bd) (w 0x114277ec5770322 0x13dc2404eff87c2 0x32780c4c31a22 0x34ca088c1110232))) (q (q (w 0x1efc2c785910942 0x128405f8b109e07 0x3c1617d873a9623 0x132c2908051094d) (w 0x16dc2684f078986 0x1f045f54f0989ce 0x10942158b3097d7 0x3c36018825e9e17)) (q (w 0x19e433e82eb04e5 0x334e2a48cd29e1f 0x2022788c77106f1 0x369a789c403104e) (w 0x3afa6d3c2bb07fa 0x66a75fc5e70ae6 0x154426c4f15878a 0x202a78cc5451e2f)))) (q (q (q (w 0x1e543c1879106de 0x1a8c35a8a9c86df 0xb641df82ba9e37 0xd5a78ec8071006) (w 0x3c22076c0ed06ce 0xd843f680190882 0xd821b3c35f0fde 0x3c540f4494f929e)) (q (w 0x1f4c1f68b989e13 0x3c7e1f587ee9733 0x942790c1510b1d 0x210c448813b1a82) (w 0x28a791c8af1156 0x250433d44eb89d6 0xf9c0fc8b3a9e4b 0x22844be87c69e4f))) (q (q (w 0x3cae0fc84509e53 0x382642c2811909 0xa6a796c561046e 0x242c7594f2f80de) (w 0x3cc612d8b209d67 0x35fa03cc0791621 0x336c33d4b118c9a 0x35fe463881899b7)) (q (w 0x13dc23f4f338836 0x3cde3c885909e6b 0x128a79cc5f918d9 0x214c44d4f3b8a42) (w 0x3cfe35b87c69e7b 0x2d627a0c4f10cc9 0xb6c38c4b59879e 0x17c44034f4389fe))))) (q (q (q (q (w 0x3d1e428894a9e8b 0x11427a4c5190c89 0x1f046424f4b8842 0x38c45d28644990b) (w 0x3d360a28ed0974b 0x1d8c3b5851b0e79 0x3d3e2b08c928ec7 0x1daa7a8c03108fd)) (q (w 0x32ca7a9c70d0aae 0x15843214cb38bda 0x31c46364f55846e 0x214e42988b69eaf) (w 0x333275cc4ff1d71 0x1a5c65f4ccd8d2e 0x38863dc8e209eb3 0x36f2583c7bb160d))) (q (q (w 0x1ee471e4dbd8f62 0x2cd63d98b349c7b 0x342203cc15b00f1 0x1ea44904d098d42) (w 0x2e60fc80b89243 0x3602643c6ab190d 0x80420e4d818f4a 0x2e663d38b98883b)) (q (w 0x3a822a1c2050a85 0x1e8c6304ea18d3a 0x24563d4891498c3 0x39525e9c7a517a5) (w 0x1c04f4e55904a 0x24090409d813a 0x135c311409f823a 0x1e24347411d8c3e)))) (q (q (q (w 0x1a6c68a41218d16 0x188e3d18b388c3f 0x1a2e263802f1bc5 0x1a3e35286b11529) (w 0x197259cc0eb18f1 0x31e632482470f52 0x3b52082c1051a71 0x2f444e54d158be2)) (q (w 0x3d0c0e549ad935a 0x230269cc80917a3 0xb841dc80e7008a 0xdec14c836306be) (w 0x2334452885117ce 0xd7a460c26b0686 0x21444608299057e 0x23061358343114a))) (q (q (w 0x35ac1778b1d0531 0x2c7630f826b0d36 0x6c02280e71085 0x242c1b1865d06f6) (w 0x227444d8b471272 0x91c32483430f52 0x23026b5c26b0d36 0x23061a18851160a)) (q (w 0x12ac582c4e508e5 0x24fc32e8659002a 0x23b46b5829b1182 0x1a6c33e87a9115e) (w 0xd0c58e864904d6 0x15bc3bd4b1d848e 0x23ac239456f8fba 0x1f76272877b91fe))))))))) (q (q (q (q (q (q (q (q (w 0x2c743ee856f11dd 0x196425584e50582 0x1ea4460893f0cba 0xa6c01d82991b62) (w 0x1924135869b0cfa 0x12ae47d896c8077 0x2baa2b7c24d06c5 0x13dc40447dd903e)) (q (w 0x2bae2ce8a5291df 0x19726b5c4f51ea1 0x36c63d483631cb2 0x3b561dc83bb06ed) (w 0xb845f2cbe50cf5 0x101c40442e185ca 0x1c08f44078e1e 0x36fc1bd4f438016))) (q (q (w 0xd2c1bd4f5b8d32 0x2f7c4b84f5d8266 0x269410689dc97bf 0x7ec10189a2841b) (w 0xd0c5db41fb841a 0x8367a4863e8407 0x19025dbc5f11015 0x1d2a7a4c5570bde)) (q (w 0x24527afc2df05d6 0x25dc4288f619272 0x16e42b84f639302 0xd0c67e844e8ae3) (w 0x10c09e4cfd8836 0x163a7b2c37906ee 0x163a7b3c05700b6 0x1f1a7b4c04d00a2)))) (q (q (q (w 0x5547814f6b95c6 0x2cc27b6c0090c2a 0x197432c84e50dea 0x1efc24a8c7689cb) (w 0x1f6430188169edf 0x180c3038b309ee3 0x2644472844e9ee7 0x15642a684d89eeb)) (q (w 0x265438a88029eef 0x1f763dd87dc9ef3 0x2c1a758c4211d61 0x176c3184f7b82ba) (w 0x29f440f8a789efb 0x2db41028bfe9eff 0x1084300881b0eda 0x210c44c82749f03))) (q (q (w 0x4d417586731f07 0x18046108bf501ce 0xe5c4e64f859216 0x29ec3e38f85147e) (w 0x180440d876d103a 0x2d6c46d8019051a 0x10847c0845111be 0x11027c2cd1b040a)) (q (w 0x40c0ea81d7007a 0xd7a7c3c10b034e 0x206c3b68f851176 0x368c210860116da) (w 0x2c4245dc421040a 0x29dc5568a750f82 0x2f9c51f86271556 0x1f1c34986a50522))))) (q (q (q (q (w 0x1b1c5884291848e 0x286c1488a7a9623 0x206c3b6881d0e3e 0x236c48584210c02) (w 0x2d1c1af88df16b6 0x81445d845111ba 0x180440d876d16da 0xe6451f42918842)) (q (w 0x9046d1ca1b1177 0x61c178887f0566 0x5b473081d503b2 0x18042108101020e) (w 0xebc4e6487f840a 0x16c429d8f7c9f0b 0x23fc48d80bb030e 0x20f4220885f10fa))) (q (q (w 0x1b0448189168a77 0x240447f491b8b62 0x3df629c85330b62 0x3e261cc83af138d) (w 0x38a67c48e291441 0x3a607380e903a9 0x4340c3887b10cd 0x21041208bc6830f)) (q (w 0x764178881b0fb6 0x1804210881d040a 0x92c1208e2890f7 0x12b401f81830cfa) (w 0x16c429d84b30a5e 0x145417887c50e3e 0x23fc29a80ba807f 0x1614020883d10be)))) (q (q (q (w 0x18c443d8911007e 0xbc428a8187034e 0x1dd46d581d503b2 0x2d9440680190ee6) (w 0x242c43f820501d2 0x1f6c40e8d0d1106 0xfe21086011036 0x92c12086c11e1d)) (q (w 0x1064ad88ab0e5e 0x2ee12886bd0539 0x195a0ecc94d111a 0x764178c2470d7e) (w 0xac439682e505d6 0x138429a80750082 0x14246b78d0f11fe 0x1064a688e910ae))) (q (q (w 0x23fc0ecc51503ad 0x10431885db034e 0x20f442184411132 0x25bc2cc857f026e) (w 0x1db4686881d16da 0x43440d87db0ee6 0x180410280e910ce 0x1342020c0190842)) (q (w 0x176c0d38f8703b2 0x367432b8e2883b3 0x1cbc15882e512a2 0x256409a80450086) (w 0x12d447f88b3107a 0x3df4259852f095e 0x16c40ec86310a12 0x219c488810d0082)))))) (q (q (q (q (q (w 0x1f143b9876d0e3e 0x206c3ed887f0032 0x3a440e8ab11a1a 0x1062108601040a) (w 0x1cb417282f10175 0x246c02240bb8562 0x22ac397824b0482 0x240444789030176)) (q (w 0x13742d88913122e 0x3df445684e10a5e 0x61c0d386310a12 0x10c01b803d03ae) (w 0x1044738837026e 0x1f143b9876d007e 0x8140748b650032 0x3434441890b10fe))) (q (q (w 0x180440d87db103a 0x24e444f892d0842 0x236c46e88df11c6 0x3e04210820508a2) (w 0x2db41028bfd0522 0x1084300881b0eda 0xfe243867c807b 0x193413d86c90d11)) (q (w 0x2ee6d0899e8083 0xf61028421007a 0x3a616a82c90ec9 0x4de12888431125) (w 0x20f4457887d05c5 0x225c13941879086 0x181c40e41d79156 0xa4629c874a83b3)))) (q (q (q (w 0x1d82171c5fd1039 0x1342178c70d0aa6 0x1de433d44ad8882 0x2334257cb6506f6) (w 0x10ac6bf8be68967 0x164225ac26f0e5a 0x14562ba87c302ae 0x7760e481dd0395)) (q (w 0xd8a297c4f511dd 0x16ac53d4535848e 0x16c608389e88a77 0x66a35ec2390c89) (w 0x5f235fc0f90b96 0x1782360c14f1ed2 0x163a2f0c8ad123e 0x4da406cf03094a))) (q (q (w 0x4de1af83610032 0x205c42bc5070e89 0x259c4ba8acd0e4e 0xae4206485f92fa) (w 0xb94397487b856a 0x13ec278863c8e5f 0x2ce16d80b290fb 0x10641bc8b191551)) (q (w 0x220e6648a7090ff 0x223e1a1812f06f1 0xa7a020c7c10081 0x230c14e4899848e) (w 0x9ac5f348ad97ce 0x239e1358c2691c7 0x2b34477c7d3157d 0x240e3028c809203))))) (q (q (q (q (w 0xa7a488c8191562 0x1be459849179e52 0x247e135829c9237 0xd7c21282c71639) (w 0x242c5a3834311c6 0x24e432c889b16ca 0x1a6c3248247113a 0xd7a4a8c299129b)) (q (w 0xd0c14f89599796 0x199a4adc7a9048e 0x3c343324c27847e 0x15b447e4da18cce) (w 0x36ae2fb863e8adb 0x24ba714c057050d 0x1e7c7b54f0d83f2 0x2ee40be4f299562))) (q (q (w 0x7fc4974f7d8456 0x3e1e1858ec09f03 0x23345668b6d06ed 0x11527c5c98112ea) (w 0xdf27c6c42103fe 0xb1c32c4f8f8b06 0xf744584f918586 0x2bf42274f9387a2)) (q (w 0x91c3d489509f2b 0x13224a8c69b04d6 0x39e476e4f978122 0x9ac6b38bac9dbb) (w 0x25d45b28981119a 0xd2c41d886a9acf 0x3e66109845490d7 0x2ec27cdc7a10f8d)))) (q (q (q (w 0x3e2c3e387710eda 0x3e7e039829e9f3b 0x359c7c588cd1f1d 0x3e3e135841b1302) (w 0x115a7d0c7251661 0x250465f4fa386b6 0x2d9c58e4fa597de 0xfac1ec82471c6a)) (q (w 0x2c763d386f112d2 0x2cc25b3cb89111d 0x9ac1014b8985ce 0xde407381369f4f) (w 0x9c41a188e306c2 0xf845fa8c0712e2 0x214446687d30f4e 0x23bc4cb8abb133e))) (q (q (w 0x174c6404fa98836 0x2d9449d8ce29f57 0x19244c3898d131e 0x1d1c2248abe931f) (w 0x2aec4b0899b12e2 0x1bc44a18b65128e 0x2cc2671c7d30e42 0xd7a7d6c6f50de6)) (q (w 0x2c927d7c2470f52 0x231c4774b258836 0x3dd67ba89709f63 0x3ece4778b13089d) (w 0x22aa7dac0550949 0xd141af4fb79a0e 0x17fc39588169f73 0x3ef608484729f77))))))) (q (q (q (q (q (q (w 0x3efe1218315053d 0x9b6136848b1999 0x1d2a7e0c4151b21 0x18f2283c5070e4e) (w 0x9a441e4fc38aba 0x1ec44054fc59156 0x3f2618e844e9f8f 0x3f2e3ea85b70fd5)) (q (w 0x3f363eb83d90fd9 0x2cc27e7c7291155 0x1f4c6364fd1857e 0x3f5618c844e9fa7) (w 0x84c77f4fd787ca 0x3f6642a88949dff 0x1bdc3f584df0e89 0x25f44b389771576))) (q (q (w 0x3f667ec82749fb7 0x10544574fdd8e52 0x323c55f4fdf883e 0x3f8e190892e9fc3) (w 0x113a7eecfdd1039 0x1e0c2c84fe58636 0x3fa6131867e9fcf 0x2d827f5c26306f9)) (q (w 0xc6c6304fed8416 0x3fc63b9867a9fdf 0x31827f9c72118da 0x4ec41e4ff5841e) (w 0xb9c177867a9fef 0x2f9c147835e85df 0x23944668851089e 0x3d94002886c9ff3)))) (q (q (q (w 0x3ff613488429ff7 0x91c32488c10535 0x30f61a98c3c9183 0x199a7ffc2151cdd) (w 0x90c45750018f62 0x8445b05003919e 0x14342878b02a00b 0x402637f87eca00f)) (q (w 0x205a805c06f053d 0x3452806c80b0fa2 0x1f5c3f64d15904a 0x404620d8818a01f) (w 0x404e12383df06b9 0xd721f9c8d707e5 0x402246bc3dd0496 0x209458f500987ca))) (q (q (w 0x405e1478cbea02b 0x4066366855b0985 0x406e38386d90ed5 0x22aa5c0cb810241) (w 0xa143464ef99df2 0x10cc21b82baa03b 0x35ce0088d72a03f 0x40860088019053d)) (q (w 0x408e11282371349 0x409612083dd06b9 0x13426a2c7db1a89 0x207440d850f0fb2) (w 0x409e160829e8a1f 0x35ea814c7291039 0x9043374d7b884a 0x25b2337c2470686))))) (q (q (q (q (w 0x8bc58f464b8c96 0xc5c18788aaa057 0x2a2c2f889ee861f 0x29942f889e6a05b) (w 0x3ee61ec8fb8a05f 0x2772815c5f12055 0xa477d5031844a 0x9041f4835c8053)) (q (w 0x40ce135867e9df7 0x192e40787210c95 0x203e52188251491 0x348a81ac6c30cc9) (w 0x1c5412f4d238266 0x6bc0d48450a06f 0x40d63269034835f 0xfc281cc31d0e99))) (q (q (w 0x8644fe43f19082 0x1b9c774503b871a 0x1c2c333503d812a 0x196281fc6db04a6) (w 0x29401950418c92 0x1fd61f087f4a087 0x22ba75dc6c91d75 0x277a822c3d107ba)) (q (w 0x25464e504787ce 0x1976324865ca093 0x202c05480ab0e31 0x40c44f6504b8396) (w 0x1b9c7184b5796ae 0x4136378865ea063 0xaea827c0f10389 0x1b9c15783290662)))) (q (q (q (w 0x10fc21e82baa0a3 0x414e1688808887b 0x41562ad86e70ed1 0x415e1ee824b06bd) (w 0x416611782371345 0x3282dc32118c1 0x20620acc15302b2 0xb141af505d8e52)) (q (w 0x20643a0844ea0bf 0xf843f68c471fbe 0x1cbc22750618fa6 0x152c320472f9032) (w 0x302c15d4641904a 0x356c2274c0b887a 0x41963948746a0c7 0xca833cbc90d11))) (q (q (w 0x1312834c6691d72 0x19fa835c55108ee 0x19fe39088ef18e2 0x210a7a2c8211e89) (w 0x94c590506d801e 0x2b46568897084a7 0x7ba837c7330d11 0x136217ec2ff05fa)) (q (w 0x158432250718ab2 0x382283ac82520e7 0x1cd43b34e09832a 0x41e64128e0ca0ef) (w 0x199a647c721191d 0xaea83dc7070db6 0x13d423f507d8e2a 0x1b5424c868aa0ff)))))) (q (q (q (q (q (w 0x420e472896aa103 0x3cd2842cd5b20c9 0x3cd63358667005e 0x136248dc6f71235) (w 0x42262f490878bde 0x1392845d08308a9 0xbac40c44e58ee6 0x1d342848746a11b)) (q (w 0x423e23f8bd48a13 0x19a2745c5f11d15 0x17d2848c70908ea 0x5fc0ea45f58b7a) (w 0xaec60c906ea127 0x42563c787e11833 0x425e2f385ed09b1 0x4192831c41f20c5))) (q (q (w 0x62400650658626 0x1df43c4866aa133 0x42767198cbea137 0x2cc284fc2cf0e35) (w 0x35e438050a18e4e 0x428e44588ae9af3 0x156c8248b7d2079 0x429621f8386a093)) (q (w 0x38c2853c5530ed5 0x122425650a99e02 0x14fc3a5448b8916 0x8541908454895b) (w 0xc461888b4ea157 0xfca856c4211685 0x233476450af8586 0x41ec7a98480a163)))) (q (q (q (w 0x344426182a90556 0xea83dc55b193a 0x91433750b396ca 0x1494293840a8cdf) (w 0x2294859440b8e6e 0x91c32c893f126e 0x37ba49bc3430c92 0x8d469c4f3b9e76)) (q (w 0x42ce77d89569a73 0x42d61ae8b591229 0x48285bc6dd0f9d 0xb4412f50b98e62) (w 0x42f63988768a177 0x206c394872709c9 0x19aa85fcd45103a 0x40de3d88665206e))) (q (q (w 0x430623c825d0cd5 0x1daa861c0570d19 0x372c23a84d90a8e 0x3a12862c6650fbe) (w 0x1e3c8624e858f62 0x1c1c3d88ca91b7a 0x2a3c3548a8aa18b 0x11e412c8ebaa18f)) (q (w 0x43264cf8ff29d77 0x3fce5b28acd1fe5 0x406a862c6d92189 0x1a7454a501b8ab6) (w 0x185c72650cb952e 0x43366de8dca9c9b 0x2f8a85cc4932171 0x151c85e4be388ea))))) (q (q (q (q (w 0x42060409080a17b 0x3912867c70f0575 0x2bcc4714e458e62 0x410634d9040a1a3) (w 0x2db239ac7350ec1 0x85403a50d39626 0x3684168866680eb 0x1e1c3c48ca921ab)) (q (w 0x1b5c40f87070f62 0x36841648666a1af 0x1f7c2f5880aa1b3 0x205c20a8c80a1b7) (w 0x366c15d50dd9036 0x3d4286fc78f0fc2 0x1e3c41f86670a5e 0x1c1c40f87ab1952))) (q (q (w 0x10f40f750e18dae 0x388e3618e22a1c7 0x1d1a872c1491cb9 0x322471a50e792c6) (w 0x36c17c833e9913 0x210c82250e981c6 0x307c4618be6a1d7 0x4282876c41704ca)) (q (w 0x1f8483e50a18e52 0x43be21089fca0fb 0x238c878c8c71685 0x43d6337835ea1e7) (w 0x191287bc4f11329 0x41f440450f9845e 0x43aa83ec3fd100e 0x43dc40150fb8266)))) (q (q (q (w 0x429614090a4a1ef 0x2481bc47f206d 0x1c548298b20a1fb 0x414e18990448e2b) (w 0x3e8283ec5f120f9 0x2ac2804fa18e46 0x1c4c23a85f30aaa 0x43fe120835e8be7)) (q (w 0x308a880c20916a1 0xb43354c23822a 0x440e045847902fa 0x2ffa882cacd16d9) (w 0x1f0485250d3a1a6 0x441e2e4819ca14b 0x3e607c85cb0af1 0xf322e5c9672071))) (q (q (w 0x2fae1a88beb01f2 0xd82033c0670539 0x44261a1841b1f2a 0x2c42059c4ff0165) (w 0x1b648484b118f7e 0x42e636690b8a123 0x31e273ac7ad1ce9 0x20947a94c798d36)) (q (w 0x2fce3cf8bf29ea7 0x3f0a815c8252055 0x1eac7a2510b846e 0x42de3d690b69e8b) (w 0x4302886c82b1c71 0x209480d50c18f6a 0x3aa63d18ea8a037 0x39126cdc7c11b35)))))))) (q (q (q (q (q (q (q (w 0xb046b14e458d9a 0x3c7e3d38f1e9ac7 0x15ba79fc79f1e7d 0x1a74646456f8f52) (w 0x247e352891ea21f 0x3732671c69519c5 0x1e9c6234dcd8f7e 0x415e3d49056988f)) (q (w 0x37fa826c7a52099 0x1e9c3fa4dff8f4e 0x31163d28c448feb 0x41f2704c00b1c11) (w 0x406c72a507d8f62 0xb8613782e09cab 0x24da7d2c69b1f49 0x1a5464449378d36))) (q (q (w 0xee123803a9913 0x2da4c7c6a1131d 0x209483d40b783ee 0xd9e3d38366a0f7) (w 0x24da4a6c7a91299 0x1b9c83d49378f52 0x41863d39060a0f7 0x44463d588211ccd)) (q (w 0x381266ec1f319b9 0x1de460b5113844a 0x1c845a18cdb133e 0x1ae43538a9c982f) (w 0x20243f090ce99b7 0x42b2867c3fd100e 0x2b2c46391158c12 0x2d94450803a9597)))) (q (q (q (w 0x2b2e20d8acaa22f 0x1d1a57ac6d915e9 0x32ec6055119858e 0x36fc33e4c0b887a) (w 0x21844704cbb86ee 0x9141b1511b81ae 0x42f417a8286a23b 0x114285ec6cd2172)) (q (w 0xa0c63950d3a1a6 0x1b7426342838932 0x3ff4822511f88f2 0x31fa7fed0ed183e) (w 0x5f263fc48504d6 0x10b473151218106 0x448e7d686569cc7 0x39ca892cff1157d))) (q (q (w 0x1a5c5115127903e 0x11fa894c68f1442 0x3972895c4b909da 0x72c058910b03c2) (w 0x45c20485f1038a 0x184431f512d844a 0x3af2898c5e7225f 0xb446d04ebd8a8a)) (q (w 0xaea899c64d1c46 0x1ece3d98bd71a52 0x201a67accf52195 0x3b22694c78f0f02) (w 0x1a7453450cb8246 0xf446b1513594d6 0x2d1c49c90b49ac7 0x2d1c7b050b5848e))))) (q (q (q (q (w 0x439e35690e71ec3 0x44de53d911114e5 0x215444a803904ed 0x9de1e883dd05ce) (w 0x2982173c7df1329 0x27342ce85a1226e 0x44de2a6863c932b 0x28f289cc5a1149d)) (q (w 0x414c22a513b8b42 0x44f67ef905388a2 0x7ba89fc6b11ec1 0x26528a0c617018a) (w 0xaea4cac9cd0b46 0xc647ef42f785ee 0x45162f889e8a287 0x451e1e983e3115d))) (q (q (w 0x450e228914308ad 0x180c2b587d90b75 0xf5c1f488ae8b77 0x450c1589044a293) (w 0x1084869513da27a 0x450e1a88386a1a7 0x112e1e7844b1dd5 0x132a775c34506c1)) (q (w 0x419c639514b8aba 0xd7415e8456a0cf 0x1ea429a514d87ba 0x453e2d08a608a6b) (w 0x44228a8c4db1661 0x3f728a9c3dd0632 0x2fd409d857d1afa 0x33627eec41b1d92)))) (q (q (q (w 0x9047914cd98b46 0x3e8c14f5155848e 0x29ac3568a669f47 0x10546cc51579836) (w 0x45528acc45708a2 0x2dfc26c51558686 0x124c2a48528a2b7 0x22947d1515d818a)) (q (w 0x9406d4fa391ca 0x219c086515f8056 0x1bec7e74837906e 0xc3c298874d0e96) (w 0x9945f3430f91fe 0xc747fa46fb8856 0xc7419089a690cf 0x176293805c9f9f))) (q (q (w 0x35027fac0bf01b5 0x16043254d418276 0x1f6c6c883791036 0x2b343378843084a) (w 0x13622c0c3431a82 0x22c44af464b8aae 0x40c085884292bf 0x2f2e5e5835ca2c3)) (q (w 0x45848a45163853e 0x45863d88e22a293 0x32cc8a2820d09b1 0x3eba8b2c3cf07be) (w 0xd0c7d74f959f2a 0x45a6085856ea2cf 0x35961ae83471ac9 0x251c29a810b0075)))))) (q (q (q (q (q (w 0x23144648b471142 0x1b0c899516b8686 0x1c3c1658766a267 0x21446b985348597) (w 0x24dc820893f114a 0xd0c3d4869b048e 0x1e3c654493784d6 0x24dc57c8fae927f)) (q (w 0x250461c4af98686 0x1f7c26c49418d32 0x32a623689209873 0x1a626b9ce5906b9) (w 0x41c754469984d6 0x3c6e78d91349cb3 0x2fc289ac5450c75 0x313c4474bf184c6))) (q (q (w 0x45b639e8766989f 0xa7a8b7c5a114d1 0x29a24d6ccc3135a 0x336e66d8a6b0d42) (w 0x2302203c4070f65 0x2be2460c8a504d6 0x8e48244af9a1a2 0x43461868454a093)) (q (w 0x1e84820828f1eb1 0x434620f90d0a083 0x41028b8c32d0575 0x25dc49c910f0e42) (w 0x25f44b3897516ca 0x45ce1358ff2a083 0x24a28bac57d1619 0x35961238faf1aca)))) (q (q (q (w 0x45de391848915c1 0x45e61f1831508ad 0xaea8bdc6c70995 0x6a431142d785ae) (w 0x1c847b8517d8356 0x4ce0998ff6a2ff 0x197a2a4c5491dad 0x199276bc013002a)) (q (w 0x158e2b184f109da 0x451a7fbcf8f0f8d 0x1442614105820a 0xf7c79551818996) (w 0x182409c8c209e57 0x3f0e1198fc2a307 0x113a805c31f2015 0xae42035185883e))) (q (q (w 0x16ee2dd8b30a30f 0x20da86ac7fd21a9 0x45247d7518981ce 0x83c5fe518b8a6a) (w 0x22d4191518d87be 0x83c10a89a28647 0x115c57e8fae916b 0x42fa57ec20f07be)) (q (w 0x106c50a4b6996d2 0x21541e8835e942b 0x9d47c18895049a 0xde409d90570f52) (w 0x23344288be71a46 0x54457f413b8686 0x125436a868c84eb 0x42fe1f08c029a47))))) (q (q (q (q (w 0x337a4bcc9790f8d 0x1e0c2c64cdf8e62 0x464611a8e42a31f 0x42fa8c9cacf1bfd) (w 0x150a85fc1ff0842 0x1b443435195863a 0x154c39e80e8a32f 0x18c2074c2b509a6)) (q (w 0x246c3f64d0f9a1e 0xddc3b891998692 0x28cc326868904c6 0x182c3028a350e3e) (w 0x2afc40c905d12e2 0x20ac51b87d3161e 0x2ae4518519b8832 0x242c5668abb2336))) (q (q (w 0xf9c55488db11ba 0x9ac5ec8a34a337 0x236c4858acd06ee 0x28cc3b6877108a2) (w 0xeb4516841b0f4a 0x59c4e283af1426 0x83c2ee8c2f074e 0xeb451689c507ce)) (q (w 0xbf25ecc3a702ce 0x16c1be82870246 0x1934343868904c6 0x25c42fc871f1466) (w 0x2b3455d8b0f1032 0x28d446d88dd1216 0x106c18e8fb3089e 0x20ac1128a370fa6)))) (q (q (q (w 0x466c4fd8bd91462 0x28e450989c507ce 0x1f240b389e1145a 0xe6c3e683af075a) (w 0x9947e242fd874e 0x69c4538bf5138b 0x2aec46d890b0fde 0x40c1af82450482)) (q (w 0x2d1c1a187a706c2 0x278618e844f11ba 0x27843eb89c517cd 0xd8446d890b0206) (w 0x1e9c1af82450482 0x113c46e8b470686 0x1bbc6ff49e1863a 0x27c432686670fa6))) (q (q (w 0xd7c11f89e113de 0x3e543e687cb0f4e 0x237455d8b470686 0x113c46d890b11c6) (w 0x32ba4f0c933063a 0x2f2440e8305060e 0x98c63986890e3e 0x8947648bf50246)) (q (w 0x2a4c5088aa10c9a 0x1f343e489e11536 0x2b341a18f950e7e 0x113c46d890b11c6) (w 0x1f2617e8933063a 0x4d4098860b06cd 0xd0c3e98ec9161e 0x23fc2eb883693c3))))))) (q (q (q (q (q (q (w 0x60445448ff907a 0x1f244f08a7c93f7 0x242c5668b471576 0xc7422788db11ba) (w 0x27ca3e4c2fd1266 0x2a924f0c9ed1056 0x27124f9ca931056 0x2ff434188a70482)) (q (w 0x69c0d781a911b6 0x69e08581030686 0x233442883bd21e9 0x2ecc4c881a104d2) (w 0x40c0d38ba3185e 0x6863e987a70686 0x139c0d288a71661 0x2e8c6ff85b70a22))) (q (q (w 0x2b344c88b0f1032 0x22dc428830d062a 0x6845ff83612212 0x27844f987a70fa6) (w 0xbf41a189330f92 0x6963a08dfe8343 0x214456689911032 0xd0c1b09109116e)) (q (w 0x309a0d3c7d30f4e 0x1bbc5108bfd0c9a 0x2e8c6ff89710352 0x3e0a0d7c7d30f4e) (w 0x3b245fa905d0086 0x26444c388cd159a 0x69c081810b035e 0x28943e98fa91446)))) (q (q (q (w 0x28a44ef8a1f1056 0x1f343e583af0342 0x68617e83431266 0x2334428915506bd) (w 0x185c89b41af8686 0x68620d81a085fb 0x1f2630b8e4b0c79 0x6861cd81a1147d)) (q (w 0xdea3e5c6b90521 0x40408489c51a0e 0x9bc84e47cd8686 0x16c14348a78856) (w 0x2e3a4f0c6890d0e 0x65a4f9c7870f1a 0x76c07883c1036e 0x28b629d8a6c9427))) (q (q (w 0x11543a4d0830e91 0x290439083210836 0x294c54289b11506 0x43dc85b87bb0f7a) (w 0x1bbc2958e670ab6 0x29c2518c7ab1006 0x28c42b287590fba 0x1eac40184d509ae)) (q (w 0x2732518c7df0bce 0x28d65308a338b42 0xc84390874908a5 0x26bc53b8a790836) (w 0x42dc3de8a3f14a2 0x28d4733855b21ee 0x200c1e786ef1462 0x1f7c53d87ab100e))))) (q (q (q (q (w 0x8a431d852b03e6 0x179c31f8227044a 0x1d262d189cc88a7 0x28c6530853b1399) (w 0x8942298a358f8a 0x28ba51bc5e70c7e 0x318487b8a39a182 0x1a743be8789097e)) (q (w 0x3453b8ee50b1e 0x3dbc190819503b6 0x29c453c8ebf1d4e 0x1f7c4f48a51135e) (w 0x89411384530e92 0x18fc0f9821f0452 0x179c31d8a370ab6 0x163c00584a483b7))) (q (q (w 0x114e1e08a13032e 0x3b7251bce790949 0x114e22988070efa 0x5842528d9b0575) (w 0x1d64772858d1cf2 0x201c404877d0e1e 0x3afc0c981b71a52 0x18ec31f84d70ae6)) (q (w 0x179c3ef8b7f03b6 0x1c3e1c286888327 0x34a440487590ea2 0x39e40788a1302c2) (w 0x3afc22987bf1dca 0x18ec3ef84d70ae6 0x179c31f823503b6 0x1ec438c8561047a)))) (q (q (q (w 0x65c4038809056e 0x1efc77280f11426 0x1f7c26a84d708a6 0x76c2f3863b0c7e) (w 0x1592549cebf0ae6 0x135c54982330326 0x179c31d863f09aa 0x2cb43578ef28327)) (q (w 0x284c403879d1102 0x27a452890791dca 0x114c2b287bf1406 0x64c751822f046e) (w 0x135426b85731d7e 0x18fc0f9863b0fbe 0x220c0c9c1db0bce 0x2a4e2d18a7088a7))) (q (q (w 0xc745734b7f939a 0x39d436f8a771436 0x118487b8a7914a2 0x7cc31d87cf0eb2) (w 0x201c1e788030c7e 0x26743ba858495cf 0x7544428887121a 0x10b43048139090a)) (q (w 0x173c51f8a7702fe 0x2b9c3c587bd0f72 0x280c5388a6114f6 0x1f7c0c984531102) (w 0x76c2f3863f03e6 0x8f4572840c8327 0x3de4403855d08c2 0x156c3ef85e709aa)))))) (q (q (q (q (q (w 0x238435b85ca83ab 0x114e1d184571436 0x8f4528840d0642 0xf3c4d781f308c2) (w 0x16164ca8a70881b 0xf040db840d03a9 0x76c295863f0b9e 0x13547bc855d14f2)) (q (w 0x201c31d81930ab6 0x1f7c2f388030dde 0x286c0208a7683ab 0x1adc34e8a3f1be2) (w 0x28bc43d8c610172 0xc8422989e914f2 0x1d24751822f16a6 0x15cc85b8a7114f6))) (q (q (w 0xf3c37781d50f16 0x1f7c403880321ee 0x14ac31f81f30c4e 0x29e40ed8a03135e) (w 0x18ec0c9855b0aba 0x416c5a940418bce 0x3b944f48a710e92 0x7cc3138a13036e)) (q (w 0x1df453c89af0c7e 0x1f7c3c185cf165a 0x22042ad87b119e2 0x18ec0c9855d0082) (w 0x416c4f440b98bce 0x7cc313822f16a6 0x2cb453c89af0c7e 0x22042ad87b119e2)))) (q (q (q (w 0x18ec0c9855d0082 0x3b9453841b78bce 0x65e0cb85a301e2 0x65c11a8fe314a1) (w 0x1c6415b81b7139a 0x173c67880b91012 0x1e0c3ce87b11102 0x280c53c80410efa)) (q (w 0x64c2ad855d135e 0x18fc31d81f303b6 0x1062f387df09aa 0x269205cc20b1fdd) (w 0x26aa0c9c21103fe 0x65e0c989ff03fa 0x20220dbc05b070d 0x183c02041d58802))) (q (q (w 0xf06538882903b7 0x1d22200c39514f5 0xf061e084010726 0x1632206c7490801) (w 0x335473444538922 0x1bc083870d216a 0x11844d789e91012 0x1364648823b046a)) (q (w 0x20a42d58a611c6e 0x172e53a86b1048e 0x1bbc0ba913f10e9 0x1e0c4d7880500de) (w 0x7cc11d84610f22 0x124432181230b1a 0x16ac53085450b2a 0x451484b81070c26))))) (q (q (q (q (w 0x28bc53d87c30b96 0x29c44e68a1b14ea 0x10341c48829072a 0x347488745cb8782) (w 0x33543778a7702ea 0x2014363806f14f2 0x1e4468889af218a 0x340f9823b08c2)) (q (w 0x145432181230b1a 0x15142ca84911a16 0x451484b81070c26 0x1c663e187b11052) (w 0x1c4c3bac4611011 0x1c6471b84d91922 0x44d21e0c3c11052 0xf0450d47198c26))) (q (q (w 0x16ac53043c1945e 0x273420083c10f17 0x172c206838914e2 0x100638988088783) (w 0x20621e0c3910781 0xb4c6d0440d9fe2 0x184c22945cb8cce 0x2216688800c88a7)) (q (w 0x15142488d0b0a2a 0x9c058490d8c26 0x4172013c1c7038a 0x184c70140b1885e) (w 0x29ea4d5c4d9133b 0xe4c1e04a139106 0x2b963ca86908783 0x1632573c7bf0b1a)))) (q (q (q (w 0x145c26c4b8f8f2a 0x25f44b38af097b3 0x335479e891e984f 0x3254038826b0686) (w 0x26bc5178a77147e 0x29ec84b8a611436 0x190c5ec858f0246 0x17b411c83c11052)) (q (w 0x425a48fc3ad0bce 0x22b248fc91f0c26 0x280c66a842d00e2 0x286c4d78a2f147e) (w 0x37bc131869314c2 0x1e540a5814f15ce 0x190c2c6858f0a36 0x425c64a86130936))) (q (q (w 0xf04414891f0f7e 0x1e8c4ac48ad8472 0xeb411f8a7b053e 0x1ae44ad8a751866) (w 0xd0c1e78a7919aa 0x155c27884ed00e2 0x26bc5178a3f1966 0xf0453084d91436)) (q (w 0x18fc307820d0d7a 0x22b448fc8290472 0x20a484b86131c9e 0x41c448f48ad8472) (w 0x1af431f820d0c1e 0x22b611c8829115a 0x22b248fc6131c9d 0x1df456f48ad873e)))))))))) (q (q (q (q (q (q (w 0x2b7e3be918e92b3 0x1362456c3a91159 0x22b44ce81db1922 0x26aa456c8290472) (w 0x76c26c49ab9922 0x41c3114caf9052 0x28fc4e68a2f228a 0xffc1e783c114f6)) (q (w 0x19843498d1d900a 0x1eec26284c90902 0x114c56f8e9f1ed2 0x3c6426c87190c26) (w 0x76c4568dd1001a 0x1b7468e4d299052 0x132424086610d26 0x1c643098f69098a))) (q (q (w 0x1e0c0068f1909b2 0x22b46e88d290f22 0x231268ec82903b6 0x29d40838e77216a) (w 0x286c51f8a0313d2 0x14ba694c9cd145e 0x154402684c508c2 0x366e24b88291922)) (q (w 0x200a689c7871a25 0x2cde6898959166e 0x8a445683c11a51 0x344c59a8c91046a) (w 0x2043898f010d26 0x17b459b84f7098a 0x366c24b85511052 0x58268ecd1d001a)))) (q (q (q (w 0x366e68e8d29800e 0x163c2c985c50c41 0x17fc393881c9c07 0x392e1f68e589c6f) (w 0x393e1f283d51ee5 0x1a1a72cc23b01c1 0x39a63dc864d0d8a 0x24e44a290170cb1)) (q (w 0x1c8462689971332 0x1bc43d286491fa6 0x3b761f590fe9d7f 0x34ae3c387911a55) (w 0x163279ec6cf2129 0x3de63c68f698f32 0x3dd27a7c2271e9d 0x1f1a7bac41b0fa6))) (q (q (w 0x237c4858b5b1e22 0x18440204fc591b6 0x22c44aa87049fc7 0x405e2cc8a608e0b) (w 0x19aa82dc3df0079 0xf8401e50718d8a 0x1c4226829ea0f3 0x41e4517444d8636)) (q (w 0x42761f0844ea12b 0x3eca87ac5330e09 0x84462550f7863a 0x44261cd8a32a1ff) (w 0x2872627c343189d 0x20ac73951358a16 0x39c00c8f82a26f 0x36fc34c518f8086))))) (q (q (q (q (w 0x1b14833469991c6 0x45863839160a0cf 0x1f4c8cdcf6b1031 0x139c2f0519d8f3e) (w 0x2496492860ca33f 0x19b28d0c5590c79 0x1cac492466d8e26 0x3abe2f78eaea347)) (q (w 0x163c181852303d1 0x469e21688e2a34b 0x3afa28bc5170949 0x2b8c5814ebf8d36) (w 0x422e845829095c7 0x1f92480c90111b5 0x10946c851a989ae 0x46b63908542a357))) (q (q (w 0x37de33d8df70cf1 0x46be4bb8abb17e5 0xd0c45b91171179 0x46c61148c92a22f) (w 0x18fa833c7b920cd 0x2b443a351b389de 0x1bc434a87210fa6 0xc84108845695a3)) (q (w 0x348e3df8d22a36b 0x1f4c20d8c091d81 0x157462a4c098f3e 0x46e60ae8c0aa36f) (w 0x2d8a8ddc7bb0b19 0x1c848ce4b638296 0xf8473651bd8d3a 0x246c3f551bf8686)))) (q (q (q (w 0x1a1c180873a8fd7 0x1a848b951c18d1a 0x23344a390c8a2e7 0xd0c4c150c99192) (w 0x470e3688dee9307 0x470a8d7d1af0f8d 0x421459851c38f72 0x177c2eb83db07de)) (q (w 0xfbe3098e7887b7 0x2c52842c60f1cf1 0x7fc58a51c58402 0x336666c8a86962b) (w 0x130c7a0cf4117a9 0x141c3938b02a38f 0x217c1ed8970a393 0x2aec37887d317e6))) (q (q (w 0x259c4ba8acd12ee 0x1dc00643db92fa 0x19241778df297e7 0x37ce03d8ff485df) (w 0x8243f88ae91a31 0x124c6f547f187ce 0x85462551cb8da2 0xc6c10084569897)) (q (w 0x473e24d8cdea39b 0x3628e8c26b1869 0x8c611880e30a3a 0x2ff228ec6191dc9) (w 0x422a8e9c7a707c2 0x4272845c31d0d72 0x14942c751d5863a 0x1cc6d751d78a42)))))) (q (q (q (q (q (w 0x430e8618dee9b5f 0x31d63df849b18e9 0xd728ecc64d12e5 0x72a8edc10707da) (w 0x38a207c1c3081e 0x82c22b51dd811e 0x183c77251df87ce 0x152c415863aa3c3)) (q (w 0x1eb43269070a3c7 0x406624a9018a0e3 0x2dba3adc75b0995 0x1a6c3248c7904d6) (w 0x2dbc238911696df 0x1f72238c3431f5e 0x45ec2534b6f8dc6 0x2ffa7d7c0070116))) (q (q (w 0x45ee1a18209020e 0x23fc58785111031 0x640818043159a 0x2ffc73685df11b6) (w 0x1a0c617845123a6 0x106c8bd87d30686 0x203247fc3e70f4e 0x80473751e58c2a)) (q (w 0x47a638890a6a3cf 0x4704269851b2395 0x13bc26c51eba32e 0x32de2958cb6a3db) (w 0x3328f7c11502f9 0x38cc30f51f1860e 0x321c84191e69c67 0x47d62108bc4a3e7)))) (q (q (q (w 0x303a839c23720e5 0x120c44d858f1216 0x338e6718d3a981f 0x31b28fbd0830e8d) (w 0x23cc4598dc30fb2 0x2d541c348b391e2 0x19ec33c82630906 0x9ac69f8e3296ab)) (q (w 0x34fe30f894b119a 0x36443a382671f59 0x2d945668967197e 0x236c47086050c16) (w 0x7fc2108455169e 0x9ac60b4cbf863a 0x236a60bc6a10836 0x355c7814e339842))) (q (q (w 0x23344a28be49aaf 0x47ee1198644a3f3 0x33b60ff842119d9 0x47f63b0832b0e79) (w 0x1bd488782bd1c69 0x1a546b851ff8f42 0x26442598986a403 0x480e1a489c48967)) (q (w 0xfc6212842b07e1 0x481641686d70f9d 0x26628fed1fd0ed5 0x47e640c899f23f2) (w 0x2b34459c8b31bed 0x154c70b520796ca 0x1f0c21991429c2f 0xcac1fb90cca287))))) (q (q (q (q (w 0xfde1aa80fa8657 0x473a866cacd1d25 0x1c2481a51cf8f7e 0x5743e18596a413) (w 0x47c629391f0a417 0x7aa70cc7c31c31 0xfc210ec15d043a 0x52c77243f18836)) (q (w 0x2b347f0520d8f76 0x30aa7f0c72116ca 0x3dac5a1520f8f3e 0x37e60228df89ed7) (w 0x4846405874f100d 0x3972195c8270655 0x120c33c52138296 0x1b1c180868ca42b))) (q (q (w 0x1cec3df84950c9a 0x1fc26252178e72 0x2b065609010a433 0x3bd2669d1d719a5) (w 0x2b42804ef589a6 0x1b0c8e740ad88ee 0x1de03b8ff4a39f 0x39428dcc21b2371)) (q (w 0x10b47944e518942 0x2c8e5918744a437 0x1362161c2c30cbd 0x2e9a90ec60f0c26) (w 0x8cc31e4ba78f3e 0x3ffe20d8ffea43f 0x2d217bc3c505ed 0xf1606e80e10456)))) (q (w 0x2f4e49c8abb17a5 0x3b32910c3050e75 0x53c76d4ecd8d56 0x193436482529db7) (w 0xac27c847e84a7 0x1a3425e9070a447 0x193436e82a50552 0x12258f72))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,220453289377796),(19,544755279439118145865691381904),(20,98967322140813),(29,7261835529744121302002566739337220),(30,436884902009806879),(31,108202698242201285311119367),(32,1153060607929073883),(34,13208337187768711176199),(36,130868802688602808906743815),(46,72240955565824604694970503),(51,89464347903039054343880711),(58,5354796317494725334120294602817540),(59,62870046294220767264604295),(60,8523364128893101547655),(78,900812294652559497),(79,98966516727957),(86,71334740861516989435453573),(88,1720442135448510495),(89,130302598054029),(91,5801001902343641559859117187842065),(92,36573843258872979710517265),(93,1724914395572043808),(101,4503205020737253030085446568378502),(116,72846340956972236735357093),(118,102266796662933),(123,100067639189659),(124,14363025563),(130,19647295278696244109811718),(136,99516071190662),(142,123160269340830),(144,1071984270166769830),(149,86867257270295),(153,1787976884513071108),(155,51177630844839428400516100105909190662),(157,71946534327728328561881216470743367720),(160,87421443301508),(161,100615582834820),(172,100615985488004),(193,23576857594774246954082331),(195,26125390024826175387184786943403835493996145197060),(201,711647910324084761),(203,864777999537676313),(208,77682782190735153479548993),(210,940872213290266487855325290545),(211,309519164374105167747145441300),(215,589388335077722505852585262766898217631748),(219,74356280566225577106915463),(220,1121523314164293729),(223,66800826099900788803485832),(234,9445872506202152771757),(235,17531416839961858464342022),(236,1720435536634175550),(237,1153060607929049303),(238,67405731857672160349945996),(239,67405731727066671241920652),(253,711654512695975969),(257,4612122903329062166566),(262,1153045214430617760),(270,549710364326812125370424467610),(280,62569032400989367489888392),(297,1139537714687090857),(310,108203325431501441642864647),(314,8523364151435908800665),(315,252559415383350816358554460169),(321,9187519006128850985095),(328,111225344864159682557190192),(337,100067437764742),(345,220455974060076),(353,881448370804924729786653712429),(357,77380587593335930254500013),(363,103916332499085),(368,108210298305266000844955695),(369,1720435537305329726),(371,633901773675297423283573186764),(372,1396146124410445839),(374,1441187618577842208),(375,886461786031288140784654999584),(376,77380587593335931865243849),(377,128452426897000134244352014),(379,105015240130715),(382,8302025738897511932049),(385,549707643026093256057979797638),(391,8032745361070967260012895353126953),(392,33248928320056223494045713),(401,33852062992223840661471248),(402,33852284393686771224117264),(405,1139543212245393585),(430,1387141674136010772),(434,14130714927699797540944),(435,517280375533267470266346813816649917022214),(439,626468994951359375908892221589),(478,130870721258093759498174490),(480,139103321989303),(482,4219246330294658315468693994274948),(484,11363739315200122454036),(485,9076897086833086128283),(493,113945870729694911402909725),(503,9076811512392852299911),(504,2324564503104732889116),(505,37479061866046405432672284),(506,37478951172067865758367772),(507,7748474768760792842387),(508,103915996954781),(510,139100905914525),(512,9445872502353862172860),(515,9445872508950931742894),(517,591805161882311353947127013526),(518,115465624137407002751516710),(519,5111711971772587458231506138464396),(526,1441187618040832017),(538,106115691282591),(542,105015642783903),(544,224851335888900),(545,105565935550622),(546,1035950524204638342),(549,500937686014194698329746387982416809009185),(550,2109551357672841624852033526038545),(553,9076811512392852299977),(565,9445602264932790042685),(568,255046176163273525740431646761),(581,31133160660864922755940356),(597,1022661787384852826866206785586),(598,111225344864159682556985361),(599,1022632168259496368033604354070),(601,115154243070420634778779670),(602,549495783079452719),(616,224306412503116),(626,484582529728890884961661559786497275969572),(629,9887945740058838016004),(638,37783101322570960462135344),(642,13208337187768711651407),(643,13577312602189103489072),(644,13577312604388730724400),(645,8412530502476195242009),(647,15054263590886797008958),(650,122060220588179),(651,1035942826683719814),(654,1108005919286091926),(663,1153060606586691772),(666,11363649242107862130708),(669,16643596313),(673,495449289687171103),(676,8560329695528098078856),(689,4949502224636011730346007116497096),(694,126035018222850515277332499),(695,11363649242107861958661),(696,1801492083522560018),(704,4605525852907653741202617226711445052175040516),(706,139103724814488),(711,122060220711062),(714,1013428127551529110),(728,85765463941141),(733,8518839840797944699027570823626778),(741,604186074354943536044874989709),(752,3542193746400837730332),(761,9335083938325132976273),(762,1008928926910218396),(782,554661822473859659052858130574),(783,13208364209366676987945),(785,4464580473187998277652),(789,594281344819665938696702656648),(790,2398324455052759318560),(791,74357940935341590908985522),(800,76473450434700800018735264),(805,1085491219885859022),(813,107598714970261185723138084),(814,107598678058758090038738980),(820,1062977070777794724),(822,76473561133181838802059428),(823,767540355810700743991263117318),(831,37783101295548810861723686),(832,11474437830878757224508),(833,2398346975799809458208),(834,131404995559591),(837,8560316181430479790216),(839,1035953266741813289),(844,255046176679795871702692831273),(855,125357748330601),(862,9445746396615688069273),(863,116010960257179),(864,8191322730618124664967),(893,1396146124611772457),(898,37480722248663321169739820),(903,74357719601440902302064791),(906,77380587552798587014054061),(908,9445746396616157946057),(919,63478060952963170955203656505872597052),(922,77380144848956864553672879),(932,10201538647),(941,77682376308364121004867720),(945,77380144848956866029813934),(954,9445872506202152771745),(957,3320765255824928448516),(965,13422764057),(985,9445872497403442348204),(996,68010194853064910488985750),(997,111225344864155832655675433),(998,8052884153005523859052699559600149),(1006,1139547611097530583),(1013,63140865403076393025513981398514876462),(1016,309519165960660268822827343897),(1017,63145550647122476612680803369643114532),(1018,14020088505352482988085),(1028,1153060608667254972),(1030,67103316016415098771914884),(1031,9482765964655509372982),(1051,1033125766064871882756),(1052,1396146123605008409),(1053,216055242866692),(1054,218254266122244),(1055,9187541525778134745284),(1056,213858904293420),(1057,222652312633348),(1058,3318039),(1059,7748447747163028619411),(1060,99516339626118),(1061,126035128903311657187844116),(1062,201766424133708),(1063,33854018585810625662386222),(1064,3547445),(1065,1391642524783001622),(1066,216057927548972),(1067,111225344864161882050388047),(1068,3318025),(1069,3318029),(1071,13909394532861196697679),(1072,3481873),(1073,3514641),(1074,3547409),(1075,299615645498825792032900194333),(1076,3252501),(1077,212942311368808125136680042500),(1079,3514653),(1080,3350807),(1083,3514649),(1084,3547417),(1085,864795044384989340),(1086,1067476821644779680),(1087,19647258425752038611853334),(1088,16980549752),(1089,14362935417),(1090,8560226109437932355718),(1091,3514655),(1092,3547423),(1093,3318049),(1095,11437373172956055117849),(1096,3252517),(1099,3252519),(1100,89464348029142593159110664),(1103,3449129),(1104,3481897),(1106,3547433),(1107,36876296250373398803701807),(1108,126035017979635242799349786),(1109,217707194990636),(1110,1139534415212847257),(1111,222105241501740),(1112,224854020571180),(1113,4259929636046356566954001758239497039251079240),(1114,702640713217089569),(1116,8892402627796626415665),(1117,16711491638),(1120,8783169758511987781363855880790057),(1121,2548009),(1123,3137847),(1126,3547447),(1127,222657145061452),(1128,1787978535861379090),(1129,218259904036963),(1130,9076766473647195152519),(1131,11363649248705133256724),(1137,11437445230550093045801),(1138,3547457),(1139,93695551328666361425813529),(1141,3252549),(1142,3318085),(1143,1720443784716410942),(1145,3252551),(1146,3318087),(1148,3514697),(1149,224307217989731),(1150,15385134060406556999730),(1151,4611978782643293782045),(1152,1445724207446810686),(1153,33551491951468893700456479),(1154,3318097),(1155,3318105),(1156,3318109),(1157,3383607),(1158,8560302678328783478967),(1159,49186385326458575875424773454640259110),(1160,7748189990480797316849609201778719),(1162,881506399244266231986032812052),(1163,36574286156368385428193288),(1164,36574286156377732552196128),(1165,37783101318059662709833774),(1166,10957874945921974403120),(1167,9445746393866841620625),(1168,107598382910851808959569961),(1170,29017724957496355706208286),(1172,126034354072493372836585513),(1174,3514721),(1175,36574286156377731746758687),(1176,8892371098750474723463),(1177,1134992872366907445),(1178,1026930674324283433),(1179,3984960646211910934569),(1180,3416421),(1181,3449189),(1182,3481957),(1183,9445872508951536099516),(1184,255046176679795866753950859272),(1186,3449191),(1187,3481959),(1190,10957829906074121445417),(1191,6247269378149671555080554283057156),(1192,3800484172986658979881),(1195,6247269378149671555080555692457990),(1196,1153060609405583580),(1197,257522055762161382530610438152),(1198,8892362091551219843205),(1199,33854018585804027250196524),(1202,4612194981816907989030),(1203,3481969),(1204,4612194980714644938793),(1206,15237560107816880586802),(1207,11437373174605322534943),(1208,14020088513050473963580),(1209,8560329705973257527462),(1212,209465086214248),(1213,73753367372096930460573897),(1217,1724912745834782742),(1218,562997785868541983),(1220,3121449),(1221,77380144857964065217847501),(1223,943345372953688209717109497897),(1225,3137845),(1226,139103724306519),(1230,9445746393866841956512),(1237,77380587521267341570154656),(1238,6004187514351650867525729707696164),(1250,17531453724441157293981700),(1264,609138438975003871658447847592),(1273,9113547359708362563741),(1275,1396163716932083743),(1277,1032478867289171909012273487901),(1287,9150310206077084893214),(1289,16644751560),(1290,819747495520755752),(1299,84120693112872),(1301,16711360566),(1302,136352864600089),(1304,16644636824),(1305,10201260105),(1306,13423018105),(1307,609136020754357694537387278535),(1308,8560320698774203703348),(1327,255035295425001063863829135382),(1353,14362288153),(1364,11806208974138932191261),(1365,13422764129),(1366,15034138745),(1367,84122438606985),(1368,210015110283326),(1369,1720443783440949279),(1370,110511187443849),(1371,2353039321721917269672125079879748),(1372,1720443783642275871),(1373,3416445),(1374,7564052382712138514580),(1375,1720442135448969278),(1376,115463853249954483406299158),(1377,14094708639879789994006),(1378,1013432525530955935),(1379,123710025072799),(1380,1396149973036736534),(1381,34155954825241363753639967),(1382,3383679),(1383,3137917),(1384,4612194981816908087344),(1385,2535603292889062664220725840937040),(1386,93091568025196665124397081),(1387,9445818456959444811977),(1388,176478999003198),(1389,130300450308196),(1390,134702322122872),(1391,134705074331846),(1392,13208364209916567396422),(1393,207266331344990),(1394,9076870067984168173734),(1395,8781690632659889864870),(1396,3121473),(1397,963875879883636761),(1398,113260906021007),(1399,4501428928088392564768),(1400,111225640025578959729721392),(1401,2548021),(1402,76473561187226685007274180),(1403,73753182891143743537709225),(1404,42540427933790799723709891247849513001),(1405,74357498236005668642955430),(1406,250093206785087918140614320157),(1407,1040449725517078678),(1408,65974992961560),(1409,210015110414430),(1410,1459226207484157956),(1411,9187491976835109216406),(1412,210015110414398),(1413,999917328266420359),(1414,1720442134173589559),(1415,1720443783441031223),(1416,1071983720276877513),(1417,3137857),(1418,4612077867332318519321),(1419,4501500985682430394400),(1420,2629943),(1421,57429843203460139597349006),(1422,37783101291044110716018729),(1423,9445818456959310438560),(1424,9335097462319832473764),(1425,13245271212161739063376),(1426,257522660409538627833044402184),(1427,210014103388211),(1428,9445872508951536042172),(1429,9445872497403911602276),(1430,16980549684),(1431,13577348635934461657136),(1432,3320765255823988736044),(1433,968384434159108228),(1434,9335178524913699397813),(1435,77380587570808036982833302),(1436,1108003719121903763),(1437,36574286156377732686512160),(1438,9335178538108174377117),(1439,86321931657268),(1440,84122639171612),(1441,1720437186975481918),(1442,1044947826982305928),(1443,3416373),(1444,9445872508950931939516),(1445,9445872508949925167261),(1446,968387732626989206),(1447,4058707070319363227680),(1448,279804976653788186213557207060),(1449,88520954478656),(1450,59487942816509131244698801465704898658),(1451,725163659088871452),(1452,1153060607592603709),(1453,3449209),(1454,3088705),(1455,299616552193046385068060434461),(1456,299616552525263421529548652561),(1457,1013428126947205273),(1458,3383655),(1459,215421214167891416914290016281),(1460,63477857623784878031817731975785250847),(1461,77380587593335931865440464),(1462,210013029646387),(1463,1139547611097391305),(1464,9335052421375286984858),(1465,9445872500154973159629),(1466,1040449724912951443),(1467,131407076188334),(1468,72846562326919316090921136),(1469,77380144857964063808397509),(1470,9445746390018014355616),(1471,14362542201),(1472,115460976102887664130965566),(1473,15237506058024618049606),(1474,37783101291024319976439840),(1475,84122774044702),(1476,27203708975712865310048295),(1477,3121461),(1478,37783433305389451108917273),(1479,1108010317802823878),(1480,11400650854583918886972),(1481,309521886338902304169849552916),(1482,11806353092075787296797),(1483,35061247115800046077214740),(1484,1711436584387518493),(1485,74357940935342691024781490),(1486,16711360552),(1487,1441205211434975263),(1488,7416311777694326096017),(1489,1711436585662906428),(1490,435603969843311442845647254387574379651132),(1491,1711436585998581820),(1492,138555311251642),(1493,138555311251631),(1494,1396151622304153638),(1495,37783433390988083551780924),(1496,4501428926438655279142),(1497,309520072064607569498224345126),(1498,1445724206372675615),(1499,76473782561670216627486877),(1500,86321931657350),(1501,16711360564),(1502,16710533144),(1503,16710549528),(1504,16711360576),(1505,16710631448),(1506,37783211921949166332772384),(1507,16710434840),(1508,131957435981998),(1509,1337602078234935316),(1510,2629929),(1511,10603733055),(1512,594282856124500891624589729940),(1513,126035128867289459990233148),(1514,623995533130310267332200071364),(1515,139100905971886),(1516,119860794851527),(1517,13614165527149926465572),(1518,11363716799950899028004),(1519,63145550647122476797166260155119534116),(1520,1139531116677685405),(1521,76473561146694288360972489),(1522,886458763938104537795170590758),(1523,1396149973036736550),(1524,9187302776163004817432),(1525,5071206585475893846501901630660791),(1526,8560226109437798129797),(1527,89464348029142593159110694),(1528,89466672372965464705728553),(1529,689131017068421252),(1530,1396151622304178214),(1531,76473634987712128990462130),(1532,8855464076159572877366),(1533,93699942342885263777652774),(1534,287221736446443471758726299680),(1535,287221736446443471758726266900),(1536,633901471333153050184327495884),(1537,309521886338974364513270726688),(1538,37783433354935644281241632),(1539,114852565098911132782436397),(1540,7748821399743472791143216371433527),(1541,549700692145356836058130727057),(1542,117658348167263),(1543,89770933429067899971493926),(1544,74357940935341591244529842),(1545,72845455256526777146785932),(1546,114852565098911131373248581),(1547,4169428083101386858537),(1548,609139345669368582630597296297),(1549,1080989261941514281),(1550,75566055071195379098968221),(1551,89464680070542517336350758),(1552,1860038327513047062),(1553,66497856775238581711151237),(1554,11437373174605322436639),(1555,113945723119711875372810288),(1556,923348437818286213),(1557,4612231017760954220604),(1558,1445724207648047164),(1559,37783211921949166198513696),(1560,927853684095951003),(1561,77380587570812985120686244),(1562,1396146124611698710),(1563,37782326356633689086279712),(1564,139105066926284),(1565,19647332235249081842450464),(1566,63475357754257671850197139),(1567,138555311235258),(1568,76473745654669070161535025),(1569,11437274089915827929119),(1570,14020088513050473963612),(1571,14020088513050473570349),(1572,623996137740767002339090776239),(1573,11806353092076122742801),(1574,37783101313563761341874224),(1575,287228385538451353318900047892),(1576,19647332212727234408218646),(1577,68009604521225754697244822),(1578,8302025743298779676831),(1579,73753035317191154129739940),(1580,8302025743298712887456),(1581,8560226109437798293637),(1582,11806479192864883712025),(1583,1720442133703827487),(1584,36573843258872980180303901),(1585,36574286156377732552065055),(1586,9445818464106941358256),(1587,113260906135695),(1588,89464347903039054343880729),(1589,89464679944432381115809817),(1590,1720442135448969310),(1591,37783101322570959992520752),(1592,3137895),(1593,1121523316177813670),(1594,1040455223410835663),(1595,1108009218089869510),(1596,13134545706772720951337),(1597,118210789040275),(1598,968374535333134468),(1599,886399224120123076028819497001),(1600,4095641104608263618604),(1601,279807698323500495343442247728),(1602,8781695141208258961583),(1603,111225787599526599590420497),(1604,287236245327382478658266857508),(1605,13208377720715449483334),(1606,13577312604388730921008),(1607,13208422761659592663110),(1608,9445872500153832251552),(1609,9445746393866908729503),(1610,9445818456958974943392),(1611,9445746390018416705693),(1612,9445746396066401747101),(1613,136904834941000),(1614,8892344063958369771656),(1615,936859236700323909),(1616,107601666485341776270606372),(1617,4706034071859358359526735292186756),(1618,1035937873579024425),(1619,16912425077),(1620,107601666449312979251273769),(1621,16108011631),(1622,9076843046387410083975),(1623,9335065929424517562561),(1624,2535603292889062655211326757535792),(1625,9445872500153832145056),(1626,77380144857962415681773744),(1627,517496719633305503308660310064),(1628,8892371100950437871782),(1629,257522661627091298389806432294),(1630,1153045214563803169),(1631,2292184663457153335725359156682777),(1632,8560329696077853819015),(1633,1080943079768596521),(1634,74357940935336641697374386),(1635,37782141889192951520952351),(1636,13422764119),(1637,66497856797758229383905413),(1638,13208413748962578186278),(1639,15301812341),(1640,8855121781692070961176),(1641,549710364843370507276530139281),(1642,131951059410985),(1643,8892371098750475092104),(1644,1117010368754810905),(1645,1080990367828746281),(1646,1153045214429700129),(1647,74357830281905344760897734),(1648,945860547475350514149565907006),(1649,4612194981816908169281),(1650,8855301925678172479529),(1651,1026930674324349033),(1652,1720443782971269151),(1653,9298194926832661831741),(1654,1950094376000806937),(1655,1080973869852729385),(1656,131956697145449),(1657,40546078726349731936860903593536077972),(1658,1080990369707925609),(1659,810733703222796349),(1660,138553766912117),(1661,9445818456959444811983),(1662,2398346975800010866710),(1663,61964864639088882328150152),(1664,72239811764105944402854024),(1665,1747438441694011396),(1666,31131979875570177766735876),(1667,1787959290313760772),(1668,13208377720165559099433),(1669,999917328266616967),(1670,210013231210558),(1671,1010265461698397453190494371872),(1672,1044949476249747589),(1673,138003139313814),(1674,9335137994716411764893),(1675,14094708639879320035353),(1676,11806425149670160670752),(1677,16643792921),(1678,76472860093842898354847876),(1679,968373436358566035),(1680,37480722248671019093557292),(1681,8523413693780588830886),(1682,1396149973036507155),(1683,1117018059497611305),(1684,6715326495144419672197),(1685,1720513060794449982),(1686,108202698242201285109932073),(1687,108202698242202934377373737),(1688,1720435537305067551),(1689,118211661054084),(1690,1004420928229703839),(1691,66498484090639526938181777),(1692,42540427909027167736265381600893837460),(1693,1612350795918647366),(1694,7261716721353962852075719434764389),(1695,4058747622507218919465),(1696,11437373169107428777991),(1697,75264155684704446714396840),(1698,210013029621791),(1699,7932996253789706584092),(1700,11437260579116744433689),(1701,107599010140684363347304516),(1702,1711436585461653564),(1703,1711506412167635004),(1704,14020088509750529458235),(1705,1711436585461653596),(1706,89464347821974261453889544),(1707,1040453574142976132),(1708,118209782145156),(1709,210014908588079),(1710,72845455265533977341075596),(1711,1720545485649223727),(1712,1040453574143393993),(1713,2515296122367639840116399866781742),(1714,69292256519968720942135276702116683782),(1715,113945095885355380191453225),(1716,11437229051170506792998),(1717,121509458256037),(1718,36574286174413574290292804),(1719,1459210814321369092),(1720,107598678076773038438522948),(1721,1607818055877165076),(1722,107598678058756989990314020),(1723,77380587498735597255950484),(1724,33853944789819433645621292),(1725,210013029621815),(1726,210013029670971),(1727,170982246301758),(1728,14020088513049668231213),(1729,1441220604597854240),(1730,108312969494662),(1731,89464348029139843910148101),(1732,16443154556),(1733,74356870862035935812698271),(1734,118207567093831),(1735,118203875909655),(1736,210014103388219),(1737,107602773289986198843457572),(1738,72845418376549429549342860),(1739,33853944789827131569438764),(1740,1819489987478298665),(1741,42041399441233758642840394191246385298),(1742,257511175503540295367743766536),(1743,968389382095954055),(1744,604186074354943536044875022504),(1745,16710549544),(1746,139103053660317),(1747,76473561164703735578198173),(1748,963880277930328089),(1749,633901470742785174533391515804),(1750,31133566412661804285370376),(1751,732891939128613175295111102489),(1752,257522057164172478927826354196),(1753,8560329699926614810760),(1754,122060219670551),(1755,8892371093253386739848),(1756,132505782591689),(1757,4612122897830362996761),(1758,9445872508951535780027),(1759,2941239),(1760,222657614962764),(1761,217709812637772),(1762,9335174030109158318237),(1763,15827450544176243048456),(1764,13422567449),(1765,132504104681649),(1766,70126220933327874010955926),(1767,126034796825896133218549828),(1768,981902929958609095),(1769,72845455265533976401526924),(1770,8560226111637156855941),(1771,1044947826981871749),(1772,1715907196182986784),(1773,1040453574143320214),(1774,9076766473647598149791),(1775,8560226109437932347527),(1776,70125741286450713058222216),(1777,8560316181430479683716),(1778,16711589942),(1779,4058707070318423572511),(1780,968361341193601156),(1781,8560316185279173566662),(1782,8892375589155761168519),(1783,609136625549358428175966994566),(1784,131957436063918),(1785,62871558931741709610090631),(1786,107599010100150317097787465),(1787,7261909808262209505806627541467208),(1788,886458763716739102561779728391),(1789,51509674068472335329081600336944316420),(1790,7674638256168252850309),(1791,14020088513050138124341),(1792,122608969900183),(1793,74357203016031898994720918),(1794,9445746389468392456351),(1795,309520072839564499570479824976),(1796,68010157747890537482051728),(1797,76473782561672966145056988),(1798,9445872513900143747292),(1799,15680241429891131244592),(1800,1035941177416278153),(1801,9076811512392851906713),(1802,8892375604549394137252),(1803,77380144830940816575373488),(1804,999917328870596761),(1805,905307647540011140),(1806,14093821435703349223455),(1807,73753367372096930460377261),(1808,9187550532977523703905),(1809,9003096605238333579428),(1810,1121526065091354820),(1811,1121527164602982497),(1812,819750800968704151),(1813,8560329699926614810820),(1814,36876406948852789460844624),(1815,1035925232349929606),(1816,77380144848956865694474416),(1817,1445707161794961430),(1818,107598678099293235598630948),(1819,1720437186572705854),(1820,9445818456959444656288),(1821,3088695),(1822,9224493560170953719986),(1823,1396151622304153622),(1824,4612194980714980483113),(1825,9187491980684071280800),(1826,9076883578784056991945),(1827,8781695141208057897161),(1828,5030535291636561755090362555351188),(1829,93091900341310668878880793),(1830,77379554422519023688474774),(1831,37782437136186119910039598),(1832,1040449725516660871),(1833,8560329699926145007752),(1834,76473450466227645402628272),(1835,66497856775238581711192197),(1836,68009752068149049088393352),(1837,1108003719927685270),(1838,7416307274094698725521),(1839,9445746389465640984721),(1840,11437260579116945760281),(1841,1950106471098654751),(1842,1153058410180968679),(1843,1153058410180960457),(1844,1121527164602982598),(1845,1945623766286172220),(1846,19647332235249081641074710),(1847,11806208975237504303121),(1848,9187518998432538239112),(1849,1153058410181042407),(1850,140754200355045),(1851,1396146124611641369),(1852,1108007568553951367),(1853,999917328669024391),(1854,999917328669073543),(1855,11806353092075787255839),(1856,75264192600716641195188359),(1857,9187577559523157352663),(1858,9335137996365948010660),(1859,9445746397716004708505),(1860,1153058409308299399),(1861,9445872500154972758173),(1862,1153045214430625887),(1863,1950094376470724646),(1864,1616828004045307942),(1865,14093875475599671697463),(1866,11363757332347545362452),(1867,93091568047714663261249556),(1868,9482495732737499103368),(1869,8560257636834548449415),(1870,8560329692229227577479),(1871,138003609215111),(1872,115466288269738199998799927),(1873,9335065933273747693721),(1874,11806208975238779346969),(1875,1013428127148531847),(1876,11363739317949035880468),(1877,8892344075504718553248),(1878,477893217953014655491589079172),(1879,8302034745000006516893),(1880,1441187618913247257),(1881,170982179242088),(1882,1013428127551135879),(1883,8892362091551219982469),(1884,138554573168781),(1885,9003051565391755419781),(1886,8302025738900263403679),(1887,4612194981816908365865),(1888,1441187618913443888),(1889,15385107008019447037972),(1890,7674750867053080682629),(1891,8781695141207319584934),(1892,1396151622304178198),(1893,11437373174605322559513),(1894,111225344864158031679070225),(1895,111225344864159681416273961),(1896,1040449724912681107),(1897,75264155698215245596508328),(1898,1396149423549374502),(1899,107598678076773038303551493),(1900,64987400661665223802036359),(1901,7933005263191407755399),(1902,93091900318791571029205033),(1903,9076622340864584368191),(1904,10921224649951651635208),(1905,36574286156377731746750481),(1906,1108007568822427798),(1907,131407076245681),(1908,8892375602350102446216),(1909,11363716799951167463444),(1910,9335137994716412084412),(1911,7932955736241568268438),(1912,1008928926910234782),(1913,299616552193046381218226233373),(1914,123160269267102),(1915,1013430876397371487),(1916,30829748465705265861550086),(1917,11363433064927097757716),(1918,8080475631340185878675),(1919,96718677692073663508422681),(1920,8744801651410163278022),(1921,1040453574142902404),(1922,131957436039345),(1923,72241878047169870420320452),(1924,4503234731599910820776388678795406),(1925,3320765255824324354092),(1926,36574286156377731746750493),(1927,7261830578286269596025549368918022),(1928,1396180210076278806),(1929,9335137998564367016093),(1930,981889732597473426),(1931,1013429776953229513),(1932,123709689569481),(1933,1080990367828877417),(1934,77380587633871626241040558),(1935,14020088513049064284205),(1936,999917328065290393),(1937,421966752096624259329823143097241952206852),(1938,10957861432924002074662),(1939,309521584107501446457467330589),(1940,563016480854884414),(1941,11806208975238309601309),(1942,72846082459332233862955144),(1943,89464347758918368374235153),(1944,9335097462319832539309),(1945,1400686561704026167),(1946,73753035317191153793925269),(1947,1130538761300140182),(1948,1720497661390233703),(1949,40878608940755437874414784485063458950),(1950,76473819464168312482922665),(1951,1693422187489140777),(1952,623995533130310267332200112324),(1953,98966516703367),(1954,9335178538108174434461),(1955,2941237),(1956,77380144799411770892746909),(1957,1441187618913255455),(1958,1040449724912705683),(1959,9445818456958974550161),(1960,112163609419941),(1961,9335137996365679403184),(1962,9445818456959444263057),(1963,1616859344019447902),(1964,13208413752811003355174),(1965,255046176679795867854066466838),(1966,1396163716931960851),(1967,13577312602188096593959),(1968,126034501659974902867107860),(1969,113945243463828611120046100),(1970,6288235297788053268561628361850898),(1971,122060220457095),(1972,1108007568553853107),(1973,36574286196931572561330238),(1974,1040455223410417811),(1975,1040455223679312073),(1976,210014103625815),(1977,3505273228957730586668),(1978,37783101282017120587538480),(1979,123709689569425),(1980,122060220711091),(1981,9187491976835109413023),(1982,5792966772360890876038),(1983,141303955292272),(1984,36574286156377731746750489),(1985,30829305680793252013326340),(1986,16711491608),(1987,1441249191900184631),(1988,136900539498520),(1989,1697908740726382630),(1990,1441187618107940889),(1991,113945095885364726040289321),(1992,107598678058756990325727277),(1993,1842007985816510510),(1994,250083535267882063511752671273),(1995,8560226109437932413073),(1996,11806353092076257017881),(1997,206716307046501),(1998,4464580491880165728294),(1999,89464347903039054343864345),(2000,34156250045217882449068076),(2001,8782540869556344792471200375939080),(2002,33249260523574189116170278),(2003,37782732329121247551463465),(2004,4612194981814492127285),(2005,309518561313305554164793163820),(2006,34156176249234388490338350),(2007,4645201700444790253693602452676741),(2008,1400688211173105726),(2009,37783101291024319976538160),(2010,1035941177416278159),(2011,17531453733450004876681220),(2012,11363757363134139375652),(2013,1720442134777831503),(2014,97925795618181276881854485),(2015,89464348029149190027550728),(2016,210014103412795),(2017,8302034753246343700625),(2018,11843354688055209811990),(2019,9335178530961617551548),(2020,11806425149670295044137),(2021,14020088509751603486811),(2022,14020088509751603191861),(2023,756683909819277361),(2024,27203708975711765798461486),(2025,1720443784716410974),(2026,11806425149670295044141),(2027,11806479219254303899693),(2028,30829748429675369062522886),(2029,933444573054567718107344601165),(2030,63476924625512144645910558988810158120),(2031,222105711403052),(2032,15237519568823499931710),(2033,1153060607929049247),(2034,11806208975238779445265),(2035,1108020213407473814),(2036,13208620918393929523270),(2037,1396207697866973206),(2038,299616552525263421529548627985),(2039,299612923976687449788758859793),(2040,13208422760010325221414),(2041,15237519568823500128294),(2042,62870046294216368882516103),(2043,299616552193217536697978773545),(2044,8782570580117619737042018246213673),(2045,51509329277412593564895366843241381892),(2046,49183728006410635167164824635360559108),(2047,11806353092075787198481),(2048,9335115478367811158180),(2049,250091091644622525645348741157),(2050,299616552525263421529548595217),(2051,210015110160455),(2052,114852565098911131977130029),(2053,89464680084040120937947153),(2054,945862663575195233759448121438),(2055,14020088509751603200059),(2056,1720442135247331383),(2057,93091014645392451370721300),(2058,9335137992517053128864),(2059,13422567511),(2060,8892371098751414640836),(2061,9335137994716411928752),(2062,74357498236005667501957255),(2063,106115691372716),(2064,10920940892388331790341),(2065,1013398437112299536),(2066,11363487112520941248532),(2067,89464532510089730620424200),(2068,1720437186371239983),(2069,9335137992515777699993),(2070,9335079443514820132892),(2071,9335047906772287815708),(2072,77380144848953015792959657),(2073,108202919607636518030991401),(2074,9003096605238333579460),(2075,5132024103121443053809331965591684),(2076,111225344855152482161532969),(2077,6678446520544795213854),(2078,8892344063958235553945),(2079,9003096601389706879145),(2080,113945723119710775861354537),(2081,59243416400319521383055493),(2082,1819489987679658030),(2083,6198808639032118452264),(2084,77380144799400225215422617),(2085,344407298648360227072717044857660658319505),(2086,107599010140684363212816420),(2087,66497856775238581576958099),(2088,72845197060661489580671112),(2089,122113314206227216940310560),(2090,77380144857960215047700649),(2091,11363649248705133297709),(2092,1013398437112283152),(2093,436884901539864605),(2094,1720442135448633391),(2095,93091568245876895357747245),(2096,1000371018179327175831755169845),(2097,14094753691269427855407),(2098,13577312604388730609711),(2099,75264487748623469882228902),(2100,5111761501465224958596606862622853),(2101,8301958181607116439685),(2102,222660030251014),(2103,74357830281905344559308966),(2104,1121523316177797284),(2105,9445818456959310045329),(2106,9335137992517052792977),(2107,77380144848943670346776751),(2108,563003284097769503),(2109,626471413245747492230952173737),(2110,9445872502354197463197),(2111,121509458256004),(2112,8523422693281114529927),(2113,3023169),(2114,9076811514592211124359),(2115,1013431426824650909),(2116,123709890871453),(2117,279807697917532493240246542368),(2118,1720442132025958439),(2119,5111771407403501709985382984646788),(2120,1085493418036633764),(2121,86443915016481287933517846),(2122,810716658913517599),(2123,139103322218702),(2124,716158662817661060),(2125,1112516666678870180),(2126,11806479192865823432752),(2127,1135039063399170225),(2128,4169464109700120789036),(2129,158883322904620),(2130,8523220018653901873302),(2131,77380144848956864352297136),(2132,5192893615759873448193380253745328),(2133,11806425167262682431505),(2134,14093821435703147896863),(2135,37479061866046405432614940),(2136,1950094376470749206),(2137,6247269378149671555078905619709958),(2138,8458398706495535807934369781587988),(2139,1153058410315161801),(2140,1085494517682479270),(2141,851279296895164548),(2142,633898146418074599845939970182),(2143,309521886338974364512666509337),(2144,8560320698774204096645),(2145,609136625549358428175966994583),(2146,77380587593330981982445756),(2147,8855464099249048592480),(2148,11474383777786751598630),(2149,1396198901975277621),(2150,15237573608169663897655),(2151,77380587606848379209236637),(2152,1441187618040913952),(2153,287230501269316142261292228628),(2154,5213205739551393018564695593222312),(2155,76473745681695617137934504),(2156,604186074354943536044875063464),(2157,9335151509363181977757),(2158,945823066051981443245023961132),(2159,626473529050466816413817823404),(2160,9335174030110769086652),(2161,67102135271650004401569934),(2162,7416415363784491827345),(2163,279807698323486957053413761044),(2164,4868293345967529398097962876371080),(2165,19647295310230786880356356),(2166,34155880939180379420876841),(2167,819741997962616886),(2168,1400681613432176702),(2169,34155954856764911877791785),(2170,2515298598248603998718671251161132),(2171,37783101291024319976538153),(2172,9445746396615687774361),(2173,1764730586160950556006421274607620),(2174,5132024103121443053809331965591699),(2175,11806208974137992618001),(2176,2292162368747832821461460438949908),(2177,4949482416688578006461015777263749),(2178,227055459876915),(2179,1004404982089474194),(2180,136901479293001),(2181,8302034753246343667857),(2182,9187564039927510933664),(2183,13577348635934797389872),(2184,1139547610426384585),(2185,9445746389468392448153),(2186,14093821435702678134815),(2187,93393320049403090404974596),(2188,111225344864159680141066285),(2189,97019248719316160239206408),(2190,93091567993669817861308421),(2191,9187509983536231809157),(2192,5903647236803349586053),(2193,484581366593525060521805575663116125421614),(2194,945894393044345653132953894950),(2195,1139547611298930919),(2196,1035953269896061033),(2197,114912321380484),(2198,42041399413999077335795134928254083204),(2199,9445746396616425996447),(2200,9445872500154771439775),(2201,604187585659801015770146046120),(2202,68916667739741308687400985),(2203,1121530463808970977),(2204,900825484429361177),(2205,900819986871140377),(2206,14906410425564845744160),(2207,126034981293335217824931860),(2208,68009715161141307633746065),(2209,7932969249239809179798),(2210,139103322218524),(2211,1819489987679600669),(2212,2250741493063529701382),(2213,8560302670631463428232),(2214,96725429056282854917668884),(2215,13422485529),(2216,7563570437072225681452),(2217,35063018025749120331128852),(2218,51509349549918677013035279974718914564),(2219,1080989268317118505),(2220,14906410399176231034912),(2221,75566055071188231870718099),(2222,71939609662745419927773329),(2223,7674732831760427630725),(2224,1139543212379906212),(2225,257509664014224383754369138696),(2226,633901772974222031897009561653),(2227,11363649245956488470569),(2228,11363649242107862032389),(2229,93997782959210404992327709),(2230,633898146602645627224366383278),(2231,1035937872303808537),(2232,1085469776657350801),(2233,15237519568273140015145),(2234,14093861959301754970135),(2235,108203030288100962368938063),(2236,11806208965891655467037),(2237,287221736446443472858439196697),(2238,36573843384974869593858077),(2239,1720437186975457367),(2240,1044949476249731207),(2241,1860034479222349855),(2242,1441187618913386543),(2243,9445872508950931792053),(2244,1033125767164584837124),(2245,762601591532319595810621988870),(2246,287231407963689860433635999773),(2247,30829305680793253288534037),(2248,9187491980684071280797),(2249,14130768977492395434037),(2250,4169459609948045778975),(2251,75264709141078651300290758),(2252,517249969382001811664936694587247695388718),(2253,4501550553319099662398),(2254,563016481257619518),(2255,4021822604766240948252),(2256,8302034753246612160657),(2257,274853822103412251329483603998),(2258,549710363109187388973622886534),(2259,11437445226701668032543),(2260,138555311120570),(2261,210014103363639),(2262,4169428084750654242847),(2263,4612231017761222754396),(2264,9445746393866908999839),(2265,9445746397715266904224),(2266,11806425149670160539665),(2267,68010194889099754821902481),(2268,67103315912816914783772817),(2269,1121518367436062918),(2270,563016481458937918),(2271,37781330218940160975044630),(2272,74357793388417197140459718),(2273,616563963369035775440288284806),(2274,4612077867332318519313),(2275,5111771407403501709985382783303876),(2276,115465993139847419222679600),(2277,75264155693707798081274057),(2278,11806208974137992667153),(2279,1085494519158989007),(2280,11437445226701668032534),(2281,37781330218939061262123040),(2282,96718677764131257546350633),(2283,131406069620886),(2284,8560329707622524969126),(2285,11363757328497979400217),(2286,62870636635070971071570060),(2287,11806479192864883712017),(2288,1108009218089869462),(2289,9187564039927511089359),(2290,557138005042184775737797558404),(2291,11806208975237504294929),(2292,77380144830927622167199917),(2293,5050929130352703849242941070057670),(2294,121510666313934),(2295,5903665252851260653701),(2296,131402243891334),(2297,2535581005433407761607745259954193),(2298,37783211921949166198325279),(2299,11843318662559813140528),(2300,36876296250373396186456102),(2301,9445746396615687774353),(2302,633898146602654646518383493313),(2303,111234310031324049505558573),(2304,107598678099293235598630980),(2305,16624611785777595736539140),(2306,9187586568372283547841),(2307,562165247730153382641510577294980615340104),(2308,9003096602489420095684),(2309,8191322758108935544991),(2310,9187478468235585904793),(2311,563016480854868028),(2312,76473782561672966346342588),(2313,7933005262641651941521),(2314,13208765033582005379170),(2315,8855513641600037798089),(2316,7674750867053080682631),(2317,4612231011163213062175),(2318,123710025162956),(2319,8302034753246813462673),(2320,131957436039359),(2321,13423386765),(2322,9187519006128850935945)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695528,get4 s2695528 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695528 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a24157874f213d 0x3f7c27388cea13f 0x20643f687ef0c0e 0x2b344c88f711606) (w 0x489e3e988b710a2 0x396c2c984c11c21 0x396e2aa8df29c23 0x3b247b280e706c5)) (q (w 0x106c1a188c9117a 0x120c7f48d8aa453 0x5742c8858f0f32 0x179426785e29fd3) (w 0x1f0424c901c8bc7 0x2e6e2bb8b9a8bcb 0x1a22317c5770c5d 0x1f045f583832442))) (q (q (w 0x211e1c28846a457 0xa046428305070d 0x25ec91543058f82 0x14841df84d90946) (w 0x19343e08973070e 0x1e4400587b5069a 0xefe2bb80f50aea 0x48ae38d8e4509b1)) (q (w 0x19ac33384f708fe 0x1f045f583fb06d2 0xadc00487b50c9a 0x2fae2bb85750f22) (w 0x2fac1c183bf0d11 0x128a1dfc64d0f82 0x2f240ab84d912f6 0x25cc34483870a42)))) (q (q (q (w 0x1e6c1e387e30016 0x1f04326834d077e 0x48aa4bdc2b90f6a 0x3cd4335866709ee) (w 0x1f8c4bd884706da 0xefc3cd83cb0fc2 0xd3432687c1056e 0xf9c4f443bf8f6a)) (q (w 0x2ab453d43cb94a2 0x12e4423c63b0fc7 0x1cec41991c11622 0x46a426c85c10b8e) (w 0xe3c0778f350f36 0xb6438583710712 0x3cc4335866709ee 0x1f0414082bb04b6))) (q (q (w 0xefc3da834d0c9a 0x199c38592208b83 0xc141c382bb06da 0xefc3da834d01d6) (w 0x170434489730a42 0xdc21b6c7c10c9a 0x1ed412d866705b2 0x25ee5f18c3885b3)) (q (w 0x171c5ea912b108d 0x20cc3f28c3f09aa 0x3d4251879b12f6 0xc141c4838f02ae) (w 0xdb416c82bb20de 0x17044b986890a42 0x1f04004800b077e 0x3d63da834d0c9a))))) (q (q (q (q (w 0xdc415d85791989 0x128c79a870b09ae 0x1c12e90c10cce 0x41fc332436d8f6a) (w 0x2f5c38390df2422 0x16424f83050e76 0x179414289730d12 0x3cc43da834d0f82)) (q (w 0xefe07a800d0c9a 0x25ca24fcaad150d 0xa0464287370946 0x430479a837117ae) (w 0x19341df800704ba 0xaea1dfc7b5069a 0xb641b8871b07f6 0x19ac3338f3508f6))) (q (q (w 0x3412e90c106da 0x1a243438c85050a 0x1ed41a6864d0f82 0x1794006436d81ea) (w 0x19ac0178f350b83 0xd34326825b05b2 0x18ea16cc0f50f6a 0x11fc332874f0ea2)) (q (w 0x15e42e285bf09aa 0xe1c3f183c70f36 0x25cc02c8bc9071e 0x19343e085e5050a) (w 0xdb407a87b5069a 0xb6415d80f5001a 0x17142df863a878f 0x1d3c3a8879b09b2)))) (q (q (q (w 0x1f8c38d83c30e62 0x3cd41c7847b06e2 0x974860866b0cce 0x19343e082bb078e) (w 0xefc1b687b5069a 0x430425143bf85b2 0xc144b98059001a 0x19341df82810e6e)) (q (w 0xc161b680f5069a 0x40721b6c7b51c3d 0x1c6a1dfc7c10942 0x199c26c83fb0e62) (w 0xbc6c2847b06e2 0xf1e3da864d001a 0xf1c335825d0019 0xa0416c82bb1822))) (q (q (w 0xd343e0868d0d0e 0xc141df80f50f6a 0x1fdc38d43c78c9a 0xaec3cd828120de) (w 0xdc426c8c110ae6 0x19ac3338f3508f6 0x1f0416c800d04ba 0xefc07a87b5069a)) (q (w 0xf1c24d84950c9a 0x15cc5fb40f5860a 0x136423d866c8503 0xca16cc7b504ba) (w 0xe3451843058236 0x3d607a86c50d8e 0xf1e3f284d70e75 0x34622dfc1ff13b9)))))) (q (q (q (q (q (w 0x16ac4e645c5879e 0x1f8e6618ce48cdb 0x1fde27f84f91c49 0x211e5e482b90fc9) (w 0xede1c3834d076d 0xb943a184e7109d 0x2e8c6ff85110b6e 0x206c40c844f0f8e)) (q (w 0x2b3446e89771322 0x1e7c45b8b4710a2 0x213a4bdc3e10fa6 0xb943a085110b6e) (w 0x2394227881b1032 0x139c4ba8acd1302 0xf845d187d31bfe 0x28c64bb8abb0f3e))) (q (q (w 0x132a543c31b23bd 0x8ec48f4beb8aa6 0x75638b81d497ef 0x1c1c81a8d6b22c1) (w 0x1db47598bac8e2f 0x20ac73a4c118eee 0x1f1c71d837c9873 0x213261fc79f085a)) (q (w 0x483c3f6872f09ce 0x1fbc2db87d30f3e 0x2aec4c088e50fa6 0x1f1c4ba8acd12ee) (w 0x467479485110f3e 0x21360b484508e5f 0x1fb2642d1e11eed 0x33161f2844f0582)))) (q (q (q (w 0x106c1f38c2d089d 0x62e0c581ec985b 0x4832672c7ab224d 0x8ac6114d6b8c32) (w 0x2f8e3d88be29847 0x412270fc2272281 0x1e9c7e64e3b9062 0x3cd63dc91969d67)) (q (w 0x421266fc6c319bd 0x89c8db4fcd8ae6 0x41263d69204a03b 0x362a70bc6d91c2d) (w 0x209c8624d8b8f86 0x3b763d38edca0df 0x87279ec7871e79 0xd0c01d421d8872))) (q (q (w 0x10e610d8c0a8077 0x419a3fcc7f921a9 0x134c8e54c0b8c9a 0x36be3538daea0cf) (w 0x42fa460c69b1181 0x1aa41ed507f8f4e 0x35965a38d6487b7 0x2d52842c7b923d5)) (q (w 0x1ae41874b558f86 0x36c17c80cc861f 0x11d426540cd81c6 0x103c16881ca85f3) (w 0x8e471c440f8052 0x11d490450bf9062 0x189c5ab863ca18b 0x1a2417a89e0a1ab))))) (q (q (q (q (w 0xd4c77e50df8eca 0x42fc2de8b1e9dfb 0x7aa893c8310472 0x2dec60051418b86) (w 0x14a62a5852896f7 0xfac5d382c517b9 0x2aec4c088510f3e 0x11d426c519792ee)) (q (w 0x46a680c91cf1ede 0x46de53b86a51435 0x472e3ea85b70fdd 0x47ae7b78f192361) (w 0x3ac2719ce331e95 0x14027a5cce91626 0x72a902c0af0e22 0xa62904c5f10812))) (q (q (w 0xfb456a4d699ad2 0x11e43354ad58f4e 0x53c006520d8d8e 0xeec1dc8378a423) (w 0x19343638afa8777 0x2ac72d4afb8f7e 0x3a1e2f48e869cb7 0x445c00a80111b61)) (q (w 0x9ac4a68bdd0536 0x4612386490686 0x82420d80bb2021 0x95c89590de9b63) (w 0x19343df868704ba 0x1ed436190351c46 0x437e36b8e829c47 0x324a737c20b1cdd)))) (q (q (q (w 0x374a88bc6152366 0x32647bb4dd38ac2 0x8cc2f8912b8c8a 0x1534309863ca367) (w 0x16342a884a4a457 0x1e1c269863b1d3e 0x183c26c522d8f22 0x1d61098074a45f)) (q (w 0x22fa918c6e31d05 0x13bc3214dc79b8e 0x28dc56f52338c7e 0x23344cd8ac0946f) (w 0x266e20d894b128e 0x48d6108832105d9 0x404244cc6b31131 0x38f291bc6890e3e))) (q (q (w 0x1e5472852398fca 0x22c8f74e519d02 0x361c7df89c4a477 0xd247dfc31d0d5a) (w 0x34fa91ecd2506f2 0x13d46f5523f8e42 0x1c848fc52418986 0x230c1be524384d6)) (q (w 0x251c01d48c398d6 0xdec14d88c900d6 0x491634d8247129a 0x2d1c29a81090075) (w 0x23244a388a1118a 0x492625191c0a48f 0x3232925cb7d1dd1 0x3abc6e84c8d8d42))))))) (q (q (q (q (q (q (w 0x6342f485cea49b 0x49464728ffea49f 0x399a929c26b1f49 0x1c8475255906a) (w 0x19348e08def09a6 0x49662518deea4af 0x29ba92dc5d10a01 0xf3c59d525d8b32)) (q (w 0x2f748a483c8a4bf 0x482c86152618f46 0x15cc3df86190b2e 0x3e5e24a8f968b2f) (w 0x1f1c3b8876f1975 0x2b0a65dc26b1ace 0x2d748f34ac3885a 0x35b25aec4190f8e))) (q (q (w 0x35b63d086970c92 0xb6e16d84ff0e39 0x377a8efc32123bd 0x1b447154ddf8932) (w 0x22bc4768d6e9c57 0x1c94133867a9adf 0xf541a48e6c8e4b 0x40c61559030a4c7)) (q (w 0x325a8b8c33522e1 0x40c47744c97843e 0x437a818c4f509f6 0x1e0c51b50df8f5a) (w 0x11e404684ca946f 0x36e40468dd4a4cb 0x49444cf4dd589b2 0x499e27c80daa4a3)))) (q (q (q (w 0xf9418a8dd92011 0x20d473a4dd98f4a 0x49469288e92a4d3 0x3de07c80f70f35) (w 0x3c82609c0a91825 0x97a935c49b0c26 0x11d475b80e9207a 0x448281ec6d92122)) (q (w 0x1e14405526d822a 0x49c620b8840a4df 0x5600a801d122d 0x49ce4af82dd13c1) (w 0x1a946b38db506f9 0x2604466841b04d6 0x49de5c78e46a4eb 0x49e620c820116c1))) (q (q (w 0x355c1d9808923dd 0x148c7da51ef8296 0x2dae4128b6a9f6b 0x99446688a51ad1) (w 0x324489884d89ad3 0xcae195901aa4f7 0x19e293ec3ed1d51 0x4c4421527f8a1a)) (q (w 0x21041a483791bf2 0x74127888d1126 0x2d9432c8657057a 0x25dc4ba88cd1272) (w 0x28ba127c6491302 0x138c60a43ff87fe 0x9ac60891f88caf 0x39c7fe488d8836))))) (q (q (q (q (w 0x3d8444f83792042 0x236c46e88df1216 0xd0c20d86ad063a 0x3b5c29c80749127) (w 0xa6414f903904d2 0x48a4450893d12ce 0x1ab44498455173e 0x211442c82470f52)) (q (w 0xc741a18f95208a 0x14d2449d0ed0836 0x2334428837901ce 0x1c9c7d68d0d133e) (w 0xf447fe80750f96 0xd0c7ca904510b2 0x9a414f90ed0836 0x91c356831d0532))) (q (q (w 0x3d94579856e80eb 0x259c03a80032042 0x1ab410292291142 0x411442282470f52) (w 0x106c18e83431f2a 0x3eb203ac89321da 0x236c3938acd1a1a 0x370403a8455169e)) (q (w 0xf4482288930de6 0xc741a190ed1f2a 0xfbc26c40758836 0x1b0c1b643ef9f9a) (w 0x1094454436d8c9a 0x357242cc7db0692 0x30c10d81ed037a 0x1efc24a9276837b)))) (q (q (q (w 0x22a64128b729127 0x640988135106d 0x474c5ff8e6d106f 0xeca5b9c4190686) (w 0x365a047c17d011e 0x20642888b3120ba 0x5c2754c119562 0x31b200bc2c7035a)) (q (w 0x1bc449041ad991e 0x30561a5920289d7 0x37ba647c3a1145d 0x399c24a8781072a) (w 0x20bc1d586d11d12 0x1bc1924d978f76 0x1e9c3e98bae9bf3 0x3b5e1359244975f))) (q (q (w 0xb0437d8ed51bf1 0x253492380110536 0x91c34d893712a2 0x238a160c26b0686) (w 0x1d8a6fcc343248e 0x116421a843b0e16 0x10ee3a990d8886b 0xb02385cd071b85)) (q (w 0x350c53847538f52 0x2a0a3b1c78114ee 0x1d8c73387cf0f76 0x1d8c22387528ec7) (w 0x16743718a1b072a 0x1eec8244753905a 0x28fa6e1ca7114ea 0xeac1ca8dc30ea6)))))) (q (q (q (q (q (w 0x29e4647859d14c2 0x3b745c58f1e9dab 0xeb476a89cc9717 0x136427d91fc9dab) (w 0x3ba278fc99d1b2e 0x156c5be844500a2 0x3ff61ca8a3e9ec3 0x221c0fe90930799)) (q (w 0x232c4d787870f1a 0xcec22f8dcb216e 0x30042168e7708b2 0x38142928a030ed2) (w 0x16f42fc86e309b2 0x4434416855b0c8a 0x435c6f541fd825e 0x220488887cf1ec2))) (q (q (w 0x20b41ac87c503fa 0x44342ad83ab0dc6 0x81c6e38ad483fb 0xcec4d789e9020e) (w 0x29f4774876b00be 0x32442f784f509f6 0xd0c371812f03fa 0x29c4416855b0c8a)) (q (w 0x443432285bd1e3e 0x29cc371882d0ab6 0x29e476a89cd1ffa 0x7f653083ad191e) (w 0xd0c56a8af31ced 0x4bc76b8a768677 0x29c453a8343132a 0x2dbc22cca3f1436)))) (q (q (q (w 0x1184837445f872a 0x20b43e7445f88be 0x29c26e3c7ad0dc6 0x10b46274ed58f76) (w 0x27a4501810707da 0x29cc51f82350452 0x3b542ce8f1f8f4e 0x117c1ca8dc714fa)) (q (w 0x371e1d681fd14c2 0x29c453a87531e3d 0xeb4530845f14fa 0x7f651f81fd1b8e) (w 0x1f3c3ce84470581 0x29d4371882d0f76 0x1b8c416857b0ec6 0x371c53081fd147e))) (q (q (w 0x27341d583951436 0x7f653c8c8f075a 0x117e3dd8469216d 0x493a3a9c3431dad) (w 0xb8417947638c22 0x10ac174872d04de 0x9bc6af82f285c3 0x9be21582e90e5a)) (q (w 0xba673b88c71565 0x3d3424a92190019 0x48ec70d817c85e7 0x386e1c48a2e9b8f) (w 0x13122b6c3470ad9 0x33276ac05b009e 0x25e45d340cd814a 0x1b3424a8d1092f3))))) (q (q (q (q (w 0x135c2fb87189daf 0x1edc3cd471989a6 0x1e8c1f68978a093 0x32548438644a127) (w 0x480e41882351932 0x27a453e83ed1855 0x17448db8c2b8f46 0x480c51783910782)) (q (w 0x27ba90cc55b1dae 0x424c3e389df1ec6 0x27327b1d1290f46 0x1c7c57152298b62) (w 0x3d8c37787670f8e 0x17e43d18a7d2452 0x3b5c70b912915ae 0x2b5c30784d90ab6))) (q (q (w 0x28bc1c983912432 0xe241e0855b2406 0x1a4c6154ae39062 0x450c2e8858b1a22) (w 0x372c71786430c8a 0xe440038ae308ca 0x1c641c48a2f1dae 0xf04418855b2406)) (q (w 0x2b8e2d88a2e8e33 0x1912199c33323d1 0x2dfa2dec6430b7a 0x29e438c8c2b8726) (w 0xa143428ca28e33 0x328e38f919c8d0b 0x35647b1d1e109b1 0x37428a1c7c3121a)))) (q (q (q (w 0x1f0c0ab8c7b23c2 0x3f342ca84d8a3d3 0x32901c7c302be 0x2b5a901d20323d2) (w 0x480c61552198c1e 0x11943b352038e32 0x1cf427a84f70c8a 0x20c4777827f1daa)) (q (w 0x1e640af84d30ab6 0x1c448b644f59b3e 0x10cc80f84371b96 0x156c41884f50867) (w 0x134c219443789a6 0x1f9432790488867 0xa2471782b91c2e 0xe2477784d50782))) (q (q (w 0x20c42ad85750866 0x10dc006835302ae 0x55e1c887c30ce2 0x26044db88a51e5d) (w 0x38bc17f87c71cb2 0x10cc77782630512 0x341a985751c22 0x10dc51189d5048e)) (q (w 0x1a4c36c86cd152a 0xe4c3e1855b1062 0xe441c48a2f0f46 0x191411a8d468867) (w 0x1bbc27d8c7b2126 0x2a848fe9129001a 0x134c2ad83c1086e 0xccc12f9091145e)))))))) (q (q (q (q (q (q (q (w 0xe441c488310866 0x340278eee8713 0x2bfc6db8c7b0f32 0xccc80f8389092a) (w 0x35642ad88310866 0x1c649018c2b02ae 0x55e5308a7903fa 0x2e9c162c2c506b9)) (q (w 0x10bc598433387d6 0x17744f44389884e 0x10ce2d489cc885f 0x16a4539443794e6) (w 0x1c662ec8faa89eb 0x10c642a88d90861 0x278246cc82d0e75 0x288e38d82b50e76))) (q (q (w 0x30ae84e8ae91bfd 0x36de39d82b51b41 0x94c79e87171c19 0x385e02c81ee84a7) (w 0x38be868904522b1 0x2732317c62f09b1 0x2ea42c84e598736 0x36141a985751c7a)) (q (w 0x167453883bf1ab2 0x368401882b7139a 0x39d43a7883f0cce 0x1eb43dc83990736) (w 0x1b143268e2101ea 0x125423c91c69753 0x189c9344ed58c9a 0x2ea65d48f2f888e)))) (q (q (q (w 0x368279ec5771c79 0x1f4c602471b8e36 0x8c7298a709f57 0x26543d68479241a) (w 0x407e3268ba90d8a 0x407c0068b750b09 0x193436285e51752 0x47041c291d68b0b)) (q (w 0x38843dc868d16eb 0x280280fc6c50c9a 0x2732824ca19232a 0x147482491298b4e) (w 0x1c4c26c82810702 0x126c5e482b51b42 0x1c7c3d687b9203e 0x2ea4362864d1c42))) (q (q (w 0x273280fc0f50732 0x26542c2901f1b52 0xe6c51f8a791752 0x28fc5d48ce5147e) (w 0xd4c2ba8e3c8b0b 0x1b1432683bf1b0a 0x36a61c285929753 0x49222c2c58514a1)) (q (w 0xb5412f84d3000e 0x1ee4712907117aa 0x407e362864d0f5a 0x161651f83950b09) (w 0x1f4c3f689891f3d 0x1ae452883e1063a 0x28bc53e87a714c2 0x229487489ac9313))))) (q (q (q (q (w 0x1fb4602899103e6 0x2fa418e87d30d72 0xa44c489c91396 0x1e9c3268bd509e2) (w 0x8c7298a7d14f2 0x41c411f82d504be 0xe6c5178e250dde 0x286c07a87ad0d8a)) (q (w 0x20840ed4989872a 0x1c4c26c8a731397 0x26264c4849b1c4a 0x26243468b750d0d) (w 0x2626362864d0f72 0x2f245bac2b50e35 0x31cc24d84d90502 0x1eb43dc8381070a))) (q (q (w 0x1c3c07a86c50c9a 0x19343dc8d5908f6 0x20d21c0c9890d8a 0x1362387c28123c2) (w 0x2084539447b88f6 0x368415b87e51f3f 0x11fc2ba84f70f36 0xdfc387847b001a)) (q (w 0xe543d683bf1cea 0x391c1c0898901ea 0x1ee4343849b0d12 0x344a387c64d0d8a) (w 0x36845d482b51792 0x1b1432687ad0cce 0x7fc6f34ba981ea 0x3b9428e85f9140e)))) (q (q (q (w 0x29544e8831d09b2 0x2f2250fca1f151e 0x208438d91c1056a 0x475c5d484f7143e) (w 0xe04387871f1cea 0x1eb43dc839b1312 0xe5407a86c50c9a 0x3b0a1c0ca3f0b0a)) (q (w 0x346460288dd0eee 0x29441f087a7063a 0x28bc5718a1b14f2 0x2fa418e8cc68e1f) (w 0x27244eb89c31382 0x8cc538870f1313 0x423c34280df03e6 0x15e407c800903e2))) (q (q (w 0x135c29285270f36 0x37c41e3837f0706 0xadc1678c0b0e76 0x29f475c871b056a) (w 0x19343d687b91042 0x39d407a86c50736 0x265441a470f8dde 0x13dc3874a1f94fe)) (q (w 0x4ae09581748e1f 0x476c1ae83e113c9 0x2b8c0958875168e 0x8cc5388989145e) (w 0x7c402f80df03e6 0x423c07c84c90d0a 0x134c29285270f36 0x37c41e3837f0706)))))) (q (q (q (q (q (w 0xadc5e48c0b0e76 0x172c11f8031056a 0x1c3c86c86671b42 0x1ee450f882114fa) (w 0xe6c73a864d0f5a 0x3e607a83950d8a 0x2dd2095c7771bfd 0x11d450f8bc91042)) (q (w 0x31cc29080590946 0x19343d680f9070a 0x1b141cd839501ea 0x132c80f40f99cea) (w 0x19343d68bd509e2 0xb5412f80230d8a 0x7c683880f51c4a 0xf1e4ca882114fd))) (q (q (w 0x268466891c51381 0x3d2c50146859386 0x29441f086850e1f 0x18f404f821f0466) (w 0x38f42e685c701f6 0x3426c8b9b0aee 0x11d423c84930972 0x28bc32687ad0f72)) (q (w 0x15e4004908e8b8f 0x1c6c15b87e50f36 0x171c25184d309ae 0xdfc50f8a7d14e2) (w 0x1a243438285070a 0x39d41e381f101f2 0x19343d687b90736 0xe041ca80f50d8a)))) (q (q (q (w 0x41fa07cca3f0b0a 0x1c3c53841f18fa6 0x44dc5394285939a 0xe642c280f90f5a) (w 0x442453040f9947e 0xc7c48e900a86ff 0xf1e2108b688703 0x18aa2c2c5590c89)) (q (w 0x1e542c6859302f2 0x171e3dc8d43092a 0x31d42c787952185 0x27222e6c49b0c26) (w 0x22c2315c39b072a 0x4ac1b0468587ca 0x1a1e7208a1a8257 0x18540ae8c850c79))) (q (q (w 0x29443438a748e1f 0x28fc1ca80f91176 0x24761c78a2e90eb 0x29c243aca3f10ea) (w 0x8244f4437f86fe 0x27bc72089e49313 0x8cc7bb8644943f 0x42d44e5889d135a)) (q (w 0x40bc52789e714c6 0x26b612388210c4e 0xc7485a889d1131 0x26b40398a51228a) (w 0x216c00b49ad9042 0x46d406b8e2f0702 0x218c47082110a7a 0x46cc45188a1135e))))) (q (q (q (q (w 0x29c418e80731132 0x26b45718a5114c2 0x28bc41083c1048e 0x44448ab839b132a) (w 0x218e30a8e8a802f 0x273450d801714e9 0x28fc1cd88bb01f2 0x28fc1c7887514fa)) (q (w 0x29d48808a50802f 0x28bc0cf8ae31436 0xf7c52848a39cb2 0x5c1c78a2f1146) (w 0x28fc1e088bb01f2 0x5e53c887514fa 0x273c720899513b5 0x29c2315c9d30c56))) (q (q (w 0x368c31588758b3a 0x28bc1cd8a7901f2 0xa7a315ca3f071e 0x346422a8c1f04ee) (w 0x1ab412388dd113a 0x12548424277863a 0xe5452848a38da2 0x159a5baca3f135b)) (q (w 0x57404385191dea 0x38ac63d858d001a 0x12546cf8aff1ca6 0x2ea63ca87b90da2) (w 0x228c5d486471941 0x91c3d485a714c2 0x9dc49c8a750d5a 0x3e43388a1b14ea)))) (q (q (q (w 0xe3c51780171176 0x84c53c862b147e 0x29f213bcbbf16ea 0x28ba315ca751c82) (w 0x37245df48a38a16 0xf4420a8f949753 0x195c2394bd5868a 0x32162ce8e5897d3)) (q (w 0x2f7a650ca71147e 0x1bc43d289391576 0xf7c083910097bf 0x5c13b8a72998f) (w 0x9de3ca8afe802f 0x31746ff871f1171 0x376446e8991244e 0x404c1048b4710a2))) (q (q (w 0x1f4c1f087a9020e 0x32647a484d89173 0x38be64b84d899a3 0x1e0c0b18e478ec6) (w 0x399c85c8ed70efe 0x1c004882b0ab6 0x3b0e210844c82c7 0x298450189af0d66)) (q (w 0x6cc019823f14ea 0x11f426c85cf036a 0x274844863b0aae 0x33440ae81f30466) (w 0x25cc3988e010946 0x1dfc3c087830d12 0x58c52883e1226e 0xa3400387b901f2))))))) (q (q (q (q (q (q (w 0x1b2c415838f145e 0xe141ca839b002e 0x396487f89ae82c7 0x17443f7899111ca) (w 0x29441f0823d0c7e 0x7cc5e78bc48367 0x158431d86430ba2 0x1e044b98e010366)) (q (w 0xf843e98e8302ba 0x20ac1c78a2f14a2 0x6ce1bf80170d96 0x294453a88b913d1) (w 0x156c76b8a711cb2 0xe541c281630366 0x3e41c78a2f0736 0x492a0b1c0170d96))) (q (q (w 0x58c51f41b38ab6 0x6d63d28a7482c7 0x44da0b1c0f902c6 0x5c0b18a7d0f56) (w 0x11f61cc8a1a82c7 0xa120b1ca3f02c6 0x422445cca5119ee 0xe3c31d800d02a6)) (q (w 0x156c1ca839b1056 0x22e25e7c0590946 0x120426580970466 0x54c31284d50b7a) (w 0x128c2ad8bcf001a 0xe541cd882b071e 0x1cc463e80590732 0x25cc3448a7d00b2)))) (q (q (q (w 0x1ee407c87810f56 0xe1400b86cb02c6 0x28fc00b882b1ce6 0x1bbc5d2416394e6) (w 0x26445d18dff0ba2 0x156c5a3885111ba 0xa121c2c3e10fa6 0x28bc1f08ae31c8e)) (q (w 0x18961238a1a8947 0xf841c284a306ba 0x419c528855b145e 0x29f407c86cb0ab6) (w 0x1e743c1877f2222 0x29d400b882b1cce 0xe3c1cd837f01f2 0x128e1cc839514e6))) (q (q (w 0x474a45cc1ff21a5 0x3ac421088db220a 0x29d4501824703fe 0x29442fc83e11436) (w 0x1e0c53e8591160e 0x3e42518e830fba 0xe3c51787b902c6 0xe5400b86cb14e6)) (q (w 0x3e651f8e590732 0x3e20b1c8751cb1 0x6e46d444a39942 0x6e651f80f90f72) (w 0x104472c8ad91dfd 0x25ce2c883870bf2 0x28025d2d0791405 0x25cc894815d20f2))))) (q (q (q (q (w 0x6e4346849514a2 0x28bc3dc839b072a 0x1e143c18a3f071e 0x3e43c08e210e3e) (w 0x29f425180170d96 0xe3e00b8e730f56 0x38aa251c5a701f1 0x13643aa800d08ee)) (q (w 0x38841df8e450f0b 0x1b2c3dc87950ae6 0x31ec00b838f01f2 0x4824b9ca3f092a) (w 0x3468887550372 0x125463d89731b3e 0x5c1c78a3f0d96 0x3e42518a4f15d6))) (q (q (w 0x6e600b838f105a 0x28fc0dc839b1391 0x6e600b838f105a 0x298451f84a31cb1) (w 0x25ce42489e88947 0x2bae77f8b131561 0x186c71083bf0f09 0x2bfc28e858f0f2a)) (q (w 0x29f483c8a0302ba 0x1ee40b1849518f6 0x207c51f80f90d96 0x128c0dc8017071e) (w 0x2bfa00bcde5145e 0x1d546f840f99ab2 0xc0402781638992 0x5c1b98c732386)))) (q (q (q (w 0x208473241b98c9a 0x17c48fd43018f56 0x5f49368bf2871f 0x1e164168e728947) (w 0x1ea437883ed0fe5 0x20b620992628fe7 0x2f3e22782df0275 0x261c1318acd246d)) (q (w 0x2fce3e98ba31766 0x3b2263ec3a5145d 0x17e4091881d118e 0x328620d858d0b26) (w 0x1ee424a81210e3e 0x98c6e64cd1802e 0x33de7648bf50246 0x6e26d4c3ad1399))) (q (q (w 0xdcc3dc89e11792 0x39d4362864d002e 0x44dc3d783b09793 0xdf26e6c01706e6) (w 0x448a60ac379182a 0x1dcc3ec87290e4e 0x2b34586881d1af6 0x379646e893911b6)) (q (w 0x37c600b841b14a1 0x321e8ef9083190d 0x3fe26f8cda91be1 0x3e543804e018686) (w 0x213c4a982b1061a 0x16dc2738511119e 0x2e8c3f68b0f1032 0xac67008991133e)))))) (q (q (q (q (q (w 0x213e338871f24e5 0x27a2247c48f096d 0x286c1a18f9507be 0x8dc1178fcf14ea) (w 0x32cc8a282e6896f 0x3e541e783df22ca 0x12dc50d831d14ea 0x39d467287ab14f2)) (q (w 0x5c4108bbb0686 0xd0c3e982b0896f 0x19c4158c7a707c2 0x29cc25b8a7d002e) (w 0x286c7c289cd1be2 0x484478148cf9f0a 0x1ebc89b8a7892a7 0x233e53988cf145e))) (q (q (w 0xd9a723c3cf1ee9 0x40445fa872704d2 0x39c4858b47161e 0x236c46e8991133e) (w 0xc748ea8e0119fa 0x69c3d383430fa6 0x8bc207436787c2 0x1b1473a86670342)) (q (w 0x174451087ad0c9a 0x37fc3f78d4d0dde 0x28bc3d383e10fa6 0x463a0d0ca7d074e) (w 0x3b245fa835f20ba 0x261c4668851159a 0x3f41b381a11322 0xd0c1f087a7034e)))) (q (q (q (w 0x19c43e983a7145e 0x12dc53e88cf002e 0x36a44e68df114e6 0x39c4e241a19f0a) (w 0xd0c3eb8be706f2 0x36a40d08a5081cf 0x35a46a0918a8343 0x91c1a188cd10a2)) (q (w 0x254c0a28f02881f 0x1e540bc8592896f 0x1ee46a184951ce2 0x2d320bcc01706e6) (w 0x1e0473247d78296 0x1b4400b83731a86 0x111c3139254919f 0x1e9c5dd49538fce))) (q (q (w 0x88403b4b4d939a 0x2443ab80e280ef 0x19347138f3b1cce 0x5c1b987b90f5a) (w 0x29d436581a11f0a 0x1d5e4e680770442 0x38c87482cf21b1 0x389c79d8091074e)) (q (w 0x1ee43d6864d0d8a 0x6847c2801706e6 0x1d5c53a8bc3088e 0x1de4e680770442) (w 0x3ae2167c41b0561 0x399c1d385cb0e9e 0x172e362864d0f5a 0xb3419f83a70875))))) (q (q (q (q (w 0x32b405f80e105f6 0x1b1471385cb1e76 0xdcc3dc87ad0c9a 0x111c0d08f85002e) (w 0x1dc53a82211786 0x20d203bc9cd0fce 0x11fc83840e18e9e 0xd7c86688b6859b)) (q (w 0x28bc1a183e10877 0x6845e1801704b6 0xe9c12f447f847e 0x3e14166847f0b97) (w 0x172e7c285ca88ff 0x96c1ab85792471 0x5c1b985cb056e 0x41c212dc4d50016))) (q (q (w 0x11fc12d857998ae 0x5c1b987b91e76 0x1eb44e687e71f0a 0x68471386c50c9a) (w 0x11fe6568cc084b7 0x111c31380e10ccd 0x684713864d1786 0x38636287ad1cce)) (q (w 0xf84070823f0875 0x96c1d38a2f0686 0x27343f38bc3002e 0x11e47d740e18342) (w 0x1c6f78f3b0926 0x19343628e2701c2 0x3e1400b83730f72 0x26d2070c9cd0342)))) (q (q (q (w 0x1dc0708a2124a2 0x2f0c0d08f85002e 0xc412d4077969a 0x1d447338e250cce) (w 0x1b1432687ad0eaa 0x158a070c1a11c4e 0x389c28d80e124aa 0x29d43d6864d0d8a)) (q (w 0x111c0d0862700ee 0x1de5a687e71786 0x6843d689531785 0x38480b81a081c3) (w 0x96e1d389cc81c3 0x28bc83c82b113f1 0x38439f841b04b6 0x6847c280170ce2))) (q (q (w 0x46fc5dd40e19786 0x282420c82050272 0x68400b807701c2 0x499a03bc9cd1786) (w 0x2fc83882cd0ac6 0x7cc4d8823f0816 0x214468c8c4b17ba 0x32b40a3896b11ca)) (q (w 0x298c79d87cb000e 0x111c31383730f72 0x19343d68017139a 0x2a04713871f0d8a) (w 0x28bc3d383e10342 0x2f0c542831d04b6 0x49547c28077143a 0x2f0c3f384470c4e))))))))) (q (q (q (q (q (q (q (q (w 0x28140d08a810f5a 0x1cfc16740e180ee 0x30aa0a3c0170ce2 0x242c33380e70dde) (w 0x236c11f82450482 0x8148ea91d317fe 0x2a14070831d0832 0xd0c1f087a7028e)) (q (w 0x1934362825b145e 0x1dc50e8a810f5a 0x2f0c0d08f85002e 0xd0c12391d280ef) (w 0x39e20d801681c3 0x28bc03b8f850d0d 0x51e5e189cd074e 0xac44cf88e5179d))) (q (q (w 0x19c41f08e930406 0x1dc5e181a1002e 0x2eec6f8814714e2 0x49a45044077939a) (w 0x27e41d38a2f1c82 0x189c7c289c1141a 0x6845e187e7088e 0xb363788a20828f)) (q (w 0x106c5d78e7506ce 0x189c25b85f9106a 0x5c7c284470342 0x1dc5e183e10fce) (w 0xb48388a1e8877 0x49b40be89df005e 0x7cc2238f850106 0x20e0d08bc3041e)))) (q (q (q (w 0x5f4012802320e1 0x22d47208115136a 0x52c21d8083134e 0x8540f980771f0a) (w 0x28bc4e68bc30342 0xac4517407784b6 0x275c512841b074e 0x5c338814700ee)) (q (w 0x28ba03bcbc31f0a 0x2f0c00b8671059e 0x300a041cf85144a 0x1f4c73a8367059a) (w 0xf843d388350836 0x189c1d38a2f0106 0x1f9c00b8f85088e 0x273403b8bc30342))) (q (q (w 0x1dc84a81a080ef 0x48c7f540839786 0x20a0a3c5930242 0x2ed422a4083874e) (w 0x3e1404189c3063a 0x2f0c10280170832 0x350a041c0770342 0x96e00b837304ee)) (q (w 0x6845e187e71e5d 0x2a5c0708bba84ef 0x20c4eb8a2504ee 0x3e1403b8419040a) (w 0x1de5e181a1002e 0x20e6c190d112bd 0xe9c51782b11435 0x2f0c00b8f850ce2))))) (q (q (q (q (w 0x273403b8df10e7e 0x31cc2058a0880ef 0xddc1bc82630246 0x233456688190eee) (w 0x422c4b5896103e6 0x111c1b986b90522 0xc742a185210836 0x1c7c00b8bc30342)) (q (w 0x17f46ab8a6281c3 0x102c00381f3169e 0x193436290c31bde 0x150c0708a671402) (w 0x111c1b987b9063a 0x2f0c00b841b1f0a 0x1484292871f0342 0x16642c78a1c81c3))) (q (q (w 0x286432686c52186 0xdcc3dc80e11442 0x14940d080171f0a 0xb4c59040e18a42) (w 0xc2c66180dd078a 0x17f43eb8a8481bb 0x283420581f3169e 0x13c00380dd0a86)) (q (w 0x1b1463990c31bde 0x2a945128a970c9a 0x149c290851b01c2 0xdcc3dc871f0e62) (w 0x106c03b8f85088e 0x27340d08bc3002e 0x389c53a40dd89a6 0x36da06ec1a101ba)))) (q (q (q (w 0x29f438980e199ca 0x1dc7c283a709b2 0x19343d680dd139a 0x68453a8e270d8a) (w 0x9de7ff89ae81bb 0xa460d0901714e1 0x19343d683a701c1 0x431441a40e18d8a)) (q (w 0x6e429084d917c6 0x1eb43268e271cea 0x111c0d086271f0a 0x37453a86d11786) (w 0x330c45a8b4e81bb 0x17e408e8b1b1cba 0x2dc41ab80f301da 0x2f0c20d86271c7a))) (q (q (w 0x3dc9108a1b0e3e 0x1fec00b83730fbe 0x1eb473384d701c2 0x33945e483070572) (w 0x37432683a714fa 0x3e144e680770f72 0x3b60d08a751c4e 0x36482d82211405)) (q (w 0xa40e4856713d2 0x483423c802d1f5e 0x3b42bb8ab5001a 0x3c1407b87fb060e) (w 0x1f7c07087f91792 0x12645178a7d19ca 0x1ee473381b9074e 0x1dc7c2862706e6)))))) (q (q (q (q (q (w 0x135c4e68bc3002e 0x19343d680dd09aa 0x68453a8e270d8a 0x193426a90368053) (w 0x4974544402d8d8a 0x273403b83a7005a 0xa492c80070342 0x135c53a864d0d8a)) (q (w 0x5c1b98f8501ba 0x43f41ab40298f72 0x3394140873b0572 0x37426a84d70f72) (w 0x684713864d0f5a 0x3e1400b83731da6 0x273401486c5074e 0x3d44712402d94ea))) (q (q (w 0xb441a874f0cce 0x389c0148ed31cea 0x29d43d6864d0d8a 0x5c1b980dd09aa) (w 0x111c0d086271f0a 0x1dc53e40299786 0x1ea43008de4805b 0x81422a83a7145e)) (q (w 0x5c5e181a10832 0x286a06cca030052 0x3e145e180d9063a 0x1954258829e81b3) (w 0x298418e85392072 0x237c470889f12ce 0x68420c820508aa 0xa450d831d002e)))) (q (q (q (w 0x3645018bc31f0a 0x455c3558a1881b3 0xa43288f8501b2 0x339453c802d19ca) (w 0x339453c40d9805a 0x343459840dd805a 0x1bcc20d8e370df6 0x242c566896b2072)) (q (w 0x226c45283dd07a2 0x2f0c18e889912b6 0x1aac0d08539002e 0x29847c28a1b0052) (w 0x5f4517805f01ba 0x3640a58219074e 0x6040c28f6481b3 0xd241e9885910e2))) (q (q (w 0x40e43798fad09a2 0x242c56689671a1a 0x1c9c46d88dd11c2 0x83c84584550e52) (w 0x15ec00b841b13d2 0xa435581a10a72 0x36406e8bc3063a 0x3665308f851436)) (q (w 0x1d3432c85332005 0x35ec7d6876d0ee6 0x24e44b38d0d161a 0x23843948727159a) (w 0x11545a788db11ba 0x27a2070c41b063a 0x455c0d080e1041e 0xb467280290ca2))))) (q (q (q (q (w 0x3b65e1801701ba 0x28bc1a18afd13d1 0x3b42fc84b70232 0xa40d080d9002e) (w 0x3b606e8bc3063a 0x343471b84e51619 0x22dc45e8acd127a 0x2f5487685350bf2)) (q (w 0x12dc1a187a9048e 0x3b408b8115145e 0x36407e80170836 0xa432891570342) (w 0x2f0c18e802d19ca 0xa447c28a1b01ba 0x1d454240d9939a 0x2bcc7644075943a))) (q (q (w 0x5f41e7812306be 0xd0c11580912096 0x38206ec5eb0fbe 0x3dfc4d786ad042a) (w 0x171c03a8a1b0bfa 0xa403b81a10c4e 0x5c1b983b119ca 0xd645e184471f0a)) (q (w 0x36436887ab1cca 0x42847bf40ed805a 0x1d426c82e309b6 0x136203ac41b1a1a) (w 0x2f741e8807502f2 0x23345a3899f20ae 0x5f40918ec9118a 0x194403b81a101ba)))) (q (q (q (w 0x399401487a90686 0x8ac048854919ca 0xb43d583b101da 0x5c1b980d90da2) (w 0xd645e184471f0a 0x1a2c24c8f7c805b 0xb203ac09102ee 0xa432880750c4a)) (q (w 0x5c1b983b101da 0xd645e184471f0a 0x27a2016c0d90da2 0xb45e38247231a) (w 0xd0c5e181a10836 0x2ef401487a9002e 0x3cf2016c59d0053 0x136400687df069e))) (q (q (w 0x2f245f182830e6e 0xe943268e272182 0x208453986d119ca 0x142a03ac7af1cce) (w 0x286c5398075005a 0x399c1d280291042 0x18bc15d40758f5e 0x20d41b690c50e66)) (q (w 0x348e1834f0a42 0x1ebc00b83730f72 0x1b4432690c10742 0x1dc24c81b880ef) (w 0xb450e850b1c4e 0x399c1d280290c4e 0x28bc03a87af0da2 0x1b440dc8e68805b))))))) (q (q (q (q (q (q (w 0x19341e78cf280ef 0x136c10f8c310fda 0x3dcc501891b0d12 0xd041a482630e3e) (w 0x41743018607180e 0x3c441bc837d1032 0x242c5668c211576 0x1f4c09788db11ba)) (q (w 0x280a06cc8490836 0x2b400640dd962a 0x37461881890aa2 0x42240e581c51d72) (w 0xbb47e481f3079e 0x124c24c884901b2 0x36618e8b150836 0x26ba076cf191a21))) (q (q (w 0x1c7c2fc8b4f0422 0x13c6f581211d5e 0x346f18f1900f6 0xa410f818d01da) (w 0x3de00b841b0da2 0x3da06ec31d01b9 0x488409040f78312 0x12c027906703ce)) (q (w 0x3b46f18f19009a 0x391c53a41178da2 0x1d8c08b884919e6 0x1e5406e821f01ee) (w 0x1dc842878f0f2e 0xe94014801701b2 0xe8441a8a7114fa 0x1ebc73387b90da2)))) (q (q (q (w 0x36618e8a2f00ea 0x308446d83cb1f91 0x466206ec41b025e 0x2aec788837920ba) (w 0x236c46e890b159a 0xf2c20d87d3089e 0x36406e86030c0e 0x1d453e83a1063a)) (q (w 0xa45178a71025e 0xe845288a79002e 0x28bc1d28a1b145e 0x1b4403b8dea81b3) (w 0x3644158a7280ef 0x28bc01687af1cce 0x346dc8ed6805b 0x56c0aa8619106a))) (q (q (w 0x1d54466814681b3 0x3bd45878077133e 0x29f42fc86d1106a 0x163406c8a070832) (w 0x12541b98d430f2a 0x5c52a825b0f72 0x3762858a1a81b3 0xdcc769857b0052)) (q (w 0x37a07bc3a5002e 0x45e782873b060e 0x38a415182ff01bd 0x13404b81170242) (w 0x38ac264807709f2 0x173431b863901da 0x3dc06c91371ede 0x125412d87950b1a))))) (q (q (q (q (w 0xdcc03a802d1a86 0xe940148167002e 0x1ebc36883a11cce 0x131a016ca2f0f72) (w 0x28a203ac499195a 0x8246014077a08e 0x28944ef87a50de2 0x36650b8a21142a)) (q (w 0x1de06c8077142d 0x37206cd13514fd 0x37453940f78af6 0xe94362857b145e) (w 0x29ca06ec029145e 0x37406c81178b3a 0x1b1451783a50052 0x3762d0802881b3))) (q (q (w 0x51e016811d94c2 0x1bc42f787f113d1 0x5e62e88a7509b2 0x44aa0c2c2330b09) (w 0x5e453e418d8466 0x487a0bcc0290bda 0x30c40e141a18ab2 0x89c0bc91a08373)) (q (w 0x478450185f909b2 0x3efc09181291af6 0x2b3444f8d25247a 0x367446d88df1216) (w 0xa403987b905da 0xc7453a80170836 0x46c05281b882f3 0x422430a8d570342)))) (q (q (q (w 0x8240ff89e91406 0x29e4014817903e6 0x1bbc8fb82ec82f3 0x2f5c48f880503e6) (w 0x1cdc27e8a7d1042 0x230c1318ae70e3e 0x184c3c8858f0246 0xa40bc8c750936)) (q (w 0x29d400b841b0f5e 0x2f20bcca79063a 0x35ec094851310ba 0x3efc91e80d51076) (w 0x227c4308d251b0e 0x9a4132890b159a 0x367446d88df11c2 0x26bc108853d246a))) (q (q (w 0x29e453a831d02f2 0x29840398a710836 0x1b1434980170052 0x28bc016814714a2) (w 0x28bc1d28a1b01b2 0x298406e8a70817b 0x430c2c740d5805a 0x97423d907081b3)) (q (w 0x2eac42389e081bb 0x20341a785751c7a 0x17348f080dd001a 0x1ee41d2801706e6) (w 0x27820a3c64d1d02 0x38f442387e50572 0x34847834f09aa 0xdcc3d792570c9a)))))) (q (q (q (q (q (w 0x288a0dcc7b9002e 0x97406e866709aa 0x3a040a385890372 0x193441a92570b9a) (w 0xe9400b83730f72 0x27a206ec7af1cca 0x5e44d78a75190e 0x1dc5288c1b14f2)) (q (w 0x5c1b98a7d0fa6 0x159203bc029074a 0x51e61881c3014a 0x2740e583690609) (w 0x51c0d084ed09e6 0x4224424821f0c7a 0xdcc2e6861500ee 0xe940148167002e))) (q (q (w 0x1c06e8a610f72 0x3db40ad800d00ef 0xe9406e80f714e6 0x47cc53a409d8052) (w 0x106c0bc89af1406 0x29e41d28a1b002e 0x28943558a20828f 0x51c5284179a2ae)) (q (w 0x3dc53e8a73013a 0x298406e81790052 0xe9401680bd01aa 0x1dc8f2409d945e) (w 0x20d40a385cd1ca2 0xdcc53e87af1cca 0x3740bc87b9002e 0x27452883a514c2)))) (q (q (q (w 0x35451780bd005a 0xa40b3912880ef 0x249204ec02d14c2 0x27453940d58fb2) (w 0x28bc3d78e651042 0x28bc1d080bd00ee 0x2765c780d880ef 0xe840b38dcd14e5)) (q (w 0xa46e483a50052 0xb603b8a2f005a 0x1de362864d0af1 0x45ea05ec7271235) (w 0xf447ec40d987be 0x1d042368dce81bb 0x18b426388c50e86 0x328413182a517ce))) (q (q (w 0x191c1098cd10836 0x421452883b10f2a 0x1b4473384951046 0x1ee45388a791b92) (w 0x1eac00b834306e6 0xa40b38359132a 0xb43d4865119ca 0x399436983b081ef)) (q (w 0xa40b3801706e6 0x51e3d5802d06b2 0x3e0a0bcc3d117fd 0x2ff40928109048e) (w 0xd0c20d8e6d17fe 0x169c0fe41a18f52 0x70e84b86448373 0x79e11d8bf71eee))))) (q (q (q (q (w 0x41c57191451a71 0xf3c5a3853501fa 0x3354805895b113a 0x1cc12381e7135e) (w 0x1b4c53081471436 0xc0488888210d26 0x29c453c8a731396 0xd644ca80170686)) (q (w 0x33940148167005a 0x39da07bc0f70ca2 0x37220a3c99f119a 0x33944ca8a71242e) (w 0x29cc713802902ce 0x3dc53a86c50602 0xa942648dc8842b 0x85424d851b18e6))) (q (q (w 0x208c53983b11c4e 0x29d43628e750602 0x5c1b980f714e2 0x59c0168359132a) (w 0x8a488b40f78052 0x489413c8162842b 0x12547698b1115f6 0x39d4368801706e6)) (q (w 0x13c462d825e82c7 0x1c6c6d0847500ee 0x20d41d58bc9056a 0x1b4407b802d06b2) (w 0xa0673a864d0f5a 0x39d4368875b1c49 0x1eb43c283b1244a 0xb41ac801706e6)))) (q (q (q (w 0x39a2141c02902ce 0x18ba148c4b90eaa 0x11fc0068c1906aa 0x3aec81f82830522) (w 0x1e148628e450762 0x1eb43268e750502 0xd640b383730f72 0x1b440148017005a)) (q (w 0xa0e00484810503 0x394a148c8750051 0xa8e3688d23054a 0xa8c148c29114e5) (w 0x59c00b83730762 0xa8e01683590052 0x3034158c2e91405 0x7b40798c48859b))) (q (q (w 0xc1c16681950c3a 0x5c3dc8e2111b2 0x29f42bb802d0052 0x42146a18a7301ee) (w 0x1e141d5845d08d2 0xdcc26c82830546 0x399c3688281002e 0x18741668a7c81e7)) (q (w 0x29cc71088d9060e 0x47046a1849902ca 0x1e141d5845d08d2 0xa40b3801706e6) (w 0x1b443dc80f7005a 0x37aa079c0f31cce 0x5963688f350eaa 0x5940f6c4950521)))))))) (q (q (q (q (q (w 0x399c14080f7106a 0x11fc6f740f381e6 0x20d479a83ab0a36 0x399c0798e450926) (w 0x3dc00b83730f72 0x120403a40f38da2 0xa943464075800e 0xa0403a8def02cb)) (q (w 0x1b443dc801706e6 0x163430c81608507 0x136414882a395fe 0x146c1418de30012) (w 0x5c1b98f351bd6 0x1d43c1802902ce 0x1ee4368828101e6 0x1864158407583da))) (q (q (w 0xa400b8a7d09b2 0x14642fc80f7005a 0xa4424a858d1bd6 0x1e5414086d10f72) (w 0x3dc53e407580ea 0x7b66f4862081e7 0xa4469182a51ce1 0x2040f6428180ea)) (q (w 0x39c457f858d011a 0x1ee43ca8291092a 0xa0403a84d509a6 0x1f4c7998ec883db) (w 0x13bc0ee89e88503 0x346888021003e 0x18843e98155171a 0x39c404e8463009a)))) (q (q (q (w 0xa4424a88cf04b6 0xb41a183730f72 0x134c3688029002e 0x7b4079807509aa) (w 0xdcc0f683b114e6 0x5c016835902ce 0x20ac82a40758052 0x1c7c1858a791436)) (q (w 0xa4097828119fa 0x3dc53e82cf07c2 0x29c43388017005a 0x694140409d80ea) (w 0x2aec46d909d0fa6 0x39c44788c51216 0xb40148017025e 0x27453880f714fa))) (q (q (w 0xba44ff409d94a2 0x33448dd8f6d0bf2 0xa940408795001a 0xdcc89b83b1210a) (w 0xd640148167002e 0x378c07b8a7d005a 0x1d47b780ed02c6 0x39e368809d092a)) (q (w 0x39c3c081651a85 0x58c7b780ed1bc6 0xdcc3dc809d092a 0x27603a86d1002e) (w 0x39e3138f1f14e1 0x3ce174860914e1 0x1d8c0b1cf170c89 0x25a41f689e92112))))) (q (q (q (q (w 0x3cc53a8a031436 0x29f4014802d01ce 0x7f473a8d9701ee 0x124c3c1877f0952) (w 0x5c1b98e891bde 0x399c3c087b90756 0x1b4403a809d105e 0x248426e874c80eb)) (q (w 0x39e0fe8a4e813b 0x3ce01480751b91 0x286c1d58ec914a1 0x5c0168a6100e6) (w 0x242c014817100ea 0x3dc53e8ad5116e 0xa400b802d0686 0x1f4c6a684aa82cb))) (q (q (w 0x15a4220913714f2 0x355c583800f0f06 0x4940968a030c2a 0xa433881230252) (w 0xb43d380170686 0x29e42e887f282e3 0x18fc53a8c1b048e 0x185473a8a1b0ac2)) (q (w 0x26bc41783ab2362 0x7d41038a511406 0x5c40ba81f30412 0x5945398a7114c2) (w 0x214449e88771322 0xfb445b88bd117e 0xd0c0798a7d15aa 0x41c03a80f7002e)))) (w 0xb2c02d0052 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,220453289377796),(8,287233524986002379870711488553),(10,36574286156379930770087941),(11,16711999542),(19,544755279439118145865691381904),(20,16711999512),(22,16711999540),(29,886454532439467932373360123908),(30,436884902009806879),(31,108202698242201285311119367),(32,1153060607929073883),(34,13208337187768711176199),(36,130868802688602808906743815),(46,72240955565824604694970503),(51,89464347903039054343880711),(58,16711999689),(59,9187577554025397723300),(60,8523364128893101547655),(65,53171655409929211629861870899390914592),(71,5030513005693466192156705556693137),(78,61151708623732123861249260337978802217),(79,98966516727957),(86,71334740861516989435453573),(88,1720442135448510495),(89,130302598054029),(91,5801001902343641559859117187842065),(92,36573843258872979710517265),(93,1724914395572043808),(94,37783101327077308130345006),(101,4503205020737253030085446568378502),(102,4219251277218595687711611131314309),(106,37178011155901248191430686),(108,35061247124807245331931161),(110,2068966730215651793863039443591174),(112,2292169807269766153997007519555616),(115,1121506265894813760),(116,72846340956972236735357093),(118,8560302679977648242821),(121,16711999585),(122,127008962437301),(123,16980582631),(124,8523364151435908800644),(130,19647295278696244109811718),(136,99516071190662),(139,15033098265),(142,136904701444183),(144,1071984270166769830),(149,7708078258235046549356053585633300),(153,1787976884513071108),(155,51177630844839428400516100105909190662),(157,71946534327728328561881216470743367720),(160,87421443301508),(161,100615582834820),(163,1724908897409687577),(171,8301904128510815764552),(172,100615985488004),(177,77379554481081215094431904),(178,136904700510237),(188,287221736446438968159098896404),(193,23576857594774246954082331),(194,9445746396615486447761),(195,26125390024826175387184786943403835493996145197060),(197,67102393593621030745907342),(198,9445746396616157536401),(201,711647910324084761),(203,864777999537676313),(208,138851988525694871322710655345846546276358),(211,309519164374105167747145441300),(214,115465624150917801633890374),(215,589388335077722505852585262766898217631748),(217,633898146455049152787792527496),(218,15301845109),(219,74356280566225577106915463),(220,1121502417604321305),(222,4888610422728648514998616997470353),(223,66800826099900788803485832),(225,9445872500154033619104),(234,9445872497405053116589),(235,17531416839961858464342022),(236,1720435536634175550),(237,1153060607929049303),(238,67405731857672160349945996),(239,67405731727066671241920652),(243,77380587521267341570089105),(248,4612172442924828844057),(253,711654512695975969),(254,136902150586440),(257,4612122903329062166566),(262,1153045214430617760),(266,9445746393866707673247),(270,67103315957858958371430554),(280,62569032400989367489888392),(295,34437925919850179349445424869500092728996278894623),(297,633901773675301928533071823017),(310,108203325431501441642864647),(311,128462463042699176935047215),(314,8523364151435908800665),(315,11806564778851130859561),(320,4612181450124217982998),(322,7895918115860085481532),(337,334876234950961818386421260202835061129350),(344,5829734128926377549849),(345,220455974060076),(352,2353036843725960079999665409695769),(353,881448370804924729786653712429),(354,11363685274753373151252),(357,77380587593335930254500013),(359,37783064393032572460245033),(363,103916332499085),(364,76473007717344430653874309),(365,138554371768461),(368,1052357243690878499665100554287),(371,633901773675297423283573186764),(372,4612109387032487518233),(375,886461786031288140784654999584),(376,77380587593335931865243849),(377,69823399119555766512722052),(379,105015240130715),(380,8560320688878868045960),(382,8302025738897511932049),(385,549707643026093256057979797638),(391,980559736458795251114854268969),(392,33248928320056223494045713),(401,33852062992223840661471248),(402,33852284393686771224117264),(405,9335137994716411928769),(409,114859316620755654112813076),(413,4611933745546032029721),(430,1387141674136010772),(434,14130714927699797540944),(438,1085494519158710445),(439,626468994951359375908892221589),(447,136903560593591),(448,279807093712908614959100010513),(450,51346624230808135353569144614829957173),(452,3320765255824324263967),(455,9445872500154033217681),(475,5030646706240392600735480630411414),(477,1396149423549374486),(478,130870721258093759498174490),(479,8560329705974398378119),(480,139103321989303),(483,63477857623784878031817731975986577439),(484,11363739315200122454036),(485,105563586273341),(493,13909408048058460839965),(503,9076811512392852275335),(504,2324564503104732889116),(505,37479061866046405432672284),(506,37478951172067865758367772),(507,7748474768760792842387),(508,103915996954781),(510,139100905914525),(511,139101174472756),(512,9445872502353862172860),(515,9445872508950931742894),(518,115465624137407002751516710),(519,1072087509819083444718221467677),(526,1441187618040832017),(535,85770296369245),(536,19345137664825822487609374),(537,10201538657),(538,633898146455071686178689769631),(539,15033630841),(540,67102135271649454511538321),(542,105015642783903),(545,105565935550622),(546,1035950524204638342),(549,500937686014194698329746387982416809009185),(550,2109551357672841624852033526038545),(553,9076811512392852299977),(556,626466576546146664010962346009),(559,9187509991233014997153),(565,9445602264932790042685),(568,255046176163273525740431646761),(573,1031444175261311109),(574,16711606312),(575,74357498236005668173193351),(581,31133160660864922755940356),(583,446504633550722663928413208842008329781254),(591,136354475982934),(593,48362825751357528080531601),(598,111225344864159682556985361),(599,1022632168259496368033604354070),(601,115154243070420634778779670),(602,549495783079452719),(603,1040453574142926980),(616,224306412503116),(629,881451091072486303439392251945),(634,15033376793),(638,37783101322570960462135344),(642,13208337187768711651407),(643,13577312602189103489072),(644,13577312604388730724400),(647,15054263590886797008958),(650,122060220588179),(651,1035942826683719814),(654,1108005919286091926),(660,72846562295392469364818062),(663,1153060606586691772),(666,11363649242107862130708),(669,16643596313),(673,495449289687171103),(676,8560329695528098078856),(694,126035018222850515277357075),(695,11363649242107861958661),(696,1801492083522560018),(704,4605525852907653741202617226711445052175040516),(711,122060220711062),(714,1013428127551529110),(715,574474002033413920233933308063),(728,85765463941141),(733,8518839840797944699027570823626778),(734,1153045214363517088),(735,5829873724570430832665),(736,70126220951334574932246660),(738,11806767449630455439392),(752,3542193746400837730332),(753,1567320846489067548),(754,8560329705973458854023),(761,9335083938325132976273),(762,1008928926910218396),(783,13208364209366676987945),(785,4464580473187998277652),(789,9298185895991423967273),(790,2398324455052759318560),(800,76473450434700800018735264),(805,1085491219885859022),(811,14020088513050675093573),(813,107598714970261185723138084),(814,107598678058758090038738980),(820,1062977070777794724),(822,10201538633),(823,767540355810700743991263117318),(831,37783101295548810861723686),(832,11474437830878757224508),(833,2398346975799809458208),(834,15089999637986056552494),(837,8560316181430479790216),(839,1035953266741813289),(844,255046176679795871702692831273),(855,125357748330601),(862,9445746396615688069273),(863,116010960257179),(864,8191322730618124664967),(893,1396146124611772457),(898,37480722248663321169739820),(901,29319956349332572229263364),(903,609134509523296185109586370705),(906,77380587552798587014054061),(907,76473561187227784720392392),(908,37783027504065619404734508),(914,108203030288100962167283753),(919,309521583959927514208957612092),(922,77380144848956864553672879),(932,10201538647),(937,31133566345106709893292054),(945,9224385467181551575197),(954,9445872506202152771745),(957,3320765255824928448516),(965,13422764057),(985,9445872497403442348204),(996,68010194853064910488985750),(998,8052884153005523859052699559600149),(1003,968387732626989209),(1006,1139547611097530583),(1009,1080969473349263401),(1013,63140865403076393025513981398514876462),(1016,309519165960660268822827343897),(1018,14020088505352482988085),(1019,1121523316177870989),(1028,1153060608667254972),(1030,67103316016415098771914884),(1031,9482765964655509372982),(1046,4611978784842451255318),(1051,16624095218389588881104917),(1052,1396146123605008409),(1053,216055242866692),(1054,218254266122244),(1055,9187541525778134745284),(1056,213858904293420),(1057,222652312633348),(1058,3318039),(1060,99516339626118),(1061,126035128903311657187844116),(1062,96716463925156080141918229),(1063,334876401347877432961891086872257755562028),(1064,3547445),(1065,1391642524783001622),(1066,216057927548972),(1067,111225344864161882050388047),(1068,1878034033922203674),(1069,3318029),(1071,13909394532861196697679),(1073,9445872500154502996125),(1074,3547409),(1075,299615645498825792032900194333),(1076,3252501),(1077,212942311368808125136680042500),(1079,3514653),(1080,3350807),(1082,14362091545),(1083,3514649),(1084,3547417),(1085,864795044384989340),(1086,1067476821644779680),(1087,19647258425752038611853334),(1088,16980549752),(1089,14362935417),(1090,8560226109437932355718),(1091,3514655),(1092,3547423),(1093,3318049),(1094,36574064795469739094106153),(1096,3252517),(1097,8781695141207789461705),(1099,3252519),(1100,89464237222577361335427080),(1103,3449129),(1104,3481897),(1105,8412152194057900466201),(1106,3547433),(1107,36876296250373398803701807),(1108,9335137992517187403981),(1109,217707194990636),(1110,1139534415212847257),(1111,222105241501740),(1112,224854020571180),(1113,4259929636046356566954001758239497039251079240),(1114,702640713217089569),(1116,287230501269316142261225070612),(1117,16711491638),(1120,1072164277162103378765041541161),(1123,3137847),(1126,3547447),(1128,1787978535861379090),(1129,218259904036963),(1130,9076766473647195152519),(1131,11363649248705133256724),(1137,11437445230550093045801),(1138,3547457),(1139,93695551328666361425813529),(1141,3252549),(1142,3318085),(1143,1720443784716410942),(1145,3252551),(1146,3318087),(1148,3514697),(1149,224307217989731),(1150,15385134060406556999730),(1151,4611978782643293782045),(1152,1445724207446810686),(1153,33551491951468893700456479),(1154,3318097),(1155,3318105),(1156,3318109),(1157,3383607),(1158,8560302678328783478967),(1159,49186385326458575875424773454640259110),(1160,7748189990480797316849609201778719),(1162,881506399244266231986032812052),(1163,36574286156368385428193288),(1164,36574286156377732552196128),(1165,37783101318059662709833774),(1166,16711606324),(1170,29017724957496355706208286),(1172,126034354072493372836585513),(1174,3514721),(1175,36574286156377731746758687),(1176,8892371098750474723463),(1177,1134992872366907445),(1178,1026930674324283433),(1179,3984960646211910934569),(1180,3416421),(1181,3449189),(1183,9445872508951536099516),(1184,255046176679795866753950859272),(1186,3449191),(1187,3481959),(1190,10957829906074121445417),(1191,6247269378149671555080554283057156),(1192,3800484172986658979881),(1195,6247269378149671555080555692457990),(1196,1153060609405583580),(1198,8892362091551219843205),(1199,33854018585804027250196524),(1202,4612194981816907989030),(1203,3481969),(1206,15237560107816880586802),(1207,11437373174605322534943),(1208,14020088513050473963580),(1209,99515802632220),(1212,4612231017761222754364),(1213,93394131796240165501386805),(1217,1724912745834782742),(1218,562997785868541983),(1220,85766269313049),(1221,77380144857964065217847501),(1223,943345372953688209717109497897),(1225,3137845),(1226,139103724306519),(1229,1616852743728062486),(1230,9445746393866841956512),(1237,77380587521267341570154656),(1238,16711606336),(1250,17531453724441157293981700),(1253,1139547610023682263),(1273,9113547359708362563741),(1275,1396163716932083743),(1277,1032478867289171909012273487901),(1287,9150310206077084893214),(1289,16644751560),(1299,84120693112872),(1301,16711360566),(1302,136352864600089),(1304,113945870729688861471391797),(1305,10201260105),(1306,13423018105),(1307,74357977846845786440712392),(1308,8560320698774203703348),(1327,255035295425001063863829135382),(1347,11806479192864413949969),(1353,14362288153),(1364,11806208974138932191261),(1365,13422764129),(1366,15034138745),(1367,84122438606985),(1368,210015110283326),(1369,1720443783440949279),(1370,110511187443849),(1371,2353039321721917269672125079879748),(1372,1720443783642275871),(1373,3416445),(1374,7564052382712138514580),(1375,1720442135448969278),(1376,115463853249954483406299158),(1377,14094708639879320035350),(1378,1013432525530955935),(1379,123710025072799),(1380,1396149973036736534),(1381,34155954825241363753639967),(1382,3383679),(1383,3137917),(1384,4612194981816908087344),(1385,2535603292889062664220725840937040),(1386,11363757328498918924313),(1387,9445818456959444811977),(1388,176478999003198),(1389,130300450308196),(1390,134702322122872),(1391,134705074331846),(1392,13208364209916567396422),(1393,98966515687445),(1394,9076870067984168173734),(1395,8781690632659889864870),(1396,3121473),(1397,37782510954681564624494617),(1398,113260906021007),(1399,4501428928088392564768),(1400,111225640025578959729721392),(1401,2548021),(1402,76473561187226685007274180),(1403,73753182891143743537709225),(1404,42540427933790799723709891247849513001),(1405,1040457422434017446),(1407,1040449725517078678),(1408,65974992961560),(1409,210015110414430),(1410,1459226207484157956),(1411,9187491976835109216406),(1412,210015110414398),(1413,999917328266420359),(1414,1720442134173589559),(1415,1720443783441031223),(1416,1071983720276877513),(1417,3137857),(1418,4612077867332318519321),(1419,4501500985682430394400),(1420,2629943),(1422,37783101291044110716018729),(1423,9445818456959310438560),(1425,13245271212161739063376),(1426,257522660409538627833044402184),(1427,210014103388211),(1428,9445872508951536042172),(1429,9445872497403911602276),(1430,16980549684),(1431,13577348635934461657136),(1432,3320765255823988736044),(1433,968384434159108228),(1434,9335178524913699397813),(1435,77380587570808036982833302),(1436,1108003719121903763),(1437,36574286156377732686512160),(1438,9335178538108174377117),(1439,86321931657268),(1440,84122639171612),(1441,1720437186975481918),(1442,1044947826982305928),(1443,3416373),(1444,9445872508950931939516),(1445,9445872508949925167261),(1447,4058707070319363227680),(1448,279804976653788186213557207060),(1449,88520954478656),(1450,7261635009754919340917610303512674),(1451,725163659088871452),(1452,1153060607592603709),(1453,3449209),(1454,299616552193046382318341840913),(1455,299616552193046385068060434461),(1456,299616552525263421529548652561),(1457,1013428126947205273),(1458,3383655),(1459,215421214167891416914290016281),(1460,63477857623784878031817731975785250847),(1461,76473450493253093336817872),(1462,210013029646387),(1463,1139547611097391305),(1465,20771540354603675131665374855104266264),(1466,16710631478),(1467,131407076188334),(1468,72846562326919316090921136),(1469,633901471333153050184327495877),(1470,9445746390018014355616),(1471,14362542201),(1472,115460976102887664130965566),(1473,15237506058024618049606),(1474,37783101291024319976439840),(1475,84122774044702),(1476,27203708975712865310048295),(1477,37783433282871452972195881),(1480,11400650854583918886972),(1481,309521886338902304169849552916),(1482,11806353092075787296797),(1483,35061247115800046077214740),(1484,1711436584387518493),(1485,74357940935342691024519315),(1486,16711360552),(1487,1441205211434975263),(1488,7416311777694326096017),(1489,1711436585662906428),(1490,711637467111366709),(1491,1711436585998581820),(1492,136902620225590),(1494,1396151622304153638),(1496,4501428926438655279142),(1497,309520072064607569498224345126),(1499,76473782561670216627486877),(1500,86321931657350),(1501,16711360564),(1502,16710533144),(1503,16710549528),(1504,16711360576),(1505,16710631448),(1506,37783211921949166332772384),(1507,16710434840),(1509,1337602078234935316),(1510,2629929),(1512,594282856124500891624589729940),(1513,126035128867289459990233148),(1514,3726535069304258691113),(1515,139100905971886),(1516,119860794851527),(1517,13614165527149926465572),(1518,11363716799950899028004),(1519,126035128889807458127020068),(1520,1139531116677685405),(1521,9335097462319832735945),(1522,886458763938104537795170590758),(1523,1396149973036736550),(1524,940932357460513315244919529476),(1525,8892375591354986168456),(1526,8560226109437798129797),(1527,89464348029142593159110694),(1528,89466672372965464705728553),(1529,334876401347877415732779605882843699798066),(1530,1396151622304178214),(1531,9445746393866841890961),(1532,8855464076159572877366),(1533,93699942342885263777652774),(1534,287221736446443471758726299680),(1536,633901471333153050184327495884),(1537,309521886338974364513270726688),(1538,37783433354935644281241632),(1539,114852565098911132782436397),(1540,7748821399743472791143216371433527),(1541,9187559539626887987366),(1543,89770933429067899971493926),(1544,63473172402020505893931246749171007532),(1545,72845455256526777952116878),(1546,93694038664121072536961028),(1547,4169428083101386858537),(1550,75566055071195379098968221),(1551,89464680070542517336350758),(1553,8117414155484079988869),(1554,11437373174605322436639),(1555,113945723119711875372810288),(1556,923348437818286213),(1558,37783211921949165862912029),(1559,37783211921949166198513696),(1560,927853684095951003),(1561,77380587570812985120686244),(1562,1396146124611698710),(1563,37782326356633689086279712),(1564,1121528813870424289),(1565,19647332235249081842450464),(1566,63475357754257671850197139),(1567,37783396443427599787745302),(1568,76473745654669070161535025),(1569,11437274089915827929119),(1570,14020088513050473963612),(1571,14020088513050473570349),(1574,37783101313563761341874224),(1575,287228385538451353318900047892),(1576,19647332212727234408218646),(1577,68009604521225754697244822),(1578,8302025743298779676831),(1580,8302025743298712887456),(1582,11806479192864883712025),(1583,1720442133703827487),(1584,36573843258872980180303901),(1585,36574286156377732552065055),(1586,9445818464106941358256),(1587,113260906135695),(1588,89464347903039054343880729),(1589,89464679944432381115809817),(1590,1720442135448969310),(1591,37783101322570959992520752),(1592,3137895),(1594,1040455223410835663),(1595,1108009218089869510),(1596,13134545706772720951337),(1597,118210789040275),(1598,16711491636),(1599,886399224120123076028819497001),(1600,4095641104608263618604),(1601,279807698323500495343442247728),(1602,136901479374935),(1604,287236245327382478658266857508),(1605,13208377720715449483334),(1606,13577312604388663361577),(1607,16711688244),(1608,9445872500153832251552),(1609,9445746393866908729503),(1610,9445818456958974943392),(1611,9445746390018416697501),(1612,9445746396066401747101),(1613,136904834941000),(1614,8892344063958369771656),(1615,936859236700323909),(1617,1076429038539309118),(1618,1035937873579024425),(1619,16912425077),(1620,107601666449312979251273769),(1621,16108011631),(1623,9335065929424517562561),(1624,2535603292889062655211326757535792),(1625,9445872500153832145056),(1626,77380144857962415681773744),(1627,517496719633305503308660310064),(1628,8892371100950437871782),(1629,299612925378716573780503093289),(1630,1153045214563803169),(1631,2292184663457153335725359156682777),(1633,1080943079768596521),(1634,940931148534693700615275003949),(1635,34155880939179279103795225),(1636,13422764119),(1637,66497856797758229383905413),(1638,13208413748962578186278),(1639,15301812341),(1641,549710364843370507276530139281),(1642,131951059410985),(1643,8892371098750475092104),(1644,1117010368754810905),(1645,1080990367828746281),(1646,1153045214429700129),(1647,9076883578784258318534),(1648,945860547475350514149565907006),(1649,4612194981816908169281),(1651,1026930674324349033),(1652,1720443782971269151),(1653,9298194926832661831741),(1654,1950094376000806937),(1655,1080973869852729385),(1656,131956697145449),(1658,1080990369707925609),(1659,6288121451133903653367538870837301),(1660,138553766912117),(1661,9445818456959444811983),(1662,2398346975800010866710),(1663,61964864639088882328150152),(1664,72239811764105944402854024),(1665,1747438441694011396),(1666,31131979875570177766735876),(1667,1787959290313760772),(1668,13208377720165559099433),(1669,999917328266616967),(1670,210013231210558),(1671,1010265461698397453190494371872),(1672,1044949476249747589),(1673,138003139313814),(1674,9335137994716411764893),(1675,14094708639879320035353),(1676,11806425149670160670752),(1677,16643792921),(1678,76472860093842898354847876),(1679,968373436358566035),(1680,37480722248671019093557292),(1682,1396149973036507155),(1683,1117018059497611305),(1684,6715326495144419672197),(1685,1720513060794449982),(1686,108202698242201285109932073),(1687,108202698242202934377373737),(1688,1720435537305067551),(1689,118211661054084),(1690,1004420928229703839),(1691,66498484090639526938181777),(1693,1612350795918647366),(1694,7261716721353962852075719434764389),(1695,4058747622507218919465),(1696,11437373169107428777991),(1698,210013029621791),(1699,7932996253789706584092),(1700,11437260579116744433689),(1701,107599010140684363347304516),(1702,1711436585461653564),(1703,1711506412167635004),(1704,14020088509750529458235),(1705,1711436585461653596),(1706,89464347821974261453889544),(1707,1040453574142976132),(1708,118209782145156),(1709,210014908588079),(1710,72845455265533977341075596),(1711,1720545485649223727),(1712,1040453574143393993),(1713,2515296122367639840116399866781742),(1714,8458022326779099100543935393898502),(1715,113945095885355380191453225),(1716,130870057143776410199203876),(1717,1121516718168203417),(1718,544994935452770372),(1719,24483404489123118176370692),(1720,107598678076773038438522948),(1721,1607818055877165076),(1722,107598678058756989990314020),(1723,77380587498735597255950484),(1724,33853944789819433645621292),(1725,210013029621815),(1726,210013029670971),(1727,170982246301758),(1728,14020088513049668231213),(1729,1441220604597854240),(1730,108312969494662),(1731,89464348029139843910148101),(1732,16443154556),(1733,7932955736241568268447),(1734,118207567093831),(1735,118203875909655),(1736,210014103388219),(1737,107602773289986198843457572),(1738,72845418376549429549342860),(1740,1819489987478298665),(1741,42041399441233758642840394191246385298),(1743,968389382095954055),(1745,16710549544),(1746,139103053660317),(1747,76473561164703735578198173),(1748,16711688216),(1749,633901470742785174533391515804),(1750,31133566412661804285370376),(1751,89464311009554755215458329),(1752,36876296074709370749034521),(1753,8560329699926614810760),(1754,122060219670551),(1756,132505782591689),(1757,4612122897830362996761),(1758,9445872508951535780027),(1759,2941239),(1760,222657614962764),(1761,1121528811319230550),(1762,9335174030109158318237),(1763,60754426100887967289737362),(1764,13422567449),(1765,132504104681649),(1768,981902929958609095),(1769,72846082454832482526281868),(1770,72846340902929590962692229),(1771,1044947826981871749),(1772,37783433323410446352719904),(1773,1040453574143320214),(1774,9076766473647598149791),(1775,8560329696077853892743),(1776,70125741286450713058222216),(1777,8560316181430479683716),(1779,4058707070318423572511),(1780,968361341193601156),(1781,8560316185279173566662),(1782,8892375589155761168519),(1785,62871558931741709610090631),(1786,107599010100150317097787465),(1787,7261909808262209505806627541467208),(1788,31133566376633007601950745),(1789,51509674068472335329081600336944316420),(1790,7674638256168252850309),(1791,14020088513050138124341),(1792,1072091135268264128056886992937),(1793,74357203016031898994720918),(1794,9445746389468392456351),(1795,309520072839564499570479824976),(1796,68010157747890537482051728),(1797,76473782561672966145056988),(1798,9445872513900143747292),(1799,15680241429891131244592),(1800,74357535124984168784773257),(1801,9076811512392851906713),(1802,8892375604549394137252),(1803,67102725648525156399825031),(1804,999917328870596761),(1805,12953509940),(1806,14093821435703349223455),(1807,8301967182756440096913),(1809,596759038729724023150615118005),(1814,36876406948852789460844624),(1815,77379554472068518281207965),(1816,77380144848956865694474416),(1817,28412155107919584207036438),(1818,107598678099293235598630948),(1820,9445818456959444656288),(1821,8892344063958034227353),(1823,1396151622304153622),(1824,4612194980714980483113),(1825,9187491980684071280800),(1826,9076883578784056991945),(1828,5030535291636561755090362555351188),(1829,93091900341310668878880793),(1830,77379554422519023688474774),(1831,37782437136186119910039598),(1834,76473450466227645402628272),(1835,66497856775238581711192197),(1836,16711606296),(1837,61964864567030738534408327),(1838,7416307274094698725521),(1839,9445746389465640984721),(1840,11437260579116945760281),(1841,1950106471098654751),(1842,1153058410180968679),(1845,1945623766286172220),(1846,19647332235249081641074710),(1847,11806208975237504278545),(1850,140754200355045),(1851,1396146124611641369),(1852,1108007568553951367),(1853,999917328669024391),(1854,999917328669073543),(1855,11806353092075787255839),(1856,75264192600716641195188359),(1857,9187577559523157352663),(1858,9335137996365948010660),(1859,9445746397715937599641),(1861,9445872500154972758173),(1862,1153045214430625887),(1863,1950094376470724646),(1864,1616828004045307942),(1866,11363757332347545362452),(1867,93091568047714663261249556),(1868,9482495732737499103368),(1869,8560257636834548449415),(1870,8560329692229227577479),(1871,138003609215111),(1872,115466288269738199998799927),(1873,9335065933273747693721),(1874,11806208975238779346969),(1875,1013428127148531847),(1876,11363739317949035880468),(1877,8892344075504718553248),(1878,477893217953014655491589079172),(1879,8302034745000006516893),(1880,1441187618913247257),(1881,1711436585125765173),(1882,1013428127551135879),(1883,8892362091551219982469),(1886,8302025738900263403679),(1887,4612194981816908365865),(1888,1441187618913443888),(1889,2109551357672767752304596720279569),(1890,7674750867053080682629),(1891,8781695141207319584934),(1892,1396151622304178198),(1893,11437373174605322559513),(1894,111225344864158031679070225),(1895,111225344864159681416273961),(1896,1040449724912681107),(1898,5111771407403501718994232245035141),(1899,8892371093253386739845),(1900,64987400661665223802036359),(1901,7933005263191407755399),(1902,11363757328498919055401),(1903,9076622340864584368191),(1904,10921224649951651635208),(1905,36574286156377731746750481),(1906,1108007568822427798),(1907,131407076245681),(1908,8892375602350102446216),(1909,11363716799951167463444),(1910,9335137994716412084412),(1911,7932955736241568268438),(1912,1008928926910234782),(1913,299616552193046381218226233373),(1914,123160269267102),(1915,1013430876397371487),(1916,30829748465705265861550086),(1917,11363433064927097757716),(1918,8080498149338322731155),(1919,96718677692073663508422681),(1920,8744801651410163278022),(1921,1040453574142902404),(1922,131957436039345),(1923,72241878047169870420320452),(1924,4503234731599910820776388678795406),(1925,3320765255824324354092),(1926,36574286156377731746750493),(1927,7261830578286269596025549368918022),(1928,1396180210076278806),(1929,9335137998564367016093),(1930,981889732597473426),(1932,123709689569481),(1933,1080990367828877417),(1934,77380587633871626241040558),(1936,999917328065290393),(1937,421966752096624259329823143097241952206852),(1938,10957861432924002074662),(1939,309521584107501446457467330589),(1940,563016480854884414),(1941,11806208975238309601309),(1942,72846082459332233862955144),(1944,9335097462319832539309),(1947,1130538761300140182),(1948,1720497661390233703),(1951,1693422187489140777),(1952,623995533130310267332200112324),(1953,98966516703367),(1954,9335178538108174434461),(1955,2941237),(1956,77380144799411770892746909),(1957,4612077867333123825689),(1958,1040449724912705683),(1959,9445818456958974550161),(1960,112163609419941),(1961,9335137996365679403184),(1962,9445818456959444263057),(1963,1616859344019447902),(1964,13208413752811003355174),(1965,255046176679795867854066466838),(1966,1396163716931960851),(1967,13577312602188096593959),(1968,42540184500305487750577539494706733216),(1969,9076811512392583839894),(1971,122060220457095),(1972,1108007568553853107),(1973,36574286196931572561330238),(1974,1040455223410417811),(1975,1040455223679312073),(1976,210014103625815),(1977,3505273228957730586668),(1979,123709689569425),(1980,122060220711091),(1981,9187491976835109413023),(1983,141303955292272),(1984,36574286156377731746750489),(1986,16711491608),(1987,1441249191900184631),(1988,136900539498520),(1989,1697908740726382630),(1990,1441187618107940889),(1991,113945095885364726040289321),(1992,107598678058756990325727277),(1993,1842007985816510510),(1995,70126220901798828529885329),(1996,11806353092076257017881),(1997,206716307046501),(1998,4464580491880165728294),(1999,141304224751712),(2000,34156250045217882449068076),(2001,8782540869556344792471200375939080),(2002,33249260523574189116170278),(2003,37782732329121247551463465),(2004,4612194981814492127285),(2005,4612172442924828983328),(2006,34156176249234388490338350),(2008,1400688211173105726),(2009,37783101291024319976538160),(2010,126457260597391),(2011,17531453733450004876681220),(2012,11363757363134139375652),(2013,1720442134777831503),(2014,97925795618181276881854485),(2016,210014103412795),(2017,8302034753246343700625),(2018,11843354688055209811990),(2019,9335178530961617551548),(2020,11806425149670295044137),(2021,14020088509751603486811),(2022,1108009218089869447),(2024,27203708975711765798461486),(2025,1720443784716410974),(2026,11806425149670295044141),(2027,11806479219254303899693),(2028,30829748429675369062522886),(2029,933444573054567718107344601165),(2030,63476924625512144645910558988810158120),(2031,222105711403052),(2032,15237519568823499931710),(2033,1153060607929049247),(2034,11806208975238779445265),(2035,1108020213407473814),(2036,59487942833847847839469779504709042279),(2038,299616552525263421529548627985),(2039,299612923976687449788758859793),(2040,13208422760010325221414),(2041,15237519568823500128294),(2042,62870046294216368882516103),(2043,299616552193217536697978773545),(2045,51509329277412593564895366843241381892),(2046,16711688246),(2047,11806353092075787198481),(2048,9335115478367811158180),(2050,299616552525263421529548595217),(2051,210015110160455),(2052,114852565098911131977130029),(2053,89464680084040120937947153),(2054,945862663575195233759448121438),(2055,14020088509751603200059),(2056,1720442135247331383),(2057,93091014645392451370721300),(2058,9335137992517053128864),(2060,8892371098751414640836),(2061,9335137994716411928752),(2062,8302025743298309906577),(2064,10920940892388331790341),(2065,1013398437112299536),(2066,11363487112520941248532),(2067,89464532510089730620424200),(2068,1720437186371239983),(2069,9335137992515777699993),(2070,9335079443514820132892),(2072,633898146455049163783311794345),(2073,108202919607636518030991401),(2074,9003096605238333579460),(2076,111225344855152482161532969),(2077,6678446520544795213854),(2078,596756620619803342067488686233),(2079,9003096601389706879145),(2080,113945723119710775861354537),(2081,59243416400319521383055493),(2082,1819489987679658030),(2086,107599010140684363212816420),(2087,66497856775238581576958099),(2088,72845197060661489580671112),(2089,122113314206227216940310560),(2090,77380144857960215047700649),(2091,11363649248705133297709),(2092,1013398437112283152),(2093,436884901539864605),(2094,1720442135448633391),(2095,93091568245876895357747245),(2096,1000371018179327175831755169845),(2097,14094753691269427855407),(2098,13577312604388730609711),(2100,5111761501465224958596606862622853),(2101,8301958181607116439685),(2102,222660030251014),(2103,9335137994714801250492),(2104,1121523316177797284),(2105,9445818456959310045329),(2106,9335137992517052792977),(2107,77380144848943670346776751),(2108,563003284097769503),(2109,626471413245747492230952173737),(2110,9445872502354197463197),(2112,8523422693281114529927),(2113,3023169),(2115,1013431426824650909),(2116,123709890871453),(2118,1720442132025958439),(2119,5111771407403501709985382984646788),(2120,1085493418036633764),(2121,4612231013362907389981),(2123,139103322218702),(2124,716158662817661060),(2125,1112516666678870180),(2127,2865988803515609755594741450668489226658807944),(2129,158883322904620),(2130,8523220018653901873302),(2131,77380144848956864352297136),(2132,5192893615759873448193380253745328),(2133,11806425167262682431505),(2134,14093821435703147896863),(2135,37479061866046405432614940),(2136,1950094376470749206),(2137,6247269378149671555078905619709958),(2138,8458398706495535807934369781587988),(2139,1153058410315161801),(2140,1085494517682479270),(2141,851279296895164548),(2142,633898146418074599845939970182),(2143,8892344075503443386521),(2146,9003096602489420095689),(2147,8855464099249048592480),(2148,11474383777786751598630),(2149,1396198901975277621),(2151,77380587606848379209236637),(2152,1441187618040913952),(2154,68010268698597895616839708),(2155,76473745681695617137934504),(2157,9335151509363181977757),(2158,945823066051981443245023961132),(2159,1121528813736173783),(2160,9335174030110769086652),(2161,67102135271650004401569934),(2162,7416415363784491827345),(2163,279807698323486957053413761044),(2165,19647295310230786880356356),(2167,819741997962616886),(2168,1400681613432176702),(2169,34155954856764911877791785),(2170,2515298598248603998718671251161132),(2171,37783101291024319976538153),(2172,9445746396615687774361),(2173,1764730586160950556006421274607620),(2175,11806208974137992618001),(2177,4949482416688578006461015777263749),(2179,1004404982089474194),(2181,8302034753246343667857),(2182,9187564039927510933664),(2183,13577348635934797389872),(2185,9445746389468392448153),(2186,14093821435702678134815),(2187,9445746393866707402911),(2188,111225344864159680141066285),(2189,97019248719316160239206408),(2190,93091567993669817861308421),(2191,9187509983536231809157),(2192,5903647236803349586053),(2194,945894393044345653132953894950),(2195,8892344073854175944857),(2198,42041399413999077335795134928254083204),(2199,9445746396616425996447),(2200,9445872500154771439775),(2201,604187585659801015770146046120),(2203,1121530463808970977),(2204,900825484429361177),(2205,900819986871140377),(2206,14906410425564845744160),(2207,126034981293335217824931860),(2208,67103537435885281555505302),(2209,70125999540867744992256132),(2210,139103322218524),(2211,1819489987679600669),(2212,2250741493063529701382),(2213,8560302670631463428232),(2214,96725429056282854917668884),(2215,13422485529),(2216,7563570437072225681452),(2217,35063018025749120331128852),(2218,51509349549918677013035279974718914564),(2221,75566055071188231870718099),(2222,71939609662745419927773329),(2223,7674732831760427630725),(2224,1139543212379906212),(2225,257509664014224383754369138696),(2226,633901772974222031897009561653),(2227,11363649245956488470569),(2228,11363649242107862032389),(2229,93997782959210404992327709),(2231,1035937872303808537),(2232,132503634845841),(2233,15237519568273140015145),(2234,14093861959301754970135),(2235,108203030288100962368938063),(2236,11806208965891655467037),(2238,36573843384974869593858077),(2239,1720437186975457367),(2240,1044949476249731207),(2241,1860034479222349855),(2242,1441187618913386543),(2243,9445872508950931792053),(2244,1033125767164584837124),(2248,9187491980684071280797),(2249,14130768977492395434037),(2251,13909408048054568132653),(2253,4501550553319099662398),(2254,563016481257619518),(2255,4021822604766240948252),(2257,274853822103412251329483603998),(2258,549710363109187388973622886534),(2259,11437445226701668032543),(2260,8892371100951109099721),(2261,210014103363639),(2262,4169428084750654242847),(2263,4612231017761222754396),(2264,9445746393866908999839),(2265,9445872500154502979729),(2266,11806425149670160539665),(2267,126455112474729),(2268,67103315912816914783772817),(2270,563016481458937918),(2271,37781330218940160975044630),(2276,115465993139847419222679600),(2277,14020088509750731038780),(2278,11806208974137992667153),(2279,1085494519158989007),(2280,11437445226701668032534),(2281,37781330218939061262123040),(2282,96718677764131257546350633),(2283,131406069620886),(2284,8560329707622524969126),(2285,11363757328497979400217),(2286,62870636635070971071570060),(2288,1108009218089869462),(2289,9187564039927511089359),(2291,11806208975237504294929),(2292,8302003219252859297939),(2293,77379775864526448142852255),(2294,121510666313934),(2295,337598493947176549464216022716611260817561),(2296,131402243891334),(2298,37783211921949166198325279),(2300,36876296250373396186456102),(2302,633898146602654646518383493313),(2303,111234310031324049505558573),(2304,107598678099293235598630980),(2306,72845898136035275568423069),(2307,562165247730153382641510577294980615340104),(2308,76472859940697968619978892),(2309,8191322758108935544991),(2310,73752998423703006441930885),(2311,563016480854868028),(2313,7933005262641651941521),(2314,13208765033582005379170),(2315,8855513641600037798089),(2316,77380144799410672321093833),(2317,4612231011163213062175),(2318,123710025162956),(2321,13423386765),(2324,85772107948053),(2325,8302025743298712567953),(2326,633901168695811224612172914893),(2327,1013432526134952140),(2328,9187577559522687508681),(2329,1153045214564819104),(2330,11806425149669824995345),(2333,7416311779893550694533),(2335,4169428086949476229161),(2336,8560316192426267582662),(2337,36876406930837838443765801),(2342,557140121105158536195325821085),(2345,33249260523575288963399721),(2349,8707800064226497757277),(2351,57126209611331801958563872),(2352,762607636235218156049880293382),(2354,8560320688878599348357),(2357,8523409190181364228249),(2358,5903665252851260727429),(2359,9335178530961013309619),(2360,14351859657960319279148),(2362,933473892936810283072366239785),(2364,299616552525263421529078882321),(2365,77380587521260743560528031),(2366,93091900341310668878880788),(2367,108202919607636519910367311)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695528 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x39d20b8c5d1185d 0xe020d2ca73105e 0x61432289af0a56 0x326401484d92112) (w 0xeac50d882f046a 0x174465b41ed94f2 0x2fdc106864319aa 0x29e437881ed0c26)) (q (w 0x1e9c89b8e650d26 0x286c1238235105e 0xba20f6c02d0756 0x445c8c88a030bf2) (w 0x1e0c63a84d90bde 0x8d464c8a7503da 0x20bc0168029002e 0x29f40d28a7313d2))) (q (q (w 0x7cc31f41a581ee 0x106c5f991bf0ba2 0x29443d3834307c2 0xac20f6c5910246) (w 0x1e0c0f685f90c2a 0x1b2c89b882b0f02 0xb401480170f72 0x26440b490b083db)) (q (w 0x1bc40d38d4f1806 0xf8420d8a7514f2 0x5c3e981ed14a2 0x3dc53e87a70052) (w 0x5a653981a5005a 0x1a240f98d010325 0xa8415491d31816 0x1fdc7b6823f054e)))) (q (q (q (w 0x1ee4847800d00ee 0x3dc014802d0686 0x19347408c3900ea 0x1eb436280170836) (w 0x98c7478990834f 0x94377909f0fda 0x96483880770cce 0xd0c3dc83e1034e)) (q (w 0xb43d380f7002e 0x1b143e98e750c9a 0x29cc1d88a510f5a 0x3cc53e81a502d2) (w 0xa40b3801706e6 0x59407b802d06b2 0x2c4c77f401794e2 0x963e9841b2022))) (q (q (w 0x682014c419237d 0x106c73682eb025a 0x84c1f080250406 0x1d408e40258686) (w 0x1d043404017802e 0xf8467e8ecb0502 0xb63e987a7025e 0x1e9c1f5905f0fd9)) (q (w 0x3a543e688aa80eb 0x29da03bc3431dba 0x6a41b040f39f52 0x1e9c1a188ff1746) (w 0x185454040f787ce 0xbe426c411d9412 0x185c308855d0126 0x35344fe89a9148a))))) (q (q (q (q (w 0x239455d8eb1236a 0x291c7e9899f132e 0x17e400b86e90732 0x28f20b2ca7d14f2) (w 0x5947c441698732 0xf8463e416582d2 0x28ea0b2ca7d02ca 0x5960b283ab0732)) (q (w 0x4804759824d1add 0x1bc471a88a71c5a 0x311c3d389390e42 0x3f4c4cb8abb0fa6) (w 0xa343e28b0082d3 0x132c04084a68343 0x3c6426c84750986 0x27fc30a86170c22))) (q (q (w 0x59452b81a11cee 0x3f4c4cf88cd0dd2 0x29f41d5801714b2 0x5a20d0ca790bf2) (w 0x17e40d081698d2a 0x29640b28a7914fa 0x68663e83ab002e 0x1d1c3a684df1f41)) (q (w 0x6840798c7c834b 0x59453c8a7d002e 0x185c93d416594c2 0x39dc4d88a05044e) (w 0x267c47288cd246a 0x290420d8721103a 0x294c54289cf1506 0x43c476541a18bf2)))) (q (q (q (w 0x29dc4e681a78836 0x68453c8a51147e 0xebc3e78a2f0f76 0x1ba41d58399074a) (w 0x5943d5882114c2 0x12020b2c5f9002e 0x382c7068ee90e1a 0x129c31a80070102)) (q (w 0x1e2483d851f1ec2 0x1eac3ee87cf0f0e 0x68641586e5002e 0xf341e7828514a1) (w 0x29f41d7866320a2 0x1e343c38e830342 0x16c3728ee90f9e 0xe642218081193a))) (q (q (w 0x59439f81fd1056 0x1dac153866680b7 0x136430885c900b6 0x1f3c3c4855b0902) (w 0x20477480071056 0x2dda02dc1650dca 0x13dc5bd876b05f6 0x3ba464e805b08ea)) (q (w 0x20ac37280170102 0x16e0b281a10ab6 0x17e43e99193102d 0x68453e83a5145e) (w 0x1c7c3778a5102ca 0x327415590551c62 0x7f400b805b088a 0x1b944158e830e7e)))))) (q (q (q (q (q (w 0xaac65a405b82ca 0x147c2928deb193a 0x16c0f6c55b09a6 0x16e0b286e51056) (w 0x40c49208dd11ec1 0x81e2ad86450b7a 0xbec15a871d1c61 0x156c6f58c0116ee)) (q (w 0x93620d90ee841b 0xf8412dc7d31806 0x68453e87a70732 0x81c0f983a5145e) (w 0x1b94415805b0f5a 0x1854528801702ca 0x38c437784f71e0e 0x1eb41068b7705f6))) (q (q (w 0x1cfc0fe81a100b6 0x156c37280171056 0xaac774420782ca 0xa0e2ad876916f6) (w 0x1cf417d82072151 0x7b402d87ad0506 0x156c41586e5002e 0x16e53081650342)) (q (w 0x18ec321822f0bed 0x1020b2c4d709a6 0x40c431d41a19042 0x5c415855b041a) (w 0x240475841ed8dd2 0x5542c842078842 0x10b47d842838aea 0xf7c62742859cee)))) (q (q (q (w 0x206457189e90eda 0x280c410899f1d16 0x3b2c5658a7d119a 0xe6451f841b005a) (w 0xeac5288cab14f2 0xe94517801714ee 0xa4620d91be805b 0x29f48a283df16cd)) (q (w 0x28fc20d812f0522 0x156c1cc81f30c76 0x28bc016882b221a 0xb61d58a51074a) (w 0xa863d588210f9d 0x28fc0f68fa914f1 0xeac5288399216e 0xa8453e801714ee))) (q (q (w 0x3ea445d41ed8dd2 0x29f40f6882b14f2 0x1eec1d28a2f0542 0x294453b802d14e2) (w 0xeac374805b002e 0x481a016cf8514c2 0x311456989870a66 0x192439086f10d2a)) (q (w 0x2c8c459405b8fa6 0x3eec02d85d90c52 0x1f4c34a86491fa6 0x29da02dc7210de2) (w 0x92c64441ed802e 0x334a125c3190dea 0x49c2152cdd10c36 0x1eec63b42a78826))))) (q (q (q (q (w 0xaae2f781848553 0x37f2158c483193d 0x3f9c3e742cda2e2 0x15c14542e38f76) (w 0xb9e26a82e680af 0x354a176c6951a95 0x16e3d2805b159e 0x2b220a3c1471a61)) (q (w 0x12443eb42f9885a 0xc163668ec68603 0xc1e7308af31c95 0x3b21aac4911db1) (w 0x2b3456043579ede 0x106c4c08975119a 0xda630991e286cf 0x212a1c0c5571151))) (q (q (w 0x88489043998f4e 0xd3e1a78a2e8443 0xe861f087a7185d 0xe963948d5b0e95) (w 0x2b6c83787b12265 0x46dc3588a6114ea 0x286c39f87e70d76 0x29d41958cc8874f)) (q (w 0x166c5399145081e 0xe9e50d8a2f074e 0xe9e1d3839f0e91 0xcac53a86b11f35) (w 0xe9c4c08aad1106 0x2d4c58f857b1436 0xcae413844714e6 0x29d21cfc39f145d)))) (q (q (q (w 0x41c8a643a79f36 0x20cc0c643c58412 0xf364f487c5088e 0x2dfc5dc81df1cb9) (w 0xbf426c80ab1be6 0x1854113819f228a 0x3ddc1c7882114f6 0x208453d88830c22)) (q (w 0x184430a8f77071e 0x20845f08a1283bf 0x18f431f855d1eee 0x67c113914503be) (w 0xbf62028a2e83bf 0x28ba1b8c371145d 0xd6408f411b8236 0x44e0898a2e823f))) (q (q (w 0x28ba08cc119145d 0x1ebc517436b86d6 0x10161ac87b6871f 0x28ba205c7b5145d) (w 0xe8c517439d873a 0x95612a8a2e8747 0x28ba1c5c38b145d 0xd34517438d871a)) (q (w 0xfee1fd8a2e869b 0x28ba12bc257145d 0xd641d8425d84ba 0xece1ac83b28763) (w 0x28ba12fc35904bd 0x2b7451744098812 0xfe61fc8a2e8827 0x28ba21dcbd7145d))))))) (q (q (q (q (q (q (w 0x362451744419a3e 0x11166e28a2e8887 0x28ba234cd77145d 0x2cd451744ab967a) (w 0x4460888a2e8963 0x28ba1b7c36f145d 0xd647a144b99a2a 0x27e1ac809e89bf)) (q (w 0x28ba272c35910f5 0x3cc451744efa076 0x142e1ac90d689f3 0x28ba289d12d145d) (w 0x461c517451f8f66 0x101e2038a2e8a43 0x42ea293c3591c91 0xb64517453386b2))) (q (q (w 0x14e64248a2e85b3 0x40f207ac0f5145d 0x388c517455986b2 0x159e9048a2e8ac7) (w 0x23a2bbc35923dd 0x25cc517408f86b2 0xdb61b68a2e86b3 0x245a2bcc1ed14f5)) (q (w 0x48322c2c6b7063e 0x18141c445898c9a 0x144449243898c16 0x171e3e988191562) (w 0x259c4ba8acd2391 0x10a445745cb92fa 0x210c436813d0846 0x11d42804005800a)))) (q (q (q (w 0x9041ae44238156 0xdec37d8fb68853 0x3c9414d45cd8686 0x42da2f5c6a10e42) (w 0x42488e461d905e 0x2f9c21285cc8c4b 0x36bc2e6c2450482 0x22dc45e890b1142)) (q (w 0x18de8d58dfa8c5f 0x17e429583651685 0xd96390863f0c8a 0x3f2c1dc8d5b1fa1) (w 0x2aec4bc885f0e8e 0x46744be896712ee 0x3f6c4ba8acd1606 0x18e63e9879f0f8e))) (q (q (w 0x237232ac7a31de5 0x58a340cd190732 0x58e4ce90891932 0xbca342c3d50d09) (w 0x210a179c4951d8a 0x30da033c9c500ce 0x2aec095468784d6 0x164a095c7a7168e)) (q (w 0xfbc0b091e11ba2 0x1f1c1cc897687df 0x2442362c10707da 0x20ec48946cb8fa6) (w 0x424484d8f628da3 0x1b4e4ae84790046 0x179e2f385ed1ba1 0x1c6e20d839d14a1))))) (q (q (q (q (w 0x111c4f483cb1d49 0x1f1c93a8a1a8e3b 0x344453b86930dce 0x5740068a3f1dae) (w 0x49343cf858f02aa 0x20942f48a5114fa 0x324c31e8a7b1062 0x156c30a821f221a)) (q (w 0x49d43e347379d4e 0x1b6453d8a7719f2 0x185434986e30d9a 0x249239dc7e71436) (w 0x144434385df0b6e 0x2b344498ab114ee 0x1c746d888db0e3e 0xf2c39d841b0fa6))) (q (q (w 0x18542bd81cd0c4e 0x27a410484471436 0xc6c592473b8e6e 0x26bc53b91b700de) (w 0x29ec26c8227217a 0x2dbc02088a90c86 0x82439d8a7d104a 0x27a4753855b0c2a)) (q (w 0x1cee1b98a1b0e6e 0x29ec20d86a51975 0x120c24a910d14ee 0x1cec4e68b63044a) (w 0x46c239dca1b0c2a 0x26ba3a0c55b1062 0x483c54385d1203a 0x1f1c4c088e50e9f)))) (q (q (q (w 0x29ec1e5879f236e 0x1e0c454923114fa 0x3b942c884951ba2 0x28fc3e1815d0b1e) (w 0x156c30a8a1b0e76 0x1d04528873713d2 0x3ca42eb91a28e77 0x2bda3a8d20f233a)) (q (w 0x1a5c53a84750e12 0x1df43c4841b0ea2 0x29f42ba83cb0b22 0x375426d88a9001a) (w 0x156c2bd86271ba2 0xb453d86e713d2 0x29dc2ca8a510952 0x27323aac58f092a))) (q (q (w 0x8241858e0923ba 0x17446178c2d03e6 0x65481f80b50b9e 0x1df43c3878909aa) (w 0x15d40aa85910eaa 0x49944f483cb001a 0x29842ad8ea70e6e 0x46dc3518a7514f2)) (q (w 0x73434986970d3a 0x1e7c33884470c2a 0x1d442ef920e816b 0x472c8cf44d587ce) (w 0x25dc55d920f12f2 0x41b23a8c79f0f8e 0x1274666800d04e2 0x1f5c336449d8906)))))) (q (q (q (q (q (w 0x1cdc5308b65093a 0xf8422086711956 0xd2c1ea88af13d2 0x3f2c380864912da) (w 0x26044728cc5099e 0x1c844aa89771576 0x1a14495860d0b72 0x189c39684d50ea2)) (q (w 0x467439581cd0af6 0x25d43e9841b1e52 0x12763cf80b50f8e 0x127426c85ef1d55) (w 0x1a14495860d0b6a 0x13544f4821f0ea2 0x3ca4655872b0e5a 0x73431380b5233a))) (q (q (w 0x19c420d86150af6 0x127610f8f48816b 0x133e2ac8ebd09b1 0xe5c50d826d1ac9) (w 0x25d420d8b65147e 0x1a5c7cd8f2912ee 0x13641f08a7509b6 0x29c453d8a51099e)) (q (w 0x20ac41885f90c22 0x2c7c31e8c5514fa 0x12a4338855b202a 0x2e22136c2251d7a) (w 0x45dc6be8b431ee2 0x25d45b28acd1fe6 0x1ea434a87c70496 0x15661cb8a3e899f)))) (q (q (q (w 0x3afc0b487019436 0x133c52841698952 0x29f4410882914f6 0x31542fc8a7102d2) (w 0x3c6426d86450c7a 0x29e41128ebd09b2 0x9b6338826d1956 0x29ec3e38321184d)) (q (w 0x68429589af14a2 0x9b431e910b1d46 0x1a543388cab044a 0x1d120d0c7a914f2) (w 0x25f46b6896709ba 0x294426787c70de6 0x20844148a7114f6 0x32ac1128e050602))) (q (q (w 0x29f43d486950ce2 0x682267ca7902d2 0x133c84b826d0c22 0x5a653c816914fa) (w 0x490476485590dd5 0x2d9457084830b06 0x1f1c4c08975119a 0x20a45388a7b14a2)) (q (w 0x151470283011042 0x32ac11281a1212e 0x1ea453c86950ce2 0x68653a81690bf2) (w 0x2b8417680950561 0x14ac5b2893b1436 0x2b4c4c3898d131e 0x1a543388cab1aa6))))) (q (q (q (q (w 0x9b653c86f10fa6 0x2b8400e850d0ef5 0x138c49c8b651c6a 0x1d1455b896312c2) (w 0x17442db863d0a56 0x68453e86f104da 0x1a543d481690bf2 0x8942548a750c92)) (q (w 0x5a63388cab14f2 0xdc036841721f5 0x250434c8f5b08e2 0x6861a1826b090a) (w 0x40ac4f4916b17e9 0x286c13581a114c2 0x29ec1d783ad14a2 0x142c36b82a08343))) (q (q (w 0xc6c82c916484db 0x2fd44a8801122d6 0x29443d4869b04d6 0x68453881db115a) (w 0x286c412826d14ea 0x29ec5dd8a7b075e 0xddc3bc8d2c8343 0x26044ba88cd16ca)) (q (w 0x273471d832a84db 0xac62bc86270b46 0x1adc50d83a91329 0x29dc2bc82b114f2) (w 0x29e41298a1a8563 0x1abc35a86bb0f62 0x29dc2bc82b114c2 0x1d242bc42539052)))) (q (q (q (w 0x3f8c88984d88563 0x260446689f71406 0x32441cf87a30f8e 0x167c53082b116a6) (w 0x15e43138a7104a6 0x366a129c829088e 0x22b463a85950aea 0x1614123846885db)) (q (w 0x8450d8a75199e 0x1b54363805f0046 0x3b5c688906b14f2 0x20a47b781e7135e) (w 0x2da20bc4950aa2 0x2d1c4438ea907d2 0x16c473b88c51196 0x11a621689e90252))) (q (q (w 0x14bc1ce80970989 0x3474005846907fe 0x154431d85f9082e 0xbb484b84d909b6) (w 0x79c4d789ab046a 0x47ac24a8f6f1406 0x273453b882906e6 0x79e2bc8253115a)) (q (w 0x11fc57386931945 0x1e542ba81611ece 0x12542a8858f0b1a 0xdcc549878b0f7e) (w 0x10b42bc816714ee 0xe3c91841619406 0x1f0c0938a7085db 0xa346c383b71086)))))))) (q (q (q (q (q (q (q (w 0x48c1ba8a3f03ae 0x22bc208826302ce 0x35b48038702824f 0x1334282847315e2) (w 0x2b342d185ab1bee 0x23d4476897d12ce 0xee44588955115e 0x25dc49c8f910892)) (q (w 0x239417786490f42 0x26044ba8b6515c2 0x9ca1bac6971f36 0x49c1ba8d8706ce) (w 0x11241dc88ab112e 0x3d6402388a50f8a 0x2394177844715c2 0x3e444ba8b651302))) (q (q (w 0x1a5c7cd89771272 0x143a093c6490f42 0x168c6fb84cd0a1a 0x2b8456686490b56) (w 0x1a5c7cd897516ca 0xbbc45788b111ea 0x24e47c8897516ca 0x49c32487a112ee)) (q (w 0x1a5c7cd898111ca 0x3e6c4ba8acd1b22 0x2ab2093c1270d2e 0xe7450d42738c4e) (w 0x4a43a98c8e86eb 0x370c6d4801714ee 0xede2bd83ab1436 0xdc42e783cf02e1)))) (q (q (q (w 0x183c8f080eb01e2 0x1e5422983ef09b2 0x42443c4878f0f2e 0xdcc20582570cce) (w 0x240c8ce40eb8dce 0x1a5c37f86fd1e52 0x1e7c37780eb14ea 0x3ae05a8a030e36)) (q (w 0x49c497872d049d 0x7fc3cf86971f36 0x1e641a783ee824f 0x20464e41718f1a) (w 0x5c41b88359092e 0x29d420582572122 0x96c1e783e7024e 0x298405a8a0303fe))) (q (q (w 0x1f1468d85ab14e6 0x1e7c1b98167051a 0x59c075841b1526 0x7fc094882d1526) (w 0x32075c5a914e6 0x46a424a90811672 0x3ac53b8ed70f7e 0x16a4539855b1526)) (q (w 0xf2c0788abc824f 0x15d47198aff079e 0x2040b0800d0bf2 0x12546d990191bd6) (w 0x49c53b8ed72352 0x111c54986e701d6 0x29cc2ad812903fe 0x20a075ca030b52))))) (q (q (q (q (w 0x30fc7e2860b04d6 0x1ac46ec8f29233a 0x30fa041c41b0fa6 0x46a453b91b704d6) (w 0x3ac50d808314ea 0x7fc09485a914e6 0x20e549873f1406 0x59c05ac0b5086d)) (q (w 0xf5442740eb9526 0x4674397851107ca 0x165c26c41279e52 0x1aec5308495218a) (w 0x19348e7840b024e 0x1efc50d873f0d86 0x357c6aa412794ee 0x2294566895f00e6))) (q (q (w 0xf941ea8a61119a 0x1cec4c089750a22 0x1f1c794919d0e5e 0x29d445186b114e6) (w 0x286c07582cf024e 0x15ec3cf83730e7e 0x1e2a075c41b1526 0x1c745498a730e6e)) (q (w 0x1e7c3e3898111ca 0x410a093c41b0b52 0x153412a808522be 0x42240068359018a) (w 0x40144d783cd00f2 0x87c220812714f2 0x29cc472871d033e 0x1f1c2d489811462)))) (q (q (q (w 0x106c549879f0fce 0x3b546ab407994ee 0x2c4490b861b15be 0x33c435a8a61092a) (w 0x21634987e714f2 0x20400681551da1 0x125403c86931bc6 0x10da093ca771526)) (q (w 0x2140b381272352 0x1e2c5498a7700f2 0x36e42b982a2824f 0x24003808d0992) (w 0x1e409386d5010a 0x12543df837302ce 0x1e653b8a930f16 0x46bc53985d10799))) (q (q (w 0x401437888a3135e 0x29e43e3862b07b6 0x1e450d80eb0d62 0x2a4c2bd879f0fce) (w 0x3f0a03cca750836 0x46bc2fc83cb0ba2 0x1bc47948b3b135e 0x20c53c8cf124f2)) (q (w 0x4a42d4802914e6 0x29d403c8a0303fe 0x1e2c20d84470f3e 0x46a40428a0280f3) (w 0x346c4668a731072 0x1c7c8ce9011133e 0x1e457d8b1104c6 0x1f4c3e28a770f16)))))) (q (q (q (q (q (w 0x467203cc41b1526 0x19c453c8cab0d3a 0x16ac0418a60810b 0x280c0ff81290052) (w 0x2d420d8079010a 0xa6549816700f2 0x29cc51f83c114a1 0x10426c407994fa)) (q (w 0x1e2020c99d1922 0x2c4203cc41f0856 0x18542bb4083a42e 0x19dc5fd4085802e) (w 0x15140b240b58906 0x49e135826c81d7 0x586134813506f5 0x70a0b2c241204d))) (q (q (w 0x1b643324171992a 0x257a0e1c4750e12 0xf7c736424f8c16 0x106c91f42558686) (w 0x1ddc7488ff084b7 0x9b620d91f904d3 0x23248fc89471fe1 0x106c5fa87210547)) (q (w 0x2aa458c8c42869f 0xf362e88cdc8773 0xfbe135841b23f1 0xea1ffc3e11875) (w 0xd0c29a8c790036 0x9ac15188e28077 0x105e3bb87ec8547 0x9143bc8725129d)))) (q (q (q (w 0x10de1ae83610482 0x6da224c6c71d39 0x1cd421d405980b2 0x34843a641b78ffe) (w 0x11c63be8a3688d3 0x3a5a266c6011a89 0x4e412a44cf8f46 0x108405d44dd8832)) (q (w 0x75a05dc1f919d2 0xf447754047808e 0x1d1c163844e83af 0x107c81445058632) (w 0x29408d81ca8a17 0xaf615e8bdc8a1f 0x1eec1548fcd0949 0xe947af8ff08a5f))) (q (q (w 0x25d45668b650e42 0x2f621d2c97d12ce 0x1e442c6863b245a 0x15663e18fe88a9b) (w 0x1346302860b09a1 0x21543b988f11bed 0x3fc22bbcd911032 0x2b5a2c2cd5b05be)) (q (w 0x14046e84597904a 0x135c29744bf897e 0x9741b844d7802e 0x2f9c0218ac88a5f) (w 0x1b743dd82a08b6f 0x183e2108ab08b9f 0x115a161c2c70585 0x2d22068c0d101a6))))) (q (q (q (q (w 0x1a7451340d38bda 0x111c129836521e6 0x1bbc21682391052 0x1f7c89888031406) (w 0x17e453c839f1e32 0x20a47518b1f0c8a 0x260c5a142c78472 0x38ec19581a086cb)) (q (w 0xd941cf432b8c4e 0x10b409c832b14f2 0x444c3218a030bf2 0x94c16390970a8a) (w 0x4e611c882914e2 0x1f1c5018e631301 0x29d4195869702d2 0x110c4408a7104a6))) (q (q (w 0x1f9c09c879d0f62 0x18d42c64139939a 0x201440487870f22 0x4e445689cc84a7) (w 0x79e33881e68273 0x15c02680c90611 0x201c3f08d130576 0x1eac230846508b6)) (q (w 0xab411d88290dd6 0x8541b98f01098a 0x15442f684f703aa 0x134c39c88291922) (w 0x13638981e70e1a 0x347407d809f0739 0x15e09c8167011a 0x10b469e8c711035)))) (q (q (q (w 0x282a163ca0f1532 0x2d9456681ad1a2e 0x1f1c4c08975119a 0x132c34982c7199e) (w 0x1f443f0819900ae 0x76c09c86270f26 0x8d427b8713042a 0x111c3868a791922)) (q (w 0x162c24181e70bf2 0x17b431d804d0b0e 0x12a401688290aa2 0x39dc0d68a0a80af) (w 0x25d44668b65159a 0x333c67a87c71302 0x1a546df8d3c858f 0x2a6454f842d1a92))) (q (q (w 0x12c41a182c7141e 0x4e4313802d00ae 0x29e43898c91042a 0x17e422384a90e1a) (w 0x20a42a885ed0c76 0x15e026848303ce 0x27bc4da8efb016d 0x232c5a390b5110e)) (q (w 0x4a42168d49118a 0x24dc50440b78686 0x2de2d880b71416 0xb1e35081ed1a4d) (w 0x147c232845b0611 0x286c14582c7016e 0x13424b80c900ae 0x29e42fc81e70e72))))))) (q (q (q (q (q (q (w 0x1c4c31d82350476 0x17b464881d50e1a 0x134c26d8551042a 0x1bbc09c882906e6) (w 0x13141568096809b 0x2fdc68e84810016 0x15142488f011052 0x246944057995e)) (q (w 0x242c73b8a028013 0x132402f817510e6 0x2de1ce86e10b62 0x25c26286610991) (w 0x347402b800b016e 0x48c0f982350012 0x16544ce8bf72362 0x13465784910a8a))) (q (q (w 0x4e40b3882906e6 0x2b7c2308252809b 0x20a42488613133a 0x1dd46484057809a) (w 0x13402b8caf0bda 0x2a4c09c404d9052 0x381426c4057809a 0x280c5f182292262)) (q (w 0x42dc36e842d0f12 0x32ac22c86a10546 0x59c41483730562 0x1cfc0168a1b002e) (w 0x13402b8a7b03fa 0x13453881390952 0xb602b8a7b191e 0x220a026c3a91435)))) (q (q (q (w 0xb44e68057915a 0x2de1d68a7a812f 0x25e04b80c9939a 0x4e653085a114e1) (w 0x39320eac097005a 0x280c20881230452 0x242c73b88e306f6 0x29e466a8c6b1136)) (q (w 0x29845fb826b0686 0x20a486f83ab1436 0x25a0f3c097005a 0x79c11dc02d145a) (w 0x7562bc8a7503aa 0x286a0f3c02d1459 0x15e43a982538756 0x25c094823b03aa))) (q (q (w 0x48c2088e4c8517 0xeac50d87531bf2 0xa2c2bc8a030452 0x25c41481d50476) (w 0x7542d5809683ab 0x28ca04bc02d14c2 0x75653085790342 0x276211dc02d14e2)) (q (w 0xa2e11d88ad03ce 0x1912156c09709b1 0xab42f6870d0eea 0x8ec14589cb0c96) (w 0x28d211dc0971052 0xb402b823b005a 0x100437640578476 0x1eec1d587cf08c2))))) (q (q (q (q (w 0x17b441480170f56 0x8ee02b802d145a 0x8ec26c84d71459 0x2cda11dc097005a) (w 0x14cc0038009094a 0x1c4c32284ed1866 0x136437685ed1966 0x1eec4e583ab0f9e)) (q (w 0xdcc0f380170f56 0x15c04b802d1052 0x85426c40098476 0x2451688291396) (w 0x28d44e68097005a 0x4e44e64009805a 0x220a004c02d0012 0x2dc00488ad005a))) (q (q (w 0x323c50940098012 0x15e004802d115a 0x27345308c8f0a75 0x2602b8009005a) (w 0x29ea016c067115d 0x2734538859f075e 0x29e202bca710b42 0x29d42bc8a5104b6)) (q (w 0x12a40048a7103aa 0x220a02bc0571436 0x15e02b80678952 0x34ea04bc1f909b9) (w 0x42345f340b79eae 0x756215890b159a 0x3f6c7e0841f1ee5 0x2b3439088ef1fa6)))) (q (q (q (w 0x25dc55d8c0712ea 0x10fc77741e78fa6 0x44920afc15f04fe 0x8ee3908b65159a) (w 0x224a13fc43313b1 0xe2c50d428b8d9a 0xac63cf8f26855b 0x91421b8d05007d)) (q (w 0xd743bc8345068e 0x28c201fc6a706c2 0x41c26742c78836 0x10bc53e43098686) (w 0x136423d8e148657 0x28fc5598a0286cb 0xfb43f7439d94fa 0x226a1d5c5d10753))) (q (q (w 0x5bc4cd43af8476 0x6160c284d882df 0x1d9c349871f2335 0x17e490d44018ed6) (w 0x10de6dc84c4885f 0x116627b84f10989 0x278a12bc2571435 0x329222dc9dd2436)) (q (w 0x32230c9351972 0x36fc69644659e9a 0x12c62cd8a7a88f7 0x26ca26ec59f14f5) (w 0x7ec50389ed03ee 0x7ee72c8a7a83ef 0x1af203ec07d1435 0x2262276c5ef0aae)))))) (q (q (q (q (q (w 0xc12278c2471796 0xc5445843058e66 0x3e4c2288457082a 0x2fc84c451fa1a2) (w 0x47b2299c1ef03d6 0x70411880e30b86 0x29423184670396 0x706288895e814b)) (q (w 0x1ddc5b68231a022 0x14ee03c905c88cf 0x1c1206ac4e101a9 0x176470344e189c2) (w 0x648c445458dee 0x2702315c5b70b87 0x26fa31ac20903f2 0x27322dfc6350b7e))) (q (q (w 0x280c0ff8635871a 0x19de0278ff48cc3 0x1a661c689891399 0x26ba35eca9314f5) (w 0x18d410886ed83be 0x147426c471b8d32 0x18542ca8eaf0e3b 0x26c844850e8e4b)) (q (w 0x304c0718d95017e 0x2a42b0833505fa 0x57439286152372 0xe340f989af0f86) (w 0x18d410886990716 0x10e417e850e8137 0x19dc00642fd8a66 0x2ac6ae83f90a1e)))) (q (q (q (w 0x387c84482fd158e 0xbf62b0834d070e 0x36540f19089038d 0xfe405483351826) (w 0x78e2b0843f087a 0x27cc0558d5d0575 0x2fc17e8ac71826 0x143c00681590a66)) (q (w 0x2b1a05fc1e30ac2 0x6f40618dd30156 0xb32061c56107f2 0x387c06281590316) (w 0x15842f79089158e 0x62408981c48317 0x30c0c580bf0227 0x84454989bb03c6))) (q (q (w 0x7cc48e86990c6a 0x44bc0c2409b8136 0x1a640f98e5f2112 0x111c38d809b1066) (w 0x18d410889af123a 0x198431a821314e6 0x156c36c8b6a8137 0x30e41280d2817f)) (q (w 0x2bd2069c22b24d9 0x1f0c76f41858f62 0x6f63738a1a8317 0x29f20f1cdc91399) (w 0x186c73e42cd8f56 0xe2e34a917685fb 0x30f21fcc21b1cb5 0x1e9c7dc415382a6))))) (q (q (q (q (w 0x143e3d887168873 0x33ba299c7a52011 0x1ea4125446188c2 0x15860fc86548497) (w 0x1b4a2c2c2e50b09 0x1ca405e46358db2 0x4ae1f0812a817b 0x4232ac7a91181)) (q (w 0x1a9444640118d36 0x19de3e990628cc3 0x128a34cc7c30e1d 0x12ec25f46d38456) (w 0x6de40081b68977 0x27225fc24522a9 0x1e1c2a6409d8de6 0x1b9e3908cbe8a9b))) (q (q (w 0x286a372c6e51435 0xcc450d432f865e 0xcde19b8a1a8663 0x286a36fc6df1435) (w 0x1b6c50d46e98dd2 0x1b263648a1a8db7 0x286a370c6e11435 0x1b5450d46cf8d9e)) (q (w 0xe461c88a1a8dab 0x286a19cc3391435 0xc9c50d43298652 0x24e0498a1a864f) (w 0x286a04ac0951435 0x20450d40898112 0xe5e1cb8a1a8103 0x286a13cc2791435)))) (q (q (q (w 0x9ec50d427d84fa 0x96612c8a1a84f7 0x286a046c08d1435 0x31f450d43a38746) (w 0xabe1578a1a8e1f 0xa22143c28d050d 0xa341304289851a 0x97e146825e84c3)) (q (w 0xed219ec28d0679 0xa3419f43b5851a 0x1bae14686ea867f 0xec204cc28d0131) (w 0xa341d943b1851a 0xe163d38384851b 0x97a1d9cf190985 0x1eb441f866b05aa))) (q (q (w 0x1a3216acbbb173a 0x254263471784f6 0x1c5e3e087168e37 0xd743bc87e90cb1) (w 0xc8a392c7a706c6 0xbac23343239ab6 0x14cc1bc837d0692 0xbae3e9841b2022)) (q (w 0x7aa1a4c55b1b65 0x2962233c1950c22 0x1cd600b89d5075a 0xcc619883290575) (w 0x41a239bc3e11d29 0x132239cc25908f2 0x5d239dc095037a 0x38e428b4745808a))))))))) (q (q (q (q (q (q (q (q (w 0x48c14881f30c86 0x17e473c82e315be 0x1e0c1c782cd161e 0x1eec00b86e51d06) (w 0x135c26c42cd9056 0x20ac9198c951c72 0x29c430a8a0285c7 0x38c02580de8e93)) (q (w 0x37e2eb891a8097 0x17e43b992150b1d 0x2b247b588190246 0x2d944c088cd085a) (w 0x1e8c3e38975159a 0xf747ea47518e42 0x146c23f88848eab 0x2c44363864d242e))) (q (q (w 0x290a23fc4950f7e 0xbe6091815105f2 0xb06160841b1bf1 0x146e080834706c5) (w 0x6c20c7c18f07ed 0x4820c1c1f90306 0x6920d8c49904fa 0x1fc480787d50486)) (q (w 0x1e94378897117be 0x237455d831d0d42 0x82468c88e112ce 0x2c9c6a441a587ce) (w 0x26044ba88cd159a 0x35fc78843f7885a 0x4a41fb87c70eda 0xbe450343f7885a)))) (q (q (q (w 0x163c7da81ee85f3 0x11ee23d88e28eaf 0x2faa074c0e904bd 0x3f823adc4750db2) (w 0x1dae5668b431b1a 0x4623bacf4d08fd 0x497a3bdc17d051a 0x17e47c5477f83e6)) (q (w 0xbaa3c0c26b24ea 0x25d44668abb159a 0x2642175c98112ee 0x1e166ff81232162) (w 0x236a3ced0831d99 0x106c12a47af8ed6 0x2e5c0b68e6c8f67 0x304a0b6c3430836))) (q (q (w 0xa720f2c43d03ca 0xebe18e86a1075e 0x348221ec69f0cfd 0x6c1e445318a62) (w 0xf64775401d803a 0x9ec36491d88cff 0xf5485182168f6b 0x9148b147b787ce)) (q (w 0x9ac1a7406b80d6 0x19340c2434f8d42 0xa6c03183248f73 0x498408189c517de) (w 0x14d46b483e907ae 0x45a44529167048e 0x429a192c34310a2 0x9ac5f243e9837a))))) (q (q (q (q (w 0x25d45b28981119a 0x3a147a98f508f97 0xf0c3c783310cca 0x1ec43838b291c1a) (w 0x184c67d43c38db6 0x2b9c17f80c68fab 0x14a47aa8e7b16c6 0x1cf2063c6130936)) (q (w 0xfa43b087e98652 0xcf43b343e9837a 0x28fa165c73d0596 0x294419ec0090782) (w 0x49c05a87ca8fe3 0x2d64c088cd085a 0x95c0db893f1d09 0xc412f41b78db6))) (q (q (w 0x158a3f9c7150f97 0x1d9a3fbc70701ea 0x2842388c5570e22 0x1d9e5508a4d234e) (w 0x13623fccc9509b1 0x8e464a8c9909da 0x191427d84d889db 0x3c023fdc99d0b7a)) (q (w 0x22400647ff892a 0x210c829480380fa 0x15d40a948099a4a 0x8cc10f89a482a7) (w 0x12b619084ac9053 0x4aa41ccf1918a9 0x4932095c67f1af2 0x3f0c11984c90bd2)))) (q (q (q (w 0x47c241dc55d0126 0x319c344868d0942 0x16dc15f80dc907f 0x106473f82df08a2) (w 0x119206ecc43040a 0x125436a871b08f2 0x162216fcafb04fa 0xcbc071458984b2)) (q (w 0x340a054c21b0152 0x2b243fa82a709c6 0x25dc5e988cd1576 0x3e6c37890571302) (w 0x2e1c39c8a7519e2 0x3f400c817d0246 0x29e43d1873717ba 0x29f41f080950686))) (q (q (w 0xcbe37584ca854f 0xa22271c58b1851 0x8ac69b458b85fe 0x19343638be28e73) (w 0x142628485408feb 0xdc2052c0870149 0x163a08dc11b1996 0x52c11045418936)) (q (w 0xd0c6b49260908f 0x1e8c3e3898110a2 0x27a48a290f89093 0x14e029858a9097) (w 0x193491d86c70b81 0x481089568b17 0xdc0b580048b83 0x5ae164825e800b)))))) (q (q (q (q (q (w 0x3542164c3431db9 0x157c7cb484f87b2 0x217e1f08e0090bb 0x1292430c0ad04bd) (w 0x146a252cfb51c2e 0x62c5b6451b84a2 0x186c871418b8682 0x5742a780c51826)) (q (w 0x3da4777454f8436 0x10fc0f782ff1f6a 0x43aa21fc1510f86 0x1e8c20d8e010b6e) (w 0x5e2436c8cd0df6 0x420c2564179868a 0x11409f4873a156 0x2394428914c827f))) (q (q (w 0x221637287dc90f7 0x257a3c9c79324dd 0x1b943e742e585ca 0x29ec3dd8881103e) (w 0x22365ce81e2910f 0x84c5e3488f94f6 0xc9c27b8da69127 0x155405480e30996)) (q (w 0x2f8410d8de10156 0x26bc0a380931406 0x106c5ce8873139a 0x223c23e86e9147e) (w 0x5c4408a791956 0x2a62e88a7b110e 0x136419085f3135d 0x29e42fc861b169e)))) (q (q (q (w 0x37a42c840e397c2 0x2f8c334879504b2 0x2c2c3dd84750e26 0x34046911e864f) (w 0xc9c6e8858d0aea 0x280c5f080e31616 0x273420d8cab028e 0x29d423e8b9d147e)) (q (w 0x224c34f869514c2 0x1eec00b857914f2 0x221c054858d8d26 0x4a443f40a994f6) (w 0x2232440c3df0686 0x2f1c53d488796de 0x36c43b68b96911b 0x16c46d1888f87be))) (q (q (w 0x32ac4f4820f111a 0x29ec00b80a9110e 0x1e9c1f08b728153 0x2bac084870a910f) (w 0xf8420d8b970522 0x368c385c2130f4e 0x29f453d85d9178e 0x35cc63c40a98152)) (q (w 0x42dc53a4893848e 0x111c53c88351c82 0x25145aa48978fce 0x437464088999332) (w 0x1f4c34d86491bb2 0x218690288609137 0x29d423a90910e12 0x104420a85531136))))) (q (q (q (q (w 0x17e430d8aeb09b2 0x1c2c51f815d0426 0x1bbc18d8faa8c37 0x375c6dc80ad135e) (w 0xa0c2c7800d1ba2 0x225c371861b1616 0x1c2c51f815d0a3a 0xcac2bc90791406)) (q (w 0x1f9c31382131b92 0x17642e98a7b0f76 0x28fa056c5d10152 0x2b42bc81fb1f4e) (w 0x218484840ad8152 0x409423445d388ea 0x23744708b4712ce 0x48ec0064469863a))) (q (q (w 0x8ac5d0461b9db6 0x259c3918ece8457 0x11a635088e108d2 0x1c2e53c834f1751) (w 0x2f541258d051f49 0x1362391c721063a 0xa965f085f3054a 0x1bc2568fa312d5)) (q (w 0x1c8c53a82a5135e 0x57410981090202 0x46b451f8a031cb2 0xc74385834f0e42) (w 0x28fa2f9ca790d42 0x17cc2d8834f03f6 0x2b40548a7d14f2 0x2da385c57914f6)))) (q (q (q (w 0x1f446898dc10906 0x139c133880b208a 0x439c7d283cf0dde 0x2de18e85d116a2) (w 0x216c12284e90145 0x21ec89e900b01ae 0x25ac47288a510ca 0x26bc037853f095a)) (q (w 0x298405b8a75054a 0x39640ae82130b4e 0xd3c2a18a3f1406 0x29e4655831d0d42) (w 0x5c0cf8a7d0f56 0x3f0477d8b308147 0x2d1c29686290a16 0x236c46e8469159a))) (q (q (w 0xf7c107845716a2 0x27a418e85db0baa 0x1c2c0518a791956 0x29ec00b80ad0152) (w 0x139c6b140a38af2 0x2efc49b89510022 0x2dbc3d481e302ce 0x1cfc7bf90cf05ba)) (q (w 0x2de2e88a7d0f56 0x1e3c74287cb0cc9 0x2b6c36b80d79c1a 0x433c15a80b714ea) (w 0x174453e8f7f0f56 0x2dbc6e440b78e7e 0x28a234ca7d139a 0x2b453d8579016e))))))) (q (q (q (q (q (q (w 0x1c5415d40b78152 0x3834272878f0fc2 0x2dbc53a90e10dae 0x111c256ca7d103e) (w 0x2efc1ef801089d3 0x11a40b387a913d2 0x2a42e880b709d2 0x28c2bc8a7b015a)) (q (w 0x1b5c38380d68147 0x1d22054c81f0f56 0x26bc1c082111d86 0x135c1b491b309b2) (w 0x29cc53089cd208a 0xb745b7857b0d36 0xad40548a75048e 0x2a640f87ab219e))) (q (q (w 0xe6c53981a1147d 0x29ca056c01714ee 0x2b405486e51d06 0x2a600b8a770f56) (w 0x32ac76790830a3d 0x26bc530853d0422 0x1a8441091b30b9e 0x29e453989cd14ea)) (q (w 0x44f2056c01714ee 0x26bc108900b179a 0x29cc4e688212366 0x2b4123869b14f2) (w 0x28fa056c01714ee 0xe6c53c80b7869e 0x5c53b80ad01af 0x32ac3ce9234815b)))) (q (q (q (w 0x28fc53a8a6114f2 0x11f44d786df0dd2 0x273441091b30542 0x2e743dd801714e6) (w 0x248c48480a9015a 0x28c2e887e70bc6 0x486426b40a9833e 0x23847c640ad9056)) (q (w 0xc6c037829f1142 0x325c1558a03135e 0x1a6c05684d90aae 0xda44158a75048e) (w 0x15e453989cd21be 0x43e4056864a80df 0xad653983691056 0x280c0cb81290521))) (q (q (w 0x155c64b82ab147e 0x20ac05684d908fa 0x1bc53989cd06d2 0x1292037c447056a) (w 0x18f43e4858f1e32 0x104410f815d0a3a 0x43dc51f87491406 0x5c2bd8fa9040e)) (q (w 0x273453c83e10f76 0xad47d48da2856b 0x1bc2bc8a7914e6 0x3ea451f42b594fa) (w 0xe6c2bc8a7905bb 0x2a453e806f056a 0x1daa037c0a30ba2 0x2a620d890b2196))))) (q (q (q (q (w 0x25ac40388e50b89 0x7cc2958ecf0a9a 0x362a15ac63f0c76 0x3428a835303ca) (w 0x375c1fc8d5d0512 0x153c10d84d90156 0x5c0ae851d0abe 0xfa0f2c6e30f76)) (q (w 0x108487b4289a04a 0x2bba1fcc9d71382 0x7cc1f087d3049a 0x18ec64b86450bf2) (w 0x2b426c847d0aae 0xb5a126c3691056 0x382c27285010fc2 0x1c342ab80c308da))) (q (q (w 0xda425684d91126 0x27342d889cb0f56 0x1d2456690ac85af 0x346415a88db0bf2) (w 0x15ec16b8a791956 0x208422387ab002e 0x27a410483df1396 0x1eec1508693139a)) (q (w 0x32ac4478a3e85af 0x16c416b888508fa 0x29cc4f489cd0412 0xb5e00b8a7d0af2) (w 0x11a62fc860f0e91 0x155c45b863b159a 0x2b453a84d92026 0x15ec86f83691056)))) (q (q (q (w 0x12b62ac8a02894b 0x28fc2088b650e92 0x2e1446d8cab040e 0x1a8418e8d19172e) (w 0x5c2bd84a514f2 0x81e10487a707c2 0x81c23e88ff147d 0x27a44e682090b62)) (q (w 0x81e16b857914e6 0xaec39e91710e21 0x382c27282cb0fc2 0x136438685570186) (w 0x20843d5801706d2 0x57c78e42cb9396 0x1e443cc851700b2 0x18ec2c8858f1e32))) (q (q (w 0x1eec00b861502ba 0x1664e588210f56 0x1bc05185d1040d 0x29e41a7857885af) (w 0x59c22382cb177e 0x2bbc2108748894b 0x18ec32285f903e6 0x20ac05684d90aae)) (q (w 0x1f4c06b857b06d2 0x129453e893314ee 0xb5c5ce8a73002e 0x29ec05185d100de) (w 0x127432084d880df 0x28e4128615043e 0x2c2206bc55b18a9 0x1e1c3b142d7959a)))))) (q (q (q (q (q (w 0x10fa24ec57323c2 0x20cc40583fd214a 0x38643c887830f32 0x155c90e443f8296) (w 0x2762252c1710c7e 0x78c53944e5945a 0x273439f81b889d3 0x6e60378a5114e6)) (q (w 0x78a280c26b0c5d 0x294441187bb216e 0x2d64008451780de 0x29d451f87a9126e) (w 0x208c2e883950af2 0x1bc528851704a6 0x9045ed8c8c8023 0x9ac1518f0b062e))) (q (q (w 0x42da28bc7210d42 0x44539452d8f76 0x150e0378a508023 0x10942ec891b0a2d) (w 0x1c8435082a30856 0xb243128dfa8a2f 0x47440928a7d0f4e 0xd0c8b990c9116e)) (q (w 0xa8c215842504d6 0x29f22a6c7210d42 0x15342fd85ff0a2e 0x5c53b8395147e) (w 0x145e53c89cd04a6 0x29ca214c3eb0851 0x6e400885430a2e 0x29f458e8a748023)))) (q (q (q (w 0x145e68d89d88373 0x292a008c0111522 0x29ea1e0c0090782 0x153e528854d84a6) (w 0x15e453c8285147d 0x171650183950b4f 0x2734417863f0452 0x174403787f114fa)) (q (w 0x17122eac01114f6 0x29f44e685d50c2a 0x4453d806f0fe2 0x32ac66a8c6e8bab) (w 0x191c64145d994f2 0x8c334866b0dde 0x11e468884cb0906 0x25842418b828bb7))) (q (q (w 0x3d043a582a90c8e 0x11e42ed852b1e32 0x2942154c7ad0dba 0x3ff22eac06f0baa) (w 0x18ec30a8a03076e 0xda405684d90aae 0x29ec00885d51056 0x460378a510ba2)) (q (w 0x20e2037c83109d9 0x118c72b40ad893a 0x18540a584b70c7e 0xeb42a143b78472) (w 0x3a52008c01114f6 0x22aa276c7a71722 0x20222a1c3d907d6 0x175620d8ec9025a))))) (q (q (q (q (w 0x482c3cc80531ddd 0x16547b140539f6a 0x3abc2ca8c308bc7 0x8d430a821d02ba) (w 0x17c441283c2843b 0x19a42ae80b28c1f 0x11e412c80330996 0x3952019c6e1011a)) (q (w 0x20940ed8f531ba2 0x9662f392408167 0x4821abc49506ad 0x7ba090c49504f6) (w 0x3d1c29a405380a6 0x18a61a1853484f7 0x47841128f0900a5 0x3ed428a87c302a2))) (q (q (w 0x14746d5462f9e42 0x22b430a814b042a 0x42c7fd46418472 0x1cdc325c3430206) (w 0x264413888cd10a2 0x23fc5d18bb303f2 0x1e9c1a183df0836 0x31e39880c68ccb)) (q (w 0x1d6c848808b01d1 0x1e5472240e98db2 0x1efc0a882751c06 0x3b5c006466b892a) (w 0x3702385cf4d1262 0xc7c29f8c6f0a8a 0x3218fc6a10e42 0x124439d415382a6)))) (q (q (q (w 0x4c441e44918a8e 0x2ba48ea453f826a 0x15161f084211746 0x134c66f85471bd5) (w 0x3b400645478d9a 0x1a7c3558a948e23 0x1b7c1508a728d3f 0x8cc8b246ab8f76)) (q (w 0x1b7e1ef89af13d2 0x1c562d891b3135d 0x208438a86df06c1 0x29d43d48a7309ae) (w 0x2a446d88b7246a 0x29441a180170d3e 0x1aac0f68253147e 0x29ec0f189cd08fa))) (q (q (w 0x3ea4528469f94f2 0x11f453b86ab947e 0x1a7c53e8253002e 0x1a7e5308a7914f6) (w 0x26441208851007d 0xe643f78b931286 0x379a01fc7a70fa6 0x1642fc87490326)) (q (w 0x45144f482b5031a 0x20843d580170af6 0x2d942564059863a 0x236c20884210c26) (w 0x81c22b8b17212e 0x1640cf83df0412 0xc743908a7b0eda 0x81e0838058831b)))))))) (q (q (q (q (q (q (w 0x23745b28b470511 0xf7c104845711b6 0xc740c6820700b2 0x1c8419e83b114a2) (w 0x336c53c8a7b03da 0x1a7c53984d7002e 0x232202cca7b03c6 0x3ddc8e88cd51c1e)) (q (w 0x324c3128d070a56 0x280c28088ab0452 0x1c8415184250686 0xd0c14284b51716) (w 0x336c51f87d30f4e 0x5c417839514ee 0x87c029418d89ae 0x280c3a485b102ba))) (q (q (w 0x43dc2a2803f0822 0x1aac3d38a5107c2 0x63400b857b14ee 0x29cc02c8a7d14f2) (w 0x29ec34f81e30022 0x2e7401fca61139a 0x2e7453d405394f6 0x2f041a781ec80b3)) (q (w 0x445c5ec418d9456 0x39aa103cb631926 0x8a620d83e110be 0x1152103c225040d) (w 0x63402942418f5e 0x8a201fca7b007e 0xfc53c40538f4e 0x6361298a50807f)))) (q (q (q (w 0xa9202dc05b14e9 0x2e5471f89e90246 0xc8447288cd135e 0xd0c55f8b17133e) (w 0x3782142c41b0e42 0x21cc19389af0126 0x27a45f0858d01c6 0x84c142876d01b2)) (q (w 0x1ba420d8721139a 0x280a071ca7b007e 0x51e39089cd028e 0x378410d830b19fd) (w 0x26bc5f08f990126 0x2a443989e911b6 0x29d43d4869501b2 0x38c20d8721139a))) (q (q (w 0xfc53d86e9028e 0x29cc53d818d0af2 0x2a840128a9481b3 0x3ea453e402593aa) (w 0x42dc5398017004a 0x111c3dd80d9106a 0x368c53d803f031a 0x24c8a5402594f6)) (q (w 0x38e0798da281b3 0x63401282a114fa 0x29ec37487bb002e 0x187a012ca79007e) (w 0x208c1d8414784f6 0x29d20c6c7ab0f9e 0x7b41a18721028e 0x1414d421b94f2))))) (q (q (q (q (w 0x34fc3a986f504d6 0x32ac1238937129a 0x4040848a7514ee 0x63434986dd0436) (w 0x29e43dd80170af6 0xd0c0a3400586e6 0x27340028a7c828f 0x16012803f14f6)) (q (w 0x12cc2ff85fb0fd5 0x18942e68d072192 0x9ac3d3834306c6 0x1a8439082a3084a) (w 0x1f4c25a84ed0a86 0x3eec096848c831b 0x2d9456691d12066 0x23cc0c688b71216))) (q (q (w 0x12d439086a10a86 0x7b42bd87d309da 0x32096c4a914f2 0xd42fc80a50506) (w 0xc7c42190c9135e 0x12d421288af1bf6 0x280c85b82a31716 0x1f4c22f826b0d42)) (q (w 0x29dc2d3805b0e42 0x40408485b114a2 0x442bd812d01fa 0x29e453d87bb002e) (w 0x941a1803f0952 0x273400287a706e6 0x294430e81b880b7 0x29e43dd81ed14e6)))) (q (q (q (w 0x29ec002805b0fce 0x2fb2002c03f004a 0x11e415487e30aba 0x2dd202dc6dd0d42) (w 0xec2002ca7b000a 0x1562052c44706e6 0x1c845b28acd1e72 0x3b3c87a8746825b)) (q (w 0x236c45b8961229a 0x104420a841f025a 0x1c84350831d162e 0x24b428f8d0e831b) (w 0x2d544a5894911ca 0x90420881b99026 0x5740c687730fb2 0x46b439086a11406))) (q (q (w 0x17cc2d8418d863a 0x6363f38213031a 0x1c843b987d90371 0xc7435082410822) (w 0x7b40c689cc8373 0x1eec32890b7106a 0x2942238a3f0c4e 0x104444c8816831b)) (q (w 0x37040ae8b4f0372 0x1bcc13388af1406 0x2f54644824b1f4a 0x29d412387a90c92) (w 0x46b439086a10426 0x6340f689cd063a 0x4453c80a5147e 0x1453d803f004a)))))) (q (q (q (q (w 0x1eec7cf90b6831b 0x277475791428373 0x3f4c096805b0bf2 0x7cc0f686a10e42) (w 0x3f2468c8c5d0822 0x26444c388e5159a 0xf843e985451746 0x6e453e88350f4e)) (q (w 0x1eec85b86dd0762 0x16b20dcc31d088e 0x3e9413388551226 0x1c8453a8bd50496) (w 0x15ec254801714ee 0x140c681b9063a 0x4453d803f004a 0x86e208812c8373))) (q (q (w 0xfe45838ea71a65 0x16c4ed8d5907c2 0x275439084470b9e 0x244c2d9427b802e) (w 0x3e94133828590aa 0x9ec4e98bd50496 0x27544e889c70e42 0x12a400b831d0372)) (q (w 0xfc0128005014a 0x29e40c6857b14f6 0x132c2aa87e2800b 0x17ac452805f0532) (w 0x19a433d823f1296 0x1a845f187130c8e 0xb52012c4750e42 0x20d402d8e130f2a)))) (q (q (w 0x35ac26c8475004a 0xa8c21689ff0602 0x42dc36e8a3b04d6 0x1c8435087bb0736) (w 0x59c39a8a79075a 0x3f490989fe804b 0xa8c0a387e3085a 0x29e439086a124a6)) (w 0xb7 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1080982118270435381),(4,139103321989175),(8,118205553811509),(10,36574286156379930770087941),(11,2040039),(14,11363739322896838205445),(18,5050914271747059096291674545365033),(19,544755279439118145865691381904),(20,563016478237319193),(22,402911603879095863382613444073036984762372),(25,69219305113079986491793448),(29,7261984144513478249273217291558953),(30,436884902009806879),(31,1080982121491660853),(32,77380587521269540593410208),(34,13208337187768711176199),(35,21460573363691889757585447),(36,130868802688602808906743815),(37,7674638256168252833927),(38,12953264168),(41,4612100385330925314089),(43,9335079445721493610551),(44,10268639272),(45,326706799323727390093208338625701817524265),(46,72240955565824604694970503),(51,14362288201),(53,257509664014224383753630941189),(55,8892344071654615523481),(58,114859316620756203868667949),(59,51513832128326560638222427171619938329),(60,68176163889199),(62,84121834545192),(64,110510113611816),(65,8855477612803018834121),(66,38386022452822519503333343596511436853),(68,84121834528808),(70,110510113595432),(71,5030513005692728290866910381350965),(73,110510650499112),(74,110511187370024),(75,3210026233041367851037),(76,7379346223155702169641),(77,100609676443681),(78,7464808181607777688554819541139497),(79,85772108734517),(81,626470505961059945455249776797),(84,1022603456381960985033633620021),(86,557139516531505191501025222806),(88,1720442135448510495),(89,76473450466227646342176944),(90,933473892936733721878029738015),(91,6715123806217380995113),(92,36573843258872979710517265),(93,4612077867333123825693),(94,4612194986215491715130),(95,9335137999664482885833),(97,1139543211977056444),(99,77380144826435018595885209),(100,12952993816),(101,4503205020737253030085446568378502),(102,4219251277218595687711611131314309),(104,11806281034482084618249),(105,707149264204210309),(106,304566196434990797671465861150),(107,72846082657524706085961887),(108,8560302670631463428136),(110,6491138626824078832721117382508575),(111,309519165997558267717840388125),(112,2292169807269766153997007519555616),(113,75264118336296652709994536),(115,1121506265894813760),(116,596756620619713267872695754793),(117,77380550627781392637436057),(118,8560302679977648242821),(121,8486065285986584551477),(122,127008962437172),(123,114859316620724867921518621),(124,8523364151435908800644),(130,19647295278696244109811718),(136,84122639843380),(137,66497856775239681491230772),(139,15033098265),(140,84122639835188),(141,604181237028121879175312220212),(142,8412728730129971986462),(143,702643465285042229),(144,71939646596770362039918632),(147,113945095885355379990126633),(149,4650124622541221992179312994868112137010905108),(150,8377167537955761254773703444332647),(153,1787976884513071108),(155,51177630844839428400516100105909190662),(156,14362935321),(157,71946534327728328561881216470743367720),(159,59488591578767462103986574867522838546),(160,87421443301508),(161,100615582834820),(169,64986515028775958184247428),(171,8301904128510815764552),(172,100615985488004),(175,7932924208295196221575),(176,11437229051169969790983),(177,9445746393866438967453),(178,89464532510094128935411720),(180,594280135930640709930380484661),(181,797227852612673577),(182,35061247115800046077214745),(183,108505150886873399094878217),(184,77380587593328783898837152),(188,35061247124809444355211284),(193,386576056526353756644992003909695610003476),(194,9335137994716479037636),(195,26125390024826175387184786943403835493996145197060),(197,115460348697398782632640563),(199,7748474770410060284051),(201,711647910324084761),(203,864777999537676313),(208,76473450434662860155838519),(210,309519165776233360482378162201),(211,279805582186730753591247020057),(214,115465624150917801633890374),(215,589388335077722505852585262766898217631748),(216,8781695141206379520040),(217,633898146455049152787792527496),(218,15301845109),(219,5192923329040936266926642786893864),(222,132506789158952),(223,66800826099900788803485832),(224,33854018585813373099032620),(225,9003096601389707141321),(234,1860053720004730927),(235,11363716802699946532884),(236,1720435536634175550),(237,1153060607929049303),(238,67405731857672160349945996),(239,1139534411454455953),(241,13423018081),(242,5050916743395380708505469848789033),(243,933444572833193273475675643969),(246,2039910),(248,4612172442924828844057),(251,1008893188419747873),(253,12281905176),(254,136902150586440),(257,4612122903329062166566),(259,9445746395516645925017),(262,5192920853160968417173928217772233),(266,9445746393866707673247),(269,8377167535839255460094429711097919),(270,68010010358604226440192157),(272,5866753748655930482821),(276,37783211921949165862953001),(277,7416298266895443984529),(280,63473111530030778348448003184524640300),(285,15237519568823499866150),(288,4361089480952886546018234444152864),(294,41377109986659503128010179908444004392),(295,277332120254983152427275223071),(297,16711688232),(298,19647332212729982784610326),(299,125905154768936),(300,626467785988668796629268693193),(301,4169428086949677555753),(302,125905155432500),(303,774709854475821097),(304,1026915284114505769),(308,37178527705277053681459238),(310,4058752127206559244326),(311,128462463042699176935047215),(313,14362288225),(314,8523364151435908800665),(315,11806564778851130859561),(316,127005338427432),(318,127004801294376),(319,136349643186200),(320,4612181450124217982998),(321,1108007568553533587),(322,297134626821326288816120889368),(323,819750800901324841),(325,8892402627247810994377),(326,1116998272918396969),(328,4611978782643293782038),(336,1139547611433074913),(339,230495983527727267570286357773342710848323012350246942),(341,1153045213423575185),(342,12281348136),(343,8560081975006121230376),(344,37783396443433098956496925),(345,220455974060076),(350,93091568025197764837515309),(352,287235942837641606380147515417),(353,107598678058756988312461357),(354,11363685274753373151252),(355,113945870729688861471334453),(356,11363757329598632009769),(357,42041886283444382876960848455064264745),(358,945861454538645612335081119784),(359,37783064393032572460245033),(363,227057540644926),(364,76473007717344430653481012),(365,138554371768461),(366,6715177854913017815093),(367,8523427204579470811176),(368,1052357243690878499665100554287),(369,9187564039927511048352),(370,33854018585804027250221100),(371,77380587606847829990670555),(372,4612109387032487518233),(373,933444572685569779638280314902),(374,9187564039927041171508),(375,886461786031288140784654999584),(376,77380587593335931865243849),(377,8523364150336397279385),(379,105015240130715),(380,767590532135645794230246047797),(382,118211392823431),(384,968387732828315801),(385,549707643026093256057979797638),(386,8892371093252916764838),(387,309521582115032403515944443929),(388,93091752515156500069720089),(391,980559736458795251114854268969),(392,33248928320056223494045713),(401,945823066383860684443074494480),(402,71946919720750618070805580196633452573),(404,132503030849576),(405,138548934877277),(407,5030631862446118527668895565807657),(408,132503634845736),(409,114859316620755654112813076),(411,132504104607784),(412,132503030603816),(413,4611933745546032029721),(415,8855301943827497320489),(420,72846340961486832418758792),(422,12282388532),(423,4169428067157797150761),(426,7933032307332046069895),(427,8560329705424642711685),(428,81922609283100),(430,1387141674136010772),(434,72846340952475784269037701),(435,1697917537020731414),(436,9187564039927376830671),(437,12684795956),(438,1085494519158644788),(439,626468994951359375908891959348),(440,9002857882567748780084),(442,12952436776),(447,136903560593591),(448,1139543211977195725),(450,6267898465674821210152483473072181),(452,427883750270271519),(453,13208377720165559361615),(454,12282175540),(455,16712114228),(456,12953509928),(459,12282175528),(460,15385147558008749203476),(462,1720513608335736926),(463,12953264180),(464,4612100385330925314080),(465,10268082216),(466,13909353995516412297263),(467,206723487834216),(468,114852565098911131373051933),(469,114856106887287382634569757),(471,34155954726160521744400392),(472,864791194214244393),(473,8560302679977648242884),(474,1116998272919207977),(475,571996308344734782360103657625),(476,19647258425753688349073437),(477,1396149423549374486),(478,130870721258093759498174490),(479,8560329705974398378119),(480,1139547060267655288),(481,633901773564567417596147204136),(482,96725429056282854917644313),(483,63477857623784878031817731975986577439),(484,11363739315200122454036),(485,105563586273341),(486,1153045206041075745),(493,13909408048058460839965),(500,5192893616968872978222011358191656),(503,36876296250373396387782697),(504,2324564503104732889116),(505,37479061866046405432672284),(506,37478951172067865758367772),(507,4464607518975018131481),(509,139100906020916),(510,139100905914525),(511,37781330218940160975093792),(512,5192893616968061177321394935857214),(514,1135043461982748725),(515,9445872508950931685428),(516,139100905775156),(517,16443547700),(518,115465624137407002751516710),(519,1072087509819083444718221467677),(521,134698496884788),(523,14020088509751603200051),(526,1441187618040832017),(529,584376917663376681140766351505),(532,11363757328498583478292),(535,8227810873355314585631),(536,19345137664825822487609374),(537,10201538657),(538,633898146455071686178689769631),(539,8892312538760978399368),(540,1387177408666705956),(541,139100905914420),(542,37783101291028718559936550),(543,192332887398338845852733510555731214234564855898284185),(544,968361341596360756),(545,16442687540),(546,9335174030109158121524),(548,8523427196882553733255),(549,500937686014194698329746387982416809009185),(550,2109551357672841624852033526038545),(553,9076811512392852299977),(556,1067465825119158408),(557,450657932625700365393917100060),(560,64987142393719795766599721),(562,8523364146484884848772),(563,68010157882999076662984851),(564,14094325904834191605825),(565,9445602264932790042685),(568,9039940546092196282568),(573,257522661627091298389806456873),(574,16711606312),(575,8855477612803018793106),(581,31133160660864922755940356),(583,446504633550722663928413208842008329781254),(584,8892299031260832145448),(590,8302021239695863947414),(591,136354475982934),(593,48362825751357528080531601),(594,77380587593328784234438816),(597,9335178538108174180404),(599,1022632168259496368033604354070),(600,16643792983),(602,549495783079452719),(603,1040453574142926980),(604,9335137994716411568180),(605,584378126589241337263773245580),(607,6287762396230307252567783200038930),(614,210013230948383),(615,93091752515155400356765716),(616,224306748031007),(618,20771641863224013919619664273029185565),(619,1121520016971981000),(622,16643711049),(623,85771907293237),(624,37480722248666069948809260),(625,67405547466815706261233797),(626,136352864862328),(628,15034024088),(629,881451091072486303439392251945),(631,5940558740992236617758),(632,250085953045702788528489005064),(634,15033376793),(636,9335097462319832473652),(638,37783101322570960462135344),(642,911220587149068666456068571181),(643,13577312602189103489072),(644,500951473975624096381487231757379055255568),(645,1720437186371264559),(647,9335137995816192155848),(649,42041399413999077003695193706546102324),(650,122060220588179),(651,136349643374689),(653,51181200588555841609812006112860463108),(654,1108005919286091926),(656,9445872508950931791924),(659,5030535291636561665014521515900981),(660,72846562295392469364818062),(662,1153058409174196425),(663,73752924452052735045443636),(664,2515298598248603967193475201966124),(665,14020088513049668362285),(666,11363649242107862130708),(668,86321663098932),(669,14093870985745684758575),(671,1787959290716413956),(672,1040453574143369366),(673,1783494176009527342),(675,9076883578782781874374),(676,8560329695528098078856),(678,12952993832),(679,8053588008),(688,4464580475936642949149),(689,596759038729724023150615117876),(691,76472859846120726573711412),(694,126035018222850515277357075),(695,11363649242107861958661),(696,1801492083522560018),(699,520010941839327926220216997630802838011948),(700,983142),(704,4605525852907653741202617226711445052175040516),(706,14094924818162213330991),(708,9003051565391755124776),(709,4685803655736803236726074881786002),(711,122060220711062),(714,1013428127551529110),(715,9335137992517187502281),(731,1396149973036736519),(733,8518839840797944699027570823626778),(734,1153045214363517088),(735,711654513232584737),(736,419277059835457252561782950781553643692037),(737,1365185175439756402694),(738,616566682234451104570787930137),(739,945823972488073720587438506014),(741,13909408043659810168880),(742,93693780400695191879852057),(743,9335174023513431007433),(745,40047780588730089052999092848896155689),(746,6491138630147444200003533006905348),(748,594280737404835673491810943017),(749,332154142371900545946572851062393266823216),(752,3542193746400837730332),(753,9076811512392449597590),(754,8560329705973458854023),(755,9335065932723656401095),(762,1008928926910218396),(775,76473450452716846453071912),(781,532374971318814406173913153682),(785,4464580473187998277652),(786,93091567993669817861349381),(788,11363649243207575085076),(789,6287700498321574759799280741048341),(790,2398324455052759318560),(791,38219868970687517556864845125224964137),(794,596756318240729450374000459909),(795,520002966471350726336462858948450451603460),(796,4612231016112089563240),(800,633899657354024213645322584217),(805,51509329277412593675575834034680537094),(810,130879428305966674848686121),(811,14020088513050675093573),(813,107598714970261185723138084),(814,107598678058758090038738980),(816,4464607518425933602857),(818,2535556243913018575211400597315608),(820,1062977070777794724),(821,596756922666745766791181746329),(822,10201538633),(823,767540355810700743991263117318),(827,14094753692918695297071),(831,11363757363134139375636),(832,2535581002713029497046704324870164),(833,2398346975799809458208),(834,1842040971433844782),(835,309516143055693821953406476320),(837,8560316181430479790216),(839,1035953266741813289),(844,68010194889089859217252497),(855,125357748330601),(862,16644751385),(863,116010960257179),(864,8191322730618124664967),(866,309521584107501461300270309401),(868,128108608659496),(869,945823972746265074029241401375),(871,132506789404712),(872,189666963800068),(873,5792966772361092284561),(874,128108608430120),(877,132506789388328),(880,128108474212392),(882,136905372803112),(883,279805884750290100969156108313),(884,136904835670056),(885,9150666052579048063017),(886,1139534411454455824),(893,1396146124611772457),(896,10268098600),(898,37480722248663321169739820),(901,72846304040971589207531673),(903,16710533160),(904,70125999554376894405296262),(907,8560329705973257527336),(908,37783027504065619404734508),(909,8560194582591139160104),(910,9076766471448373223574),(914,7221300427746963705813745826824212),(919,309521583959927514208957612092),(922,136896043286552),(923,11363757335096324431892),(924,66498484090637877402304657),(925,8892267502764704342056),(928,8892344071655152689311),(930,59488632143586669407084212438557589511),(932,123710024106014),(935,3568425521622208092015495920009815091633791005),(936,532350791068189452387303727135),(938,11806425149670294986797),(939,569519521387264314457717989526),(941,1085493418036633736),(947,767598995169893507983779209257),(949,124829523650764230888316990),(954,8855477612803018793113),(957,5030513005692728290866909575946281),(959,57127685373382296546582590),(960,933471773848556985929699876905),(962,45641561925969211262689333),(965,13422764057),(969,1139540462862303411),(985,2398324456700952944662),(986,1040457421293019176),(987,20771134706411903997629874393642631184),(988,9335137995816191992004),(998,8052884153005523859052699559600149),(1002,9445818456959310553295),(1003,968387732626989209),(1006,1139547611097530583),(1012,8892407130296608497704),(1016,16980385856),(1017,42540427889220429376047691204699529257),(1018,1139537714687353033),(1019,76473450493252543580921908),(1020,77380144799409572540940448),(1021,77379997225455333127299232),(1023,71637415141873852511551689),(1025,84122438541352),(1030,67103316016415098771914884),(1031,9482765964655509372982),(1044,1013398437380734992),(1046,4611978784842451255318),(1051,16624095218389588881104917),(1052,68010194902618253036880031),(1053,574472188497092523602652307496),(1054,218254266122244),(1055,609136625549358437523426361487),(1056,213858904293420),(1057,222652312633348),(1058,3318039),(1059,7932816108158431928453),(1060,299612923607752568314836262918),(1061,9445872500154033184796),(1062,96716463925156080141918229),(1063,14020088509750529450037),(1064,3547445),(1065,1391642524783001622),(1066,216057927548972),(1067,111225344864161882050388047),(1068,1878034033922203674),(1070,72846340961481333920702609),(1073,9445872500154502996125),(1075,299615645498825792032900194333),(1076,3252501),(1077,212942311368808125136680042500),(1078,1072092646425507117296733274116),(1079,3514653),(1080,3350807),(1082,14362091545),(1083,3514649),(1084,3547417),(1086,1067476821644779680),(1087,19647258425752038611853334),(1088,2398324456700885835801),(1089,14362935417),(1090,1139547611097391144),(1091,309504656895294362931437994008),(1092,3547423),(1093,3318049),(1094,8053391384),(1096,3252517),(1097,31133566403657354145243156),(1103,3449129),(1104,3481897),(1105,8412152194057900466201),(1106,3547433),(1109,217707194990636),(1110,1139534415212847257),(1111,222105241501740),(1112,224854020571180),(1114,702640713217089569),(1116,287230501269316142261225070612),(1123,3137847),(1126,3547447),(1128,1787978535861379090),(1129,218259904036963),(1130,9076766473647195152519),(1131,11363649248705133256724),(1137,11437445230550093045801),(1138,3547457),(1139,93695551328666361425813529),(1141,3252549),(1142,3318085),(1145,3252551),(1146,3318087),(1148,3514697),(1149,224307217989731),(1150,15385134060406556999730),(1151,4611978782643293782045),(1154,3318097),(1155,3318105),(1157,3383607),(1158,8560302678328783478967),(1159,49186385326458575875424773454640259110),(1162,881506399244266231986032812052),(1163,36574286156368385428193288),(1164,36574286156377732552196128),(1165,37783101318059662709833774),(1166,16711606324),(1170,29017724957496355706208286),(1172,126034354072493372836585513),(1174,3514721),(1175,36574286156377731746758687),(1176,8892371098750474723463),(1177,1134992872366907445),(1178,1026930674324283433),(1180,3416421),(1186,3449191),(1187,3481959),(1195,6247269378149671555080555692457990),(1196,1153060609405583580),(1198,8892362091551219843205),(1199,33854018585804027250196524),(1202,4612194981816907989030),(1203,3481969),(1206,15237560107816880586802),(1207,11437373174605322534943),(1212,4612231017761222754364),(1213,93394131796240165501386805),(1218,562997785868541983),(1221,77380144857964065217847501),(1223,943345372953688209717109497897),(1225,3137845),(1230,9445746393866841956512),(1238,16711606336),(1275,1396163716932083743),(1277,1032478867289171909012273487901),(1301,16711360566),(1302,136352864600089),(1306,13423018105),(1308,8560320698774203703348),(1327,255035295425001063863829135382),(1347,11806479192864413949969),(1353,14362288153),(1365,13422764129),(1366,15034138745),(1367,84122438606985),(1368,210015110283326),(1369,1720443783440949279),(1370,110511187443849),(1372,1720443783642275871),(1373,3416445),(1374,7564052382712138514580),(1377,14094708639879320035350),(1378,1013432525530955935),(1380,1396149973036736534),(1381,34155954825241363753639967),(1382,3383679),(1384,4612194981816908087344),(1386,11363757328498918924313),(1387,9445818456959444811977),(1388,176478999003198),(1389,130300450308196),(1394,9076870067984168173734),(1398,113260906021007),(1399,4501428928088392564768),(1400,111225640025578959729721392),(1404,42540427933790799723709891247849513001),(1405,1040457422434017446),(1407,1040449725517078678),(1408,65974992961560),(1409,210015110414430),(1410,1459226207484157956),(1412,210015110414398),(1413,999917328266420359),(1414,1720442134173589559),(1415,1720443783441031223),(1416,1071983720276877513),(1418,4612077867332318519321),(1419,4501500985682430394400),(1423,9445818456959310438560),(1429,9445872497403911602276),(1430,16980549684),(1431,13577348635934461657136),(1432,3320765255823988736044),(1433,968384434159108228),(1435,77380587570808036982833302),(1436,1108003719121903763),(1437,36574286156377732686512160),(1439,86321931657268),(1440,84122639171612),(1442,1044947826982305928),(1443,3416373),(1445,9445872508949925167261),(1449,88520954478656),(1451,725163659088871452),(1453,3449209),(1454,299616552193046382318341840913),(1455,299616552193046385068060434461),(1456,299616552525263421529548652561),(1457,1013428126947205273),(1458,3383655),(1459,215421214167891416914290016281),(1460,63477857623784878031817731975785250847),(1461,76473450493253093336817872),(1462,210013029646387),(1463,1139547611097391305),(1468,72846562326919316090921136),(1469,633901471333153050184327495877),(1470,9445746390018014355616),(1472,115460976102887664130965566),(1474,37783101291024319976439840),(1475,84122774044702),(1481,309521886338902304169849552916),(1482,11806353092075787296797),(1483,35061247115800046077214740),(1484,1711436584387518493),(1485,74357940935342691024519315),(1486,16711360552),(1487,1441205211434975263),(1489,1711436585662906428),(1490,711637467111366709),(1491,1711436585998581820),(1494,1396151622304153638),(1496,4501428926438655279142),(1497,309520072064607569498224345126),(1499,76473782561670216627486877),(1500,86321931657350),(1501,16711360564),(1502,16710533144),(1503,16710549528),(1504,16711360576),(1505,16710631448),(1506,37783211921949166332772384),(1507,16710434840),(1512,594282856124500891624589729940),(1514,3726535069304258691113),(1518,11363716799950899028004),(1520,1139531116677685405),(1523,1396149973036736550),(1524,940932357460513315244919529476),(1528,89466672372965464705728553),(1530,1396151622304178214),(1532,8855464076159572877366),(1534,287221736446443471758726299680),(1538,37783433354935644281241632),(1540,7748821399743472791143216371433527),(1543,89770933429067899971493926),(1544,63473172402020505893931246749171007532),(1546,93694038664121072536961028),(1547,4169428083101386858537),(1550,75566055071195379098968221),(1551,89464680070542517336350758),(1553,8117414155484079988869),(1554,11437373174605322436639),(1562,1396146124611698710),(1568,76473745654669070161535025),(1571,14020088513050473570349),(1574,37783101313563761341874224),(1576,19647332212727234408218646),(1577,68009604521225754697244822),(1580,8302025743298712887456),(1582,11806479192864883712025),(1583,1720442133703827487),(1584,36573843258872980180303901),(1585,36574286156377732552065055),(1586,9445818464106941358256),(1587,113260906135695),(1588,89464347903039054343880729),(1590,1720442135448969310),(1594,1040455223410835663),(1597,118210789040275),(1599,886399224120123076028819497001),(1600,4095641104608263618604),(1602,136901479374935),(1604,287236245327382478658266857508),(1605,13208377720715449483334),(1606,13577312604388663361577),(1607,16711688244),(1610,9445818456958974943392),(1611,9445746390018416697501),(1613,136904834941000),(1618,1035937873579024425),(1619,16912425077),(1620,107601666449312979251273769),(1621,16108011631),(1624,2535603292889062655211326757535792),(1625,9445872500153832145056),(1629,299612925378716573780503093289),(1630,1153045214563803169),(1633,1080943079768596521),(1634,940931148534693700615275003949),(1635,34155880939179279103795225),(1636,13422764119),(1639,15301812341),(1642,131951059410985),(1643,8892371098750475092104),(1644,1117010368754810905),(1646,1153045214429700129),(1648,945860547475350514149565907006),(1649,4612194981816908169281),(1651,1026930674324349033),(1652,1720443782971269151),(1653,9298194926832661831741),(1654,1950094376000806937),(1655,1080973869852729385),(1656,131956697145449),(1658,1080990369707925609),(1659,6288121451133903653367538870837301),(1660,138553766912117),(1668,13208377720165559099433),(1669,999917328266616967),(1670,210013231210558),(1673,138003139313814),(1675,14094708639879320035353),(1676,11806425149670160670752),(1677,16643792921),(1682,1396149973036507155),(1683,1117018059497611305),(1685,1720513060794449982),(1687,108202698242202934377373737),(1688,1720435537305067551),(1690,1004420928229703839),(1694,7261716721353962852075719434764389),(1696,11437373169107428777991),(1698,210013029621791),(1699,7932996253789706584092),(1702,1711436585461653564),(1705,1711436585461653596),(1707,1040453574142976132),(1708,118209782145156),(1709,210014908588079),(1712,1040453574143393993),(1714,8458022326779099100543935393898502),(1715,113945095885355380191453225),(1718,544994935452770372),(1720,107598678076773038438522948),(1722,107598678058756989990314020),(1724,33853944789819433645621292),(1725,210013029621815),(1726,210013029670971),(1728,14020088513049668231213),(1729,1441220604597854240),(1730,108312969494662),(1731,89464348029139843910148101),(1733,7932955736241568268447),(1735,118203875909655),(1737,107602773289986198843457572),(1740,1819489987478298665),(1743,968389382095954055),(1745,16710549544),(1746,139103053660317),(1747,76473561164703735578198173),(1750,31133566412661804285370376),(1751,89464311009554755215458329),(1753,8560329699926614810760),(1754,122060219670551),(1756,132505782591689),(1757,4612122897830362996761),(1758,9445872508951535780027),(1763,60754426100887967289737362),(1764,13422567449),(1765,132504104681649),(1768,981902929958609095),(1772,37783433323410446352719904),(1773,1040453574143320214),(1774,9076766473647598149791),(1775,8560329696077853892743),(1777,8560316181430479683716),(1781,8560316185279173566662),(1782,8892375589155761168519),(1786,107599010100150317097787465),(1787,7261909808262209505806627541467208),(1791,14020088513050138124341),(1792,1072091135268264128056886992937),(1793,74357203016031898994720918),(1794,9445746389468392456351),(1796,68010157747890537482051728),(1798,9445872513900143747292),(1800,74357535124984168784773257),(1801,9076811512392851906713),(1804,999917328870596761),(1805,12953509940),(1806,14093821435703349223455),(1807,8301967182756440096913),(1815,77379554472068518281207965),(1816,77380144848956865694474416),(1820,9445818456959444656288),(1823,1396151622304153622),(1824,4612194980714980483113),(1825,9187491980684071280800),(1826,9076883578784056991945),(1829,93091900341310668878880793),(1831,37782437136186119910039598),(1835,66497856775238581711192197),(1836,16711606296),(1838,7416307274094698725521),(1846,19647332235249081641074710),(1847,11806208975237504278545),(1851,1396146124611641369),(1855,11806353092075787255839),(1857,9187577559523157352663),(1858,9335137996365948010660),(1859,9445746397715937599641),(1862,1153045214430625887),(1866,11363757332347545362452),(1868,9482495732737499103368),(1869,8560257636834548449415),(1871,138003609215111),(1872,115466288269738199998799927),(1875,1013428127148531847),(1876,11363739317949035880468),(1878,477893217953014655491589079172),(1879,8302034745000006516893),(1880,1441187618913247257),(1881,1711436585125765173),(1882,1013428127551135879),(1883,8892362091551219982469),(1886,8302025738900263403679),(1887,4612194981816908365865),(1888,1441187618913443888),(1892,1396151622304178198),(1893,11437373174605322559513),(1895,111225344864159681416273961),(1901,7933005263191407755399),(1902,11363757328498919055401),(1904,10921224649951651635208),(1905,36574286156377731746750481),(1906,1108007568822427798),(1907,131407076245681),(1908,8892375602350102446216),(1910,9335137994716412084412),(1911,7932955736241568268438),(1912,1008928926910234782),(1914,123160269267102),(1915,1013430876397371487),(1916,30829748465705265861550086),(1918,8080498149338322731155),(1920,8744801651410163278022),(1921,1040453574142902404),(1922,131957436039345),(1925,3320765255824324354092),(1926,36574286156377731746750493),(1927,7261830578286269596025549368918022),(1928,1396180210076278806),(1929,9335137998564367016093),(1930,981889732597473426),(1932,123709689569481),(1933,1080990367828877417),(1936,999917328065290393),(1937,421966752096624259329823143097241952206852),(1940,563016480854884414),(1941,11806208975238309601309),(1942,72846082459332233862955144),(1947,1130538761300140182),(1951,1693422187489140777),(1954,9335178538108174434461),(1957,4612077867333123825689),(1958,1040449724912705683),(1959,9445818456958974550161),(1961,9335137996365679403184),(1962,9445818456959444263057),(1963,1616859344019447902),(1966,1396163716931960851),(1973,36574286196931572561330238),(1974,1040455223410417811),(1975,1040455223679312073),(1977,3505273228957730586668),(1979,123709689569425),(1980,122060220711091),(1981,9187491976835109413023),(1983,141303955292272),(1984,36574286156377731746750489),(1987,1441249191900184631),(1990,1441187618107940889),(1991,113945095885364726040289321),(1992,107598678058756990325727277),(1993,1842007985816510510),(1997,206716307046501),(1998,4464580491880165728294),(2003,37782732329121247551463465),(2004,4612194981814492127285),(2005,4612172442924828983328),(2006,34156176249234388490338350),(2009,37783101291024319976538160),(2014,97925795618181276881854485),(2016,210014103412795),(2017,8302034753246343700625),(2018,11843354688055209811990),(2019,9335178530961617551548),(2020,11806425149670295044137),(2021,14020088509751603486811),(2025,1720443784716410974),(2027,11806479219254303899693),(2028,30829748429675369062522886),(2029,933444573054567718107344601165),(2030,63476924625512144645910558988810158120),(2031,222105711403052),(2032,15237519568823499931710),(2033,1153060607929049247),(2034,11806208975238779445265),(2038,299616552525263421529548627985),(2039,299612923976687449788758859793),(2040,13208422760010325221414),(2043,299616552193217536697978773545),(2046,16711688246),(2047,11806353092075787198481),(2048,9335115478367811158180),(2054,945862663575195233759448121438),(2056,1720442135247331383),(2057,93091014645392451370721300),(2061,9335137994716411928752),(2062,8302025743298309906577),(2064,10920940892388331790341),(2065,1013398437112299536),(2066,11363487112520941248532),(2069,9335137992515777699993),(2070,9335079443514820132892),(2073,108202919607636518030991401),(2074,9003096605238333579460),(2076,111225344855152482161532969),(2080,113945723119710775861354537),(2082,1819489987679658030),(2086,107599010140684363212816420),(2087,66497856775238581576958099),(2093,436884901539864605),(2094,1720442135448633391),(2096,1000371018179327175831755169845),(2098,13577312604388730609711),(2103,9335137994714801250492),(2105,9445818456959310045329),(2106,9335137992517052792977),(2107,77380144848943670346776751),(2110,9445872502354197463197),(2115,1013431426824650909),(2116,123709890871453),(2120,1085493418036633764),(2121,4612231013362907389981),(2123,139103322218702),(2130,8523220018653901873302),(2133,11806425167262682431505),(2134,14093821435703147896863),(2135,37479061866046405432614940),(2137,6247269378149671555078905619709958),(2139,1153058410315161801),(2140,1085494517682479270),(2143,8892344075503443386521),(2146,9003096602489420095689),(2147,8855464099249048592480),(2148,11474383777786751598630),(2152,1441187618040913952),(2154,68010268698597895616839708),(2157,9335151509363181977757),(2159,1121528813736173783),(2162,7416415363784491827345),(2165,19647295310230786880356356),(2169,34155954856764911877791785),(2171,37783101291024319976538153),(2175,11806208974137992618001),(2177,4949482416688578006461015777263749),(2179,1004404982089474194),(2181,8302034753246343667857),(2182,9187564039927510933664),(2183,13577348635934797389872),(2185,9445746389468392448153),(2186,14093821435702678134815),(2188,111225344864159680141066285),(2189,97019248719316160239206408),(2195,8892344073854175944857),(2204,900825484429361177),(2205,900819986871140377),(2206,14906410425564845744160),(2207,126034981293335217824931860),(2208,67103537435885281555505302),(2209,70125999540867744992256132),(2210,139103322218524),(2211,1819489987679600669),(2212,2250741493063529701382),(2215,13422485529),(2216,7563570437072225681452),(2217,35063018025749120331128852),(2221,75566055071188231870718099),(2222,71939609662745419927773329),(2224,1139543212379906212),(2226,633901772974222031897009561653),(2231,1035937872303808537),(2233,15237519568273140015145),(2234,14093861959301754970135),(2236,11806208965891655467037),(2238,36573843384974869593858077),(2239,1720437186975457367),(2240,1044949476249731207),(2241,1860034479222349855),(2242,1441187618913386543),(2251,13909408048054568132653),(2254,563016481257619518),(2255,4021822604766240948252),(2258,549710363109187388973622886534),(2259,11437445226701668032543),(2260,8892371100951109099721),(2261,210014103363639),(2263,4612231017761222754396),(2265,9445872500154502979729),(2266,11806425149670160539665),(2270,563016481458937918),(2277,14020088509750731038780),(2278,11806208974137992667153),(2279,1085494519158989007),(2280,11437445226701668032534),(2282,96718677764131257546350633),(2283,131406069620886),(2285,11363757328497979400217),(2288,1108009218089869462),(2291,11806208975237504294929),(2292,8302003219252859297939),(2298,37783211921949166198325279),(2302,633898146602654646518383493313),(2303,111234310031324049505558573),(2311,563016480854868028),(2313,7933005262641651941521),(2317,4612231011163213062175),(2318,123710025162956),(2321,13423386765),(2324,85772107948053),(2325,8302025743298712567953),(2327,1013432526134952140),(2328,9187577559522687508681),(2329,1153045214564819104),(2330,11806425149669824995345),(2333,7416311779893550694533),(2336,8560316192426267582662),(2337,36876406930837838443765801),(2349,8707800064226497757277),(2357,8523409190181364228249),(2362,933473892936810283072366239785),(2364,299616552525263421529078882321),(2366,93091900341310668878880788),(2367,108202919607636519910367311)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695528 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x295c02d839b1475 0x2e740b38735004a 0x8140704025875a 0xd3c515405b8c02) (w 0x140128b9d03da 0x1653c8a7b007e 0x7b453a87a90581 0x29ca012cffd0e7e)) (q (w 0x78c4e6802521be 0x29442a7800514f6 0xfe86f84e8804b 0x2b3453982cd1b45) (w 0xf843d38ba3130e 0x2960f1888514fa 0x108406183cf0899 0x26bc501819309b2))) (q (q (w 0x45148d988630faa 0x60c501414793d2 0x32544d7886f044e 0xc5418d88bf0a06) (w 0x404c84b846f061a 0x41c165889309e2 0x91c0a3819f07be 0x3a0c3498a7714ea)) (q (w 0x5c0398a7309ae 0x207c052803f088e 0x280a01fca610f56 0x29cc41589af1e9e) (w 0x264447290ff1d62 0x29f43d383e11746 0x1405281e3007e 0x2734012801114f6)))) (q (q (q (w 0xfe0fe8a50804b 0x12a453d80050e7e 0x2dbc53e40a5804a 0x29f410983a0828f) (w 0x2e9453e418396de 0x64e0c18da2831b 0x83427d845307d1 0x20ac30a863b0f06)) (q (w 0x5c2ad923121be 0x6e63718b6f0f76 0x13dc12680d90479 0x114c1f487fb09f6) (w 0x20ac0dc8783041a 0x29cc2ad923121be 0x1eec00b819314fa 0x12a40fe86e316de))) (q (q (w 0x1de43a240d98e7e 0xd844ab8295052e 0xc540f292291726 0x2d9487f8457135e) (w 0x107c472887910a2 0x1f4c5e28991130e 0x51c3d383e11746 0x5c53b821301b2)) (q (w 0x2dbc0c68183147e 0x23947588a02828f 0xf843d38ba31322 0x48c43c183b11ef6) (w 0x3640a38a7d14e6 0x7f45b78011014a 0x1439f80250952 0x2ec2012c9cd14f6))))) (q (q (q (q (w 0x29d2052c47b0ee6 0x24e445089470076 0x238c46288c9168e 0xee51f841b14ee) (w 0xea06cc2cf1541 0x5c3ee839b0dae 0x1e9c1148a2a8077 0x2e745e0803b14fa)) (q (w 0x4453d8005004a 0x460978290800b 0x1f4c5d1919f0fd9 0x3f7c3968310804b) (w 0x1a441e88431156 0x9ac052403b80c2 0x1861a184850d4e 0x371a034c6b918fd))) (q (q (w 0x82c47f40a583c2 0xd7c8a48362828f 0x6360028a708307 0x1c8420d8ad91729) (w 0x1db47ab41939602 0x12fc2bf81832066 0x10941bd8d411eba 0x43cc86488b70856)) (q (w 0x1a841a1872122e6 0x16742bc819304d6 0x29e451f818d0bfa 0x60c6428a7a8307) (w 0x60e53989e9031a 0x60c0c9c7f114f9 0x78612991388373 0x22dc48591d122dd)))) (q (q (q (w 0x41c89d812f1d2a 0xfb453d8017031a 0x63453d81b903c2 0x29ec002837e83c3) (w 0x3240f0c1e103c7 0x1fb4303891a8193 0x26447e9917f2356 0xd8445b8851159a)) (q (w 0x1c841a187a7096a 0x10940d741e58fa6 0x12d44a581030216 0x1f4c03481e5087a) (w 0x9ac24283ed0f4e 0x145388a4f1602 0x28ec53d81e10e6a 0x1a60c181930192))) (q (q (w 0x32652d83ad13ad 0x7840648e5900d1 0x4bc3d9406994f6 0x63410485a1147a) (w 0x16840c640c980d2 0x3260f180c8835f 0x29ec5e380b70af1 0x78616e81ec816f)) (q (w 0x2d945668f730359 0x301446d86f90dee 0x10543e9831d1a32 0x1a20f1d0f7083e) (w 0x3240fd80c9016e 0x106c5b3406994f2 0x2e7451f89cd0412 0xf7c53d800514e2)))))) (q (q (q (q (q (w 0x28fc1a78a76816f 0x6e453d8017016e 0x39646638a74816f 0x2dc3de90b708fa) (w 0x60c53d8a7d1042 0x1a653c80690372 0x9ac74a812f10a5 0x41c53b8a3f0686)) (q (w 0x6345e1801707da 0x29ec4d68a7b0a9e 0x78453d40b780d2 0x32653c80b700d2) (w 0x60e064847d14f5 0x1de41a3848b1915 0x177c5b28b4715aa 0x1a0446d88dd0bae))) (q (q (w 0x41c1048c5d00d6 0x3964350831d07da 0x2dc034818d03da 0x29e453d80c90306) (w 0x16745e1406993d2 0x1453d8a7114e6 0x1408b8a7080d7 0x28ac1a7888c816f)) (q (w 0x5c53b80b7139a 0x1ae53c806b14f6 0x236c31f92351051 0x69c565890b0bf2) (w 0x1f3c3de8a3f1d96 0x17c43d5914f0dd2 0x2084034801714ee 0x29e40358a7d0fe2)))) (q (q (q (w 0x3260028a7b14e2 0x280a0c1c0050271 0x3c64322821f0dce 0x1ef485b8a7505ce) (w 0x1a840c1834f147e 0x1eac3f88a790192 0x1a400b8a770be2 0x1ac53d8a7d1042)) (q (w 0x28ac1a78b9c8193 0x3243f88a79139a 0x5c0358a7d14ee 0x20400640c994f6) (w 0x2b348bf4081811a 0x3eac46d84891236 0xc7410891b503c6 0x43dc20a841f0d42))) (q (q (w 0x16740c6408d87c2 0x6e65e18a7a834f 0x17e4295855d0bb1 0x20bc00b8e430c8a) (w 0x422470285c483c3 0x16843508a6103c2 0x294411a882f0a9a 0x145388a771786)) (q (w 0x3240348a7b002e 0x396416e41e180d6 0x29ec0f1c01714ee 0x60e0c180c903c2) (w 0x78453d801701c5 0x1bbc21140e38192 0x17e43088c4d09b2 0x157410f8ebd1f86))))) (q (q (q (q (w 0x42240ac8e1e83cb 0x26bc2ae85db03ca 0x280c04687ad0dba 0x3cc7208a75147e) (w 0x1c843508b15002e 0xf8418e8fb30822 0x38c034818d0af2 0x29ec0c181e10192)) (q (w 0x29ec0f081e300d6 0x1322034ca790192 0x1e3c742406b8366 0x3d144f4408d9c1a) (w 0xd0c7368255079e 0x8248a286448193 0x156c20d80c903e6 0x29f4150878714c2))) (q (q (w 0x29ec2a780690dca 0x6342d0812f016e 0x460c6854f0022 0x27a45018617210d) (w 0x7fc88686450b7a 0x156c00881f30412 0x1a453d85a114c2 0x28fc05b854f031a)) (q (w 0x45a008ca7b08fa 0x63403480111056 0x7f41d8401194f6 0x1a439f8a7b035e) (w 0x255a05bc01102ce 0x1fc453940c98cee 0x29ec2d0803e81c7 0xfe0c680690e7e)))) (q (q (q (w 0x476c5018c9713d1 0x91c1f083851e96 0xa841068a7514fa 0x29cc2ad882b216e) (w 0x1cfc00b8a611936 0x1ef4008818d00d2 0xfc0d38a7b016e 0x7d44f24011835e)) (q (w 0x29ec00b80d8807f 0x1d8205bc0690e7e 0x2b6c4d7871f0abe 0x267c57c8fff103a) (w 0x23343e887ab11b6 0x2ec47bf8a7d1216 0x17f420d8fa7175a 0x1453880690e7e))) (q (q (w 0x445df826b0686 0x298453d801714ee 0x33741ff40d99936 0x106c5d980610ba2) (w 0x9ac1f083430f4e 0x29dc5df8bc31056 0x2e740028a71002e 0x1a453d8011139a)) (q (w 0x17447468bb080c3 0xd0c20d80530fa6 0x440dc40538ab6 0x45e00889cc81e7) (w 0x36453d405980b2 0x16407980690e7e 0x160028a710b32 0x29f451f81a114ed))))))) (q (q (q (q (q (q (w 0x14539839b002e 0x36653d811700d2 0x1860028a7300c2 0x2dc135805314c1) (w 0x14539882b00b2 0x1f9c030806914f6 0x29ec5df80f301b2 0x460425340058022)) (q (w 0x16dc7ec40118986 0x1e8c426836080a7 0xafc88c4059800a 0x1a6555800480c3) (w 0x2de4f486ed1405 0x14764812510d9 0x141c49240d9919a 0x2f42188b031ab6))) (q (q (w 0x19fc37b85d70b8e 0x1e8c08390930d8a 0xef2079c7d3000a 0xd146a28427039e) (w 0x25d4566898107b2 0x11c33d41178fa6 0x105c1b041258cf2 0x4920acc0050f46)) (q (w 0x1c843bb87790a76 0x63633680048307 0xf0a051cbe10145 0x2e9a0d0c8250a1e) (w 0x69e00283eb0dfe 0x1e8c759919f109d 0x472c30581af800a 0x143d183d91a8a)))) (q (q (q (w 0x73e05b8a7c8373 0x38fc2db90eb00b1 0x4241a182e10836 0xb140ac40598202) (w 0xefc006415987d6 0x143d181d683c3 0x1e8c15e8ec083af 0xde20f1c3dd000a)) (q (w 0xd0c21284390c56 0x1cdc3158bdc83cb 0x1e8c20d8ec901ee 0x1f1a07bc3e1000a) (w 0x7b600287a3232e 0x120fac71f1315 0x425c3f941fb8b36 0x458438387b1206a))) (q (q (w 0x20948e7864d0d86 0x1c14284874c8453 0xd141eb83608497 0x29ca126c0050f46) (w 0x14c5fa42538326 0x3c646d940538836 0x29ca144cf6f04f7 0x16a406a41cf839e)) (q (w 0x3e043a5850720ba 0x4194394850b083e 0x35618980050f46 0xa56364864d2001) (w 0xa5e00285a904a5 0x280c24a815d0b1d 0x2a4c5308749147e 0x63414dc5a914e6))))) (q (q (q (q (w 0x15746d942a3800a 0x26bc152c6d50126 0x3e041908a9314c2 0x29cc0c687a30546) (w 0x75c02980050b52 0x1f1c4c08851119a 0x1c42151c0050f46 0x1b5424a8f6f18f6)) (q (w 0xd45498a61147e 0x5cc89e85d51086 0x35415181090202 0x23944668acd12ce) (w 0x1f1c4c0897512fa 0x16a4539818d0f46 0x35614b8a77000a 0x5ce52783911479))) (q (q (w 0xff2151c8250081 0x209406182f10e66 0x2cdc0aa823c8553 0x24c04086450552) (w 0x46a49208deb1e02 0x28d424a855b0692 0x29cc53c86cf104a 0x2a4c22380050b52)) (q (w 0xa5c53b8a7d000a 0x1ed451f40d581aa 0x31ec23f42a994ea 0x98c2fc8b80856b) (w 0x233420d8bf519ee 0xaf64ba8acd1302 0x27a2160ca350009 0x3c444083cf157a)))) (q (q (q (w 0x28fc501816d09b2 0x3db41088c7515fe 0x26bc2ba8b3918f6 0x3c646d980930102) (w 0xb0424a8f6f0766 0x29cc14b8a770f7e 0x1a4c00287a30b52 0x16a400240d581aa)) (q (w 0xb16549800481e3 0x168c00240d581aa 0x2da06ac0d50597 0x5b40ff82090422) (w 0x16a4539829707ba 0x35606a80050f46 0x3b438b879501f1 0x16a45398f6f147e))) (q (q (w 0x3540b6c4950daa 0x29f453b80050582 0x36206ac0051526 0x143d188510c4a) (w 0x29e206cc9810686 0x1ac435b8a750452 0x3643e385a914e6 0x29dc00287a3052e)) (q (w 0xc7453c40d981aa 0x8cc7c690750423 0x29cc4d781cf228a 0x10848f38f2b13d2) (w 0x29d43fa9142839f 0x1f1c34986b101da 0x28fc0e788df16b6 0xb0424a8f6f0536)))))) (q (q (q (q (q (w 0x16a4539829714ee 0x354002818d0f46 0x2a4c53e80d90af6 0xe4451f40d5800a) (w 0x99c03c840c81b3 0x5d203cc6a50e5a 0x211440a803b027e 0x16147ef8323024a)) (q (w 0x1ddc3bc83470306 0x15841268c6108a2 0x82418483c5099e 0x21e4472810707be) (w 0x2b345b2898110a2 0x143d187c712ea 0x20743b9927e8077 0x4fe20d90110aee))) (q (q (w 0x451453c88251655 0x15bc09f872114e6 0x16dc1e790451086 0x16475482e11a4a) (w 0x25f41a1841b03c6 0x260442888cd11ca 0x25d4566857b16ca 0x1412987a30f8e)) (q (w 0x3c3c395848c80b3 0x225445788f5024a 0x87c056418390aa 0xf742bb40ad82ba) (w 0x29e465590ad0c16 0x108475883cf1dda 0x27a453a80ad1406 0x29cc8a28a61147e)))) (q (q (q (w 0x2d944c088e50ce2 0x1e8c3e38975159a 0x15ec01d8059000a 0x1c0c6b6422984a6) (w 0x1f5426c84db08e6 0x451453c882503b6 0x2554390800114e6 0x22c4092818311da)) (q (w 0x21440eb88d7115e 0x25d42bd8b651302 0x1412987a30f8e 0x2c1432c41838c92) (w 0x41141ad88ed0cba 0x8ce32480050f46 0x298451f80ad1405 0x29cc0c691452452))) (q (q (w 0x60c08482331d62 0x24e44c088e50452 0x143d187c712ee 0x94c2bd803b00b2) (w 0xee0c680d501e2 0x37dc30688f3124d 0x1dcc3ec86790a1a 0x107c40c881d1f02)) (q (w 0x2b345b2872d0b0a 0x143d187c712ea 0x94c2bd803b00b3 0xb1406a818d01e2) (w 0x24343f48b6a8077 0x29d451f855b0166 0x2e5c5398a7914c2 0x19c43d183df0412))))) (q (q (q (q (w 0x1a4c0c680f104a6 0x1401d869d0d2e 0x41f2056c10701aa 0x27a453a80b30652) (w 0x29e441280ad14c2 0x1a4c0c680f114e6 0x1401d869d0d2e 0x183c535403b81aa)) (q (w 0x2a4a056c9e714ce 0x1d1201dc0050076 0x133c859877900ca 0x21e408383df0412) (w 0x25d45b2898110a2 0x143d186a50f8e 0x87c5f0883880cb 0x73c50189e90307))) (q (q (w 0x23945398a61228a 0x2b3403c898100ca 0x1a943e3897516ca 0x2a4c12980050f46) (w 0x354078803b000a 0x3fc440b403b831a 0x29f206ac72d04ce 0x364528403b8076)) (q (w 0x2604428815881b3 0x3ca0acc9771576 0x355a079c0051c96 0xe4452041cf81da) (w 0x29443a08a028453 0x2984126ca930467 0x1d240e78a0284cf 0x29c414bcf6f092a)))) (q (q (q (w 0x29845398a770daa 0xa0a160c0f1031a 0x1b8400686670efa 0x29c45018a751d4e) (w 0x15c44b6864714c2 0x2244128800f0006 0xf2445582b3047e 0x5644be834304de)) (q (w 0x2604428867f119a 0x2b343e98c6d0bf2 0x1c8431c86f10dde 0x1a743d187c712ea) (w 0x94653980d9000a 0x29ca159c23314c1 0x944133ca7904ce 0x12d431b4251800a))) (q (q (w 0x2b344c088cd0686 0x1c8462380d912ea 0x94408081090fa6 0x2aec0c6803b01e2) (w 0x1e8c34e87c712ee 0x1413380050582 0x28f206cc0f1031a 0x362080ca4f02ae)) (q (w 0x1bf46b840d98596 0xc28d41098cae 0x23ec44888fd11a2 0x6bc35488b11156) (w 0x267c62387c70162 0x182c5a38abb12ea 0x231448588cd0c0a 0x10b473b82e9060e)))))))) (q (q (q (q (q (q (q (w 0x1f4c00287a30686 0x29541c88a428007 0x1bc43549092835f 0x12541544251800a) (w 0x8a4529426794ee 0x1b54090422984ce 0x1c7c53b8a71147e 0x8a437886a90c72)) (q (w 0xec0018a61000a 0xe0c680d901e2 0x2944090c33716f1 0x1c7c530855b0453) (w 0x1f1c5848a730d26 0x242c4668975133e 0x143d1842d1cee 0x291c0b68a4084cf))) (q (q (w 0x5cc0d78a5102ae 0x6340018a7904ce 0x364078803b000a 0x311c1c48c6c8007) (w 0x25d47ed8abb159a 0x1a748de87c712ee 0x1f4c00287a30e42 0x2c2438f822882db)) (q (w 0x10b473b88cd133e 0x29420b9c55b037a 0x5cc0d7ca3f02ae 0x5b453c8a7314c2) (w 0xec002818d0006 0xe16580d901e2 0x1434e87a303cd 0x1814305802481b3)))) (q (q (q (w 0x237457781739576 0x1e8c0ff8eb10842 0x1f4c002810707c2 0x57475785e283cf) (w 0x280c51f87c3043e 0xa44f48a710e92 0x79c0838005043f 0xec07880030596)) (q (w 0x3c4539818d14c2 0x22e40b988dc8453 0xf8400287a31d62 0x5cc10f8a6082e7) (w 0x194c6084267800a 0x2d1c55d835d0666 0x139c0bc8605159a 0x15848fa88db11ba))) (q (q (w 0x3ac40f884211172 0x1f4c00283e10f46 0x6f453c41798412 0x11dc53a84cb04a2) (w 0x342f180330aa2 0x1454585815d0102 0x1d24501809f0f86 0x2e5c0cf8a3f14e2)) (q (w 0x141f087a30412 0xb2c078826702f2 0xec0018229031a 0x3c4539818d14c2) (w 0x1a9402c80648007 0x189c002829b14ee 0x41c1048b9702f2 0xce1f080050f46))))) (q (q (q (q (w 0xcc10f81e702e5 0x3ca019c627000a 0x5644288acd12ce 0x3cfc4c0897512fa) (w 0x280c3a08a790d6e 0x189c0028a5114e2 0xad202cc1070066 0x29d453b8065892a)) (q (w 0x28fc39f825102da 0x29c402c833b035e 0x29da02cc033000a 0x1734131826b15f6) (w 0x1e8c29a836314ea 0x171a040c343000a 0x139c6bd84252396 0x1e8c4bc80770fde))) (q (q (w 0x150a03bc7d3000a 0x20403b83d90f9a 0x23344288abb159a 0x25dc4ba81ed03aa) (w 0x1adc79f8a3f1302 0xacc5018a79043a 0x145288a7113d2 0x16401986270fa6)) (q (w 0x1de0c6803b0006 0x41346ba8fbd227d 0x91c3788d5311d2 0x6e40588a751082) (w 0x2aec5668065188e 0x25dc4ba8a771272 0x1cfc35b8f3f02da 0x1f4c3d181af147e)))) (q (q (q (w 0xcc53880590c4e 0x20c471c4065800a 0x17e44ba8f3f14f2 0x19473b82e91216) (w 0x16452889e9046a 0x63403b80050066 0x1451a803b0006 0x322001c00509ea)) (q (w 0xce00287a307c2 0x143d181590255 0xee4c0885112ee 0xe00285a30005) (w 0x16676e8777188d 0x4872001c0031399 0x6f4049883b0eb6 0x5743e185e280cb))) (q (q (w 0x3dbc24a81ce80ef 0x4692040c6150daa 0x4fa049c18902aa 0x15d4229409f83c6) (w 0x20e3df808308fe 0x45cc8e88d8f2065 0x3261cb80028163 0x1a4c538834914e5)) (q (w 0x378a078c003012a 0x2a3c24a8f6f01da 0xc04a80f1150a 0xce479640ed8d26) (w 0x16dc03a813681e3 0x265c46688511576 0x20342fc8ab1133e 0x200c04480e5028a)))))) (q (q (q (q (q (w 0x141a180030f46 0x3b435740758fa6 0x29c2044ca77000a 0x12072c00305be) (w 0x3b604480e51106 0x8947b6880302f9 0x1d2079c0030296 0x106c1f0800300fa)) (q (w 0x80441b829080eb 0x59c50189af028e 0x20fc03a80f10006 0xd845ee80fd01e6) (w 0x1e8c1f0841b12f6 0x141a180030f7e 0x28fc001804d14a2 0x19343288693239e))) (q (q (w 0x2240728a7314f2 0x29f203ac0c901da 0x1d45398a790342 0x456a03ac08901ca) (w 0x1d453b407da112 0x2a0404a828880eb 0x1a4c0018ce7218e 0x22600286a90e7e)) (q (w 0x39608781910389 0x11247828663055d 0x2982076c27d0362 0x1ad40448a7105be) (w 0x29dc001800500ea 0xe5c1638a3e80eb 0xa044c0050006 0x192c26740f18e02)))) (q (q (q (w 0x214400181670ac2 0x233420d85b70686 0x143d187c71302 0x3d4c1e78f8681e7) (w 0x136453e81078186 0xaf4091849b23c2 0x1efc04480f11d92 0x260446688e50d9e)) (q (w 0x1d400287a30f8e 0x4ae02680028113 0x22b451d413794a2 0x22409b413f949a) (w 0x25436a827a8113 0x29c40448a78828b 0x512044ca7314ee 0x3cc4f441459ede))) (q (q (w 0x142c029414780ea 0x12dc07e85f903ae 0xc3e280d3011e 0x3b240918005088e) (w 0x2145019279135e 0x3c40f18147045e 0x23344288acd0192 0x1f1c4c0897511ca)) (q (w 0x1d43d1844714ee 0x1453880030112 0x1d6007853e80a7 0x4da042c04d14a1) (w 0x52c17c405380a6 0x14c53940898006 0x194c3c2852680a7 0x2f741128cc901fa))))) (q (q (q (q (w 0x25ec50187c71d52 0x1f4c4c282c707c2 0xdcc00187a30f8a 0x23e20d8447000a) (w 0x6cc04b82251405 0x2542ad8cd71096 0x29f426e882514c2 0xc53987c5011e)) (q (w 0x214367800500a6 0xc0788a7914ea 0x4ec2be850a811f 0x32451f841b1d92) (w 0x26044ba88cd159a 0x1402987a30f8e 0x1cfc53a8cf1010a 0x23e0028003011e))) (q (q (w 0x8944f480971405 0x149a064c003045e 0x25ec5c3873701fa 0x6cc4128a7d130a) (w 0x1f1404a8eb719ae 0x106c22383730d92 0x1404780f10192 0x3324029800314e6)) (q (w 0xa9a069c00500a6 0x1b2453e898512f6 0x23c07880c90836 0x29cc25480d3000a) (w 0x3f7209bc00300a6 0x3b209dc90b159a 0x9f40d8849900ba 0x27a411f8bb9052a)))) (q (q (q (w 0x4ec45b84cf0792 0x1f1429380fd22a6 0xd0c1b986c90f46 0x23c07880c9088e) (w 0x29cc04a80d314f2 0x14c00281370006 0x3b60bb800280bb 0x3b0400683cf209d)) (q (w 0x451438f87430362 0x182404b881d13d2 0x1f1c0768589170e 0x233446d8975133e) (w 0x1740918ec91216 0x1b243d181370f62 0x23c07880c90836 0xc53980d314f2))) (q (q (w 0x14664800500a6 0x29dc001808500a6 0xd82042c0dd00bb 0x143d1835f0b86) (w 0x192a047c00302ce 0x2e5c46d80431216 0x416c5ca82550d06 0x59c3d1820f07be)) (q (w 0x106c00283430006 0x19c4139805c8087 0x7244f44097800a 0x294401e905b079e) (w 0x52c77885c91406 0x36e42b98aff1ac2 0x37ac34586270922 0x2546f1802b168a))))))) (q (q (q (q (q (q (w 0xc24a871b05be 0x17404b8aab0daa 0x1f1a015c0050ce2 0xac5288cf1057a) (w 0x2aac16f86d5092a 0x1743d18003012e 0xc02680050ce2 0x52c180871c8057)) (q (w 0xc0158700809b 0x180c8be85e08057 0x3ca459d84e70c0e 0x143d18979241e) (w 0x1204bc41b07c2 0x19cc80840d39992 0x22dc4858acd175a 0x2e1c29380fd0e6e))) (q (q (w 0x29e47748a7508f2 0x3247d486930d2e 0x29441a18985012e 0x7ec02e8a73147e) (w 0x34c04a87c50fa6 0x3f8202ec0050006 0x29e406ecf6b0b06 0x3f426789e92056)) (q (w 0x214476481230a4e 0x1f1c4c08975119a 0x106c1a187a30f8a 0x7ec53980c90006) (w 0x1cea076ca51000a 0x20942ad8ee916fa 0x3b4349869d14f2 0x29440fd8a730192)))) (q (q (q (w 0x17453e8a77147e 0x34c04a80050056 0xc1cb812b0006 0x3314458405d94e2) (w 0x108463184d1022e 0xf8400287d30f46 0x25dc55d898111ca 0x1fbc27384211e52)) (q (w 0x1f4c6ff87a307c2 0x3264bb8abb000a 0x197453a8adb1f8d 0x741578da5047e) (w 0x61c1e781bd0922 0x29f44f48a790616 0x81401e84cd0262 0x2143a88e7f0c02))) (q (q (w 0x2544bb89391112 0x23940f1857b01e6 0x98c68685b710a2 0x3b240918d2b17ea) (w 0x2b3420d8981119a 0x2aac3d187c712ea 0x7602e8003000a 0xc0426c84db1901)) (q (w 0x23c5018be107a2 0x9bc04f800313d2 0x2aac2548b6512fa 0x78c2bd80f30686) (w 0x16dc764885111ca 0x106c6868981119a 0x1e8c3e38975159a 0x29f453b800500ba))))) (q (q (q (q (w 0x7651f802b003a 0xc0b380f7147d 0x2144466801d010b 0x1f1c4bb8abb1302) (w 0x7652880050f46 0x27e4f4902b14f1 0x29e441281db22c9 0x27a41178a7d011e)) (q (w 0x25d40018a730152 0xd0c00e805310a2 0x16dc764857b01e6 0x1f1c4c088cd0836) (w 0x2a6002805d0f46 0x26a2069c09f14e5 0x17e40238fc3083a 0x3f8411d87551f82))) (q (q (w 0x40ac5248721215a 0x158421089e30be2 0x2b344c088e50006 0x143d187c712ea) (w 0x14ac1908b2e81db 0x10431e89a9101e 0x89430a85e72216 0x259c07689fd16c6)) (q (w 0x143d187c712fa 0x174521857b00a6 0x203c25240418006 0xe92076ca431492) (w 0x17e4023863d0a56 0x3f8411d87551f82 0x8bc0768721215a 0x158421089e30be2)))) (q (q (q (w 0x2b34029898111ca 0x15ec3d187c712ea 0xc02e8a43000a 0x3b60ed8206808f) (w 0x1d5c208876b101e 0x27f40a582250c2a 0x29345218041008e 0x1f1c4ba80030152)) (q (w 0x14c002802b0f46 0x294402e857b003a 0x21444668084803b 0x1f1c4bb8abb1302) (w 0x7452880050f46 0x124486d84d8803b 0x2b6c53c87b10eb6 0x25453e89e914ea))) (q (q (w 0x1a7434b805d0006 0xf3c53b8069000a 0x136201ec02b007a 0x29e45f083010eb6) (w 0x280c53e89e914ea 0x1a5c34e8069012a 0x10c01e80050006 0x2d12020c05d0af6)) (q (w 0x149c26c810f1666 0x2aac04a83012476 0x27c40a5821917c2 0xf40208aa11416) (w 0xac3e280030086 0x1a4c002805d0af6 0x34c53e403d803a 0x1400e80530d3a)))))) (q (q (q (q (q (w 0xc01e805d0af6 0x29bc0568a648083 0x1a7435186970082 0x1742bd803d00a6) (w 0x16ba020c005003a 0x4c45cb80190da2 0x21fc0fc8bfd04e2 0x1e8c02083df0772)) (q (w 0x106c1a1800302ce 0x15ec01e80530d46 0x66002801d00ba 0x29e43a482250545) (w 0x29f4539857b1406 0x15ec029869d0006 0x3b2020c00500ba 0x29945008047904a))) (q (q (w 0x640208a6f1e36 0x1401e80530d46 0x1742bd802b0006 0x665288a3f003a) (w 0xa045848993011d 0xd0c1f082710ce6 0x80c0218a770836 0x74015805d0af6)) (q (w 0x1944d7402b8032 0x221c4f48a750402 0x174001816714f2 0x14c34e869714e6) (w 0x298402e857b000a 0x15ec00280530d46 0x19cc16b403d80ba 0xf479583b911b6)))) (q (q (q (w 0x15ec029841b07c2 0x422406b403d80ba 0x280c4f48a790602 0x14029869d16ae) (w 0x29cc001805d0af6 0x35c2e886648083 0x1045018a79044a 0x1a74001816714e6)) (q (w 0x1402e857b00a6 0x14c351803d14c2 0x1402e857b0056 0x294451f8019003a) (w 0x158400240198256 0xc1cb8018803b 0xae00e89e88033 0xf632784050f35))) (q (q (w 0x10651f827714a1 0x6400287c50519 0x10848f389ae8087 0x176501801900a7) (w 0x8ac032c02b1405 0x2394001815100ba 0x143d187c71302 0x8445cf405d8086)) (q (w 0x1b6450180858032 0x14641aa84c90902 0x163c701807f1dea 0x43c08a8b33001a) (w 0x1f0c02e80650006 0x2394021800302a2 0x143d187c71302 0x48ec76d815280bb))))) (q (q (q (q (w 0x27a2032c1510432 0x6400289af1fde 0x54472e8065116a 0x3694405408f8006) (w 0x1e640af8a7d07fa 0x344c22c80330f06 0x2ccc01a807f1b3e 0x54408781151772)) (q (w 0xc3e1804d0602 0x25600c80fd204a 0x404c53c80e914e9 0xc53b89e9035a) (w 0x2b345b2898110a2 0x643d187c712ea 0x164c2fc8483000a 0xc0a887c31c32))) (q (q (w 0x29e40c28a748153 0x2e64433901314fa 0x2aec4c0885113d2 0x643d187c712ee) (w 0x34056c02f000a 0x137c054879501de 0x13404780fd012a 0x10c3e1800300ba)) (q (w 0x2b344c0885111ca 0x143d187c712ea 0xc745f8869080bb 0x21450691d71412) (w 0x643358e030eea 0x1e5424a81510f86 0x47a042c00304ea 0x23c07e8095015a)))) (q (q (q (w 0x3d3413a8795010a 0x2394001804300ba 0x2b344c08851114a 0x143d187c712ea) (w 0x461202ec06914a2 0x29ca042c019061a 0x2144ab405d80ba 0x6481280050f46)) (q (w 0x26d418d8ee2811f 0x25543818915023a 0x6b412f86691f26 0x29dc05784ff01aa) (w 0x8bc1e783e10396 0x2d944bb89390006 0x21448128975159a 0x643d187c71302))) (q (q (w 0x17e42f784db000a 0x98c33e8a0a812b 0x1de45b6818b0842 0x12f4260809506c2) (w 0x17e463d8f4d0906 0x1fc91d8eaf001a 0x15ec3e185e30456 0x8bc021815102fa)) (q (w 0x2604428800300ba 0x1f1c4ba8acd16ca 0x136204ac0050f46 0xc117922b0e72) (w 0x13fc3c18da68153 0x13642c982b70572 0x3ad43608051220e 0x71405480990016))))))))) (q (q (q (q (q (q (q (w 0x29f42f88e570396 0x478400c83cf07c2 0x266001822f02fa 0x74479084830091) (w 0x206c14785f903a6 0x280c2108c63089e 0xd741b0808f0eee 0x5f402f80950132)) (q (w 0x260442888e5045e 0x1e8c3e38975159a 0xc0a880050032 0x12602e80430f86) (w 0xc6c661902b1379 0xc1f0835b053e 0x3a401e40958032 0x1f1400188330fca))) (q (q (w 0x26e201ec019000a 0x6b448c8a0d0402 0xf48158a771986 0x15d40c78483012a) (w 0x17e463d8f4d06a6 0x3abc2f7800d0c8a 0x8ac03f923b1e32 0x5f402f91e10bc6)) (q (w 0x2d944c088a5045e 0x1e8c3e38975159a 0xc0a880050032 0xf602e80430f86) (w 0x17c44d7907514f1 0x47340648fc914fa 0x26450180850842 0x23941178049007a)))) (q (q (q (w 0x643d187c71302 0x1f0c0018151000a 0x29f201ec05d0086 0xf3c1f08e570be2) (w 0x20ca024c003045e 0x18fc31e84d90aae 0x2d8c00287c518b2 0x3f9204ac6150006)) (q (w 0x2e8c62989bd0822 0x1e8c04a85d10bde 0x478411780050032 0xc5b181510f86) (w 0x395c3fe843e8133 0x2642f880a310c6 0x145400686d30092 0x2d8c30a806500a2))) (q (q (w 0x25dc4728abb007a 0x1e8c3e287c71302 0x10c0a8817d000a 0xf6001805d045e) (w 0xbdc0ce83511ddd 0x71c4198c67066a 0x2ac15580db0096 0x10848f389bd1eee)) (q (w 0x1400c87c51422 0x478426c85ef045e 0xc75a814f0f86 0x330c77189ae8093) (w 0x478426c8cb3104a 0x8bc75a814f0f86 0xd407e808f079e 0xc0878115001a))))) (q (q (q (q (w 0x1f1c4c0885111ca 0x280c00280190f46 0x67415b833e80cb 0x36c02581c70182) (w 0x20940328f770156 0x13642f780491966 0x10c3e191e102f6 0x4094019808f079e)) (q (w 0x25d44728851159a 0x643d187c71302 0xd407e822f000a 0x340a7805d1d6a) (w 0xc01e810f022a 0x6ec5db80948067 0x13640f485ef10fa 0x128402a8e9f08e2))) (q (q (w 0x2d8c30a849d1d4e 0x3475a814f0066 0x8bc01e810f022a 0xac019c00300ba) (w 0x6405c80048057 0xae0158a02807b 0x2542e88ba314f9 0x24cc02187c323c2)) (q (w 0xac112814b0066 0x25dc55d800300ba 0x12600287a30f8e 0x3c5493590a50195) (w 0x2abc55a91a50c5e 0x89400c817d0d82 0x52c3e191e10a2a 0xc30a8e190f32)))) (q (q (q (w 0x362c2918aec8097 0x14548d28f1503de 0x6fc062909680ab 0x8402a86991eee) (w 0x1e6402584df023e 0x1f0c28a8e1923c2 0x2d8c01980490086 0x185400182250296)) (q (w 0x86528805d0056 0x19bc3ed83d713f5 0x5841bc88490262 0x23344bb8343085a) (w 0x643d187c71302 0x13c230402b800a 0xc002805100fe 0x1efc53b40338032))) (q (q (w 0x163c26485191c06 0x143528693092e 0xcc001814f0032 0x12848e78e028093) (w 0x33bc65289350f7e 0x53c00280190092 0x11e453a40498006 0x3d3453b404b898e)) (q (w 0x1a94001808b001a 0x1192027c019000a 0xd5c23240518116 0x1763528a7680ab) (w 0x380a032c019000a 0x12546ed84c90a32 0x1a4c024804f00ca 0x1a4c0198e9a8093)))))) (q (q (q (q (q (w 0x1a3c0748a9c8067 0x178c0198055009f 0x1435286b70d26 0xc0a887c30032) (w 0x1adc027800280cb 0x13e00c80050d4a 0x13c02884951689 0x194024804d0066)) (q (w 0xc0a887c30d26 0x12635d8a608067 0x8400c80050066 0xb4c33340218086) (w 0x46bc0e380270dde 0x10a44ab8719079e 0x643d18b030cfe 0x2b344c08851000a))) (q (q (w 0x100c837402792ea 0x3b6c07e80270ece 0x26044668021045a 0x35436c8ded006a) (w 0x1f1c4ba8b65159a 0x163c2fc80190f46 0x140018497029e 0x18c4706832a804f)) (q (w 0xc26f81f71d32 0xf2455c90ae8067 0x291c26686230df6 0x3b6c07e80271416) (w 0x111c019819f045a 0x260442888cd0042 0x3bd4689897f125a 0x1f1c4ba8acd0bf2)))) (q (q (q (w 0x14ac6f680190f46 0x380c3c4877d1de2 0x132428c86210b92 0x163c002807f0db2) (w 0x9e0018497029e 0x2a3452191a7140d 0x45cc51f40338032 0x125c0a7858f0bf2)) (q (w 0x1e8c3e389750006 0x29dc53c80050032 0x26044668033004e 0x9e00287a30f8e) (w 0x10a4208846b12ad 0x3bc478987671e52 0xd543ae875f0eb2 0x3f46f18481098a))) (q (q (w 0x2334010822d1db6 0xd4003898110a2 0x163c2fc8ef500fe 0x1f1c0018497029e) (w 0x9c00280190f46 0x18c44ac832a806b 0x7cc29587591c06 0x17d426283551d32)) (q (w 0x378c24084df1d5a 0x2d9401080d5006a 0x25fc4968975159a 0x1f1c4c088cd0066) (w 0x1c00580190f46 0x163c77a85f900fe 0x140018497029e 0xd44f8400b804e))))) (q (q (q (q (w 0x282c523802b0df6 0x1f1c4c088cd0016 0x2e00280190f46 0x9c00586eb1bc5) (w 0x1f14003807f092e 0x2e00280190006 0x9e471842d1405 0x1e8c3e38981119a)) (q (w 0xd651f80050032 0x2d944c088cd0161 0x643d187c712ea 0x245a021c721000a) (w 0xfcc0be82bf00be 0x19bc0068bdd021e 0x48c098822d2476 0x1bec56189f10b6e))) (q (q (w 0x133455c802b085a 0xd45058a470c02 0x8422380330016 0x260442888cd0006) (w 0x1e8c3e38975159a 0x1202005c0050032 0x3bd429283551622 0x1c0a78f031c06)) (q (w 0x364a003c4950f7e 0x98c504868d048e 0x48c5648c35085a 0x131c701846d08f2) (w 0x643d186cd0a8e 0x25dc49c8981119a 0x3d3400684950f7e 0xc002800700a2)))) (q (q (q (w 0x98c5728afe8067 0x2b0c5f3871f0246 0x1efc300842d1a62 0x25d45668a03092a) (w 0x1e8c3e38981119a 0x17e45b44035800a 0x224123842d1bb6 0x1dd401a8a8b140e)) (q (w 0x2604466803314f2 0x25d456689771272 0x1400c87a30f8e 0x2e0058a3f0006) (w 0x17e458f83ab08b5 0x2aec03790bf1062 0x143d187c712ee 0xc010800b0472))) (q (q (w 0x2ccc3c3807c8067 0x163c91d85950bc6 0x2b242fc81231d5e 0xac2168ab313e2) (w 0x25d456680431416 0x1f4c0198a790472 0x1f1c4c088cd0ece 0x22b400c80050f46)) (q (w 0xd601080030016 0xd44fe816d148d 0x1d9c3e9803314f2 0x1e8c3e38981119a) (w 0x2c4568019000a 0xa01ac0210006 0x13e7b78f190e16 0x2bfc2fc879519c1))))))) (q (q (q (q (q (q (w 0x2b2413181231bb6 0x19624a87bf17ce 0x10b450484eb1421 0x1dd4179846d00ca) (w 0x2604466804f14f2 0x25d456689771272 0x1400c87a30f8e 0x3c640108003115a)) (q (w 0x13e00580351ede 0xbcc5228bf91951 0x4fc3e980330eea 0xc0108447009e) (w 0x1e8c3e389771272 0x3dbc78c80050032 0xc1c9800b006a 0x6402e800b8042))) (q (q (w 0x1440254033800a 0x3d3424a8007001a 0x1ac434980030066 0xce00280190016) (w 0x1fec8fe893100a9 0x42fc418855b0c26 0x1adc53c80330472 0x64001800b0d26)) (q (w 0x2a6a005c021000a 0x260400c8aa10caa 0x32019c97516ca 0x440c58581eb032a) (w 0x13643be87890c32 0x3a436c8411009a 0x64550803311c6 0xc0401082230296)))) (q (q (q (w 0x260446680030016 0x256430c91408067 0x1c1c21a804d09b2 0x52c00c80e90db2) (w 0xc00582230602 0x29d201ac021104e 0x25d45b289810caa 0x6400287a30f8e)) (q (w 0xd601a8a770097 0x6540f5845d0869 0x18648818b0b001a 0x13426c877d0f12) (w 0x52c00c80e90db2 0x2c18080210446 0x14d453a404f8006 0xd0c4c088510032))) (q (q (w 0xb6c27d81dc80a3 0x154c632876508c6 0x2c0c26c8e110e3e 0x372c2fc86190f1a) (w 0x6240c7809301f6 0xc0491d800d0aea 0x5f476d8e5d009e 0x2c0a580210446)) (q (w 0x12c4f840558006 0x2e6402880fd00aa 0x25dc55d80350066 0x1e8c3e38975159a) (w 0xce51f804f000a 0x290c54686551515 0x2d944c0804f0066 0x643d187c712ea))))) (q (q (q (q (w 0x10c53b4033800a 0xcc01aca3f14f2 0x5f407e80508067 0x2d1436380210446) (w 0x12547a6814b156a 0xc00587bf009a 0x1e8c3e38033147e 0x125401a4033800a)) (q (w 0x2c0198b630e82 0x1a3a019c0210006 0x6435b8a79009e 0x2ad45a24035800a) (w 0x1efc7a68495009a 0xc0058693006a 0x2c1c980328017 0x1a4005c0210006))) (q (q (w 0x23340138a768067 0x643d187c71302 0x18545394027800a 0x2c47184110eae) (w 0x52c4c088cd0032 0x29dc01080030446 0x1e8c3e380270066 0x1f5a013ca3f000a)) (q (w 0x22b453e40358936 0x10e010800314e6 0xeda025c8310c81 0xcc021404fa112) (w 0xac03789e88087 0x280c010800314f2 0xc3a028c03314e6 0x6e456484b700ea)))) (q (q (q (w 0x10b42fc860b0c0a 0x2984501839d0056 0x2aec4c088cd0016 0x259c4ba8acd12ee) (w 0x643d187c712fa 0xcc02187e7004e 0xae0288003000a 0x29cc53c806f0095)) (q (w 0x147401a84d88097 0x146001814b0f7e 0xcc01387bf0095 0x12e01080030056) (w 0x234c0bf88591155 0x117412883ed03d6 0x13c10a88fd13d2 0x384c01a80510ad2))) (q (q (w 0x29cc3a486fb0fa6 0x142bd80190f46 0x7341a187bf0ce2 0x8400182230296) (w 0x10c164802b0096 0x260442888cd0066 0x643d187c712ee 0x12da013c027000a)) (q (w 0x9c51f402ba45e 0x12401080030726 0x2e00280190016 0x59c3d181e50cfd) (w 0x1602010c0050006 0x49f442481030216 0x350442889750f46 0x233400c8343000a)))))) (q (q (q (q (q (w 0x2c55640279302 0x2c5384033800a 0x10c04f8cc88087 0x94c20d8e0107be) (w 0x1f1c4c0800314fa 0x189c51f80190f46 0x2c0a024c0050066 0x1b642fc84d903ea)) (q (w 0x12e89390bf1c0a 0x20c400280031992 0xc0258a60809f 0x13c53a404b9062) (w 0x280c53c8975159a 0x1f1c4c088cd13ee 0x29440018b530f46 0x12451f8043012e))) (q (q (w 0x13e00280330c4e 0x449c2ad8e051c5d 0xc0028cc900a3 0x14453040559062) (w 0x27a2028c8310006 0x2944027832500aa 0x25c53c8a0316a6 0x189c024804313ee)) (q (w 0x260446680030066 0x28fc00c87a30f8e 0x241464049800a 0x143e2801914fa) (w 0x15b48e888d2809f 0x91479180558266 0xd0c00280190f46 0x397466a405d9156)))) (q (q (q (w 0xc0079021170e 0x124501873f114a 0x2604466804313ee 0x28fc00c87a30f8e) (w 0x432007c0fd000a 0x1741e4800f00aa 0x1f4c4bb800302ce 0xb2401088ab10d2)) (q (w 0x1bec0218851009e 0x26044668a3f0066 0x1400c87a30f8e 0x41340078be880ab) (w 0x23ac02a82470c52 0x2aec49c80211156 0xb2446686fb12ee 0x12402787d310a2))) (q (q (w 0x1e8c3e38981147e 0x33242cf80330032 0x9a007c043000a 0xcc021804f081e) (w 0x1f1c4c08a3f0092 0x3c00280190f46 0x42b42c58a76801f 0x2440be85f9021e)) (q (w 0x17c4001822f2216 0x14ac77b900c8043 0x1c846468ecf0dde 0x25f44b38975159a) (w 0xc7400287a30f8e 0x17c4001822f0032 0x1fd470484d8804f 0x8bc75e81490b16))))) (q (q (q (q (w 0x1c12024c5f10006 0xf3c29b80d102ca 0x32340138fc11d9e 0x12453b80790e42) (w 0x260445288e5001e 0x259c4ba8acd16ca 0x143d187c712fa 0x194400c831d0c4e)) (q (w 0x2c44180cf0f62 0x2c4414027800a 0x136c26c4049800a 0x12a4885824b0c22) (w 0x1f1c4be89670006 0x26bc31380050f46 0x142cd8042809f 0x45e46c18d7880ab))) (q (q (w 0x19dc2ef803b0352 0x26044729093241e 0x1e8c3e38975159a 0xee1f680050032) (w 0x19dc2e5841501bd 0x25d45669093241e 0x260447291d507da 0xc7400287a30f8e)) (q (w 0x244035405d8032 0xf400e89af2046 0x298406986d90ab6 0x29e441286270006) (w 0x140218a7d0b3e 0x3f487240658066 0x7480989af1406 0xc53080d3007a)))) (q (q (w 0x1f1c4c08851001e 0x137400280190f46 0xcc313806514ea 0x140218a7d0f8a) (w 0x9c7718a0280cb 0xc740028a7d0f46 0x9e019801900ca 0x50c36385490199)) (q (w 0x44540108a77029a 0x2dc2ae809103be 0x27a41178027135e 0x1f1c4ba8acd001e) (w 0x29f453080650f46 0xc01980050086 0x43 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,1245237),(2,983093),(3,69823731192474288126107783),(4,139103321989175),(5,1761333),(7,12214665269),(8,70126184003807081819349188),(10,36574286156379930770087941),(11,2040039),(12,434216),(14,468410098931458077),(16,69215578433881748248371228),(18,940872213068828986233145753628),(20,563016478237319193),(21,69823768085965187411288196),(22,402911603879095863382613444073036984762372),(25,1835061),(26,1040449725315408025),(29,37783064402059013839560733),(30,468410098931441681),(31,7084252321032924553241),(32,11806780998367790768169),(33,704565),(34,13208337187768711176199),(35,9335137992516717240473),(36,1638453),(37,63475525426488760174950323022652309557),(38,9076766470348660269209),(39,16874228875348540697137997206457021664396248106746641769660432),(40,596755108134070491206432391221),(41,1441231049958170655),(42,794677),(43,9335079445721493610551),(44,114859316620751256066301993),(45,279805884676485110276748025887),(46,4612194982364247924765),(48,13577312605488242204717),(50,558507933424951349),(51,14362288201),(59,8302003219252859297951),(64,8523409190180961378344),(65,8855477612803689996489),(66,1441187618913427503),(70,77380587593332633129156772),(77,100609676443681),(78,7464808181607777688554819541139497),(82,4523475041873014783761717027569810),(89,76473450466227646342176944),(90,933473892936733721878029738015),(93,4612077867333123825693),(94,4612194986215491715130),(95,9335137999664482885833),(97,1139543211977056444),(99,77380144826435018595885209),(108,113945870693660615684661301),(110,8376934782860665148532636728672279),(112,2292169807269766153997007519555616),(113,16979329088),(114,66499000599473590805667987),(115,1121506265894813760),(117,77380550627781392637436057),(122,127008962437172),(124,8523364151435908800644),(128,68009456595949507293216822),(130,19647295278696244109811718),(131,792358098593109603581109477431),(132,7708197100479039342841568797958221),(136,84122639843380),(137,66497856775239681491230772),(140,84122639835188),(141,604181237028121879175312220212),(144,72846562326919316090921000),(146,59485184133954048623229250940814327848),(147,113945095885355379990126633),(150,8377167537955761254773703444332647),(156,14362935321),(160,87421443301508),(161,100615582834820),(162,8523409190180961329192),(171,8301904128510815764552),(177,9445746393866438967453),(180,594280135930640709930380484661),(181,797227852612673577),(183,108505150886873399094878217),(184,77380587593328783898837152),(193,76472860116368593610072221),(201,15100510272),(203,864777999537676313),(210,309519165776233360482378162201),(211,1711436584655953965),(215,8301579830301693575222),(218,15301845109),(219,5192923329040936266926642786893864),(222,132506789158952),(224,33854018585813373099032620),(225,9003096601389707141321),(236,1720435536634175550),(237,1153060607929049303),(240,70126220951342271513641092),(254,136902150586440),(259,9445746395516645925017),(262,5192920853160968417173928217772233),(269,8377167535839255460094429711097919),(271,4564039850500814930626944503611417),(272,5866753748655930482821),(280,63473111530030778348448003184524640300),(281,8892344071655151632414),(285,15237519568823499866150),(288,4361089480952886546018234444152864),(294,72846082571904626924437529),(295,277332120254983152427275223071),(297,8322285632),(299,125905154768936),(300,626467785988668796629268693193),(301,4169428086949677555753),(302,125905155432500),(303,774709854475821097),(304,1026915284114505769),(308,37178527705277053681459238),(310,4058752127206559244326),(316,127005338427432),(319,136349643186200),(321,1108007568553533587),(322,297134626821326288816120889368),(323,819750800901324841),(325,8892402627247810994377),(331,70126220946838673093738526),(336,1139547611433074913),(338,8523409190180961263656),(341,1153045213423575185),(342,12281348136),(344,37783396443433098956496925),(353,107598678058756988312461357),(359,37783064393032572460245033),(364,76473007717344430653481012),(369,9187564039927511048352),(370,33854018585804027250221100),(373,933444572685569779638280314902),(374,9187564039927041171508),(375,886461786031288140784654999584),(382,118211392823431),(385,549707643026093256057979797638),(386,8892371093252916764838),(405,138548934877277),(407,5030631862446118527668895565807657),(408,132503634845736),(411,132504104607784),(422,12282388532),(427,8560329705424642711685),(428,81922609283100),(434,72846340952475784269037701),(435,1697917537020731414),(436,9187564039927376830671),(437,12684795956),(438,1085494519158644788),(439,626468994951359375908891959348),(440,9002857882567748780084),(442,12952436776),(448,1139543211977195725),(453,13208377720165559361615),(454,12282175540),(455,16712114228),(460,15385147558008749203476),(462,1720513608335736926),(463,12953264180),(465,10268082216),(467,206723487834216),(468,114852565098911131373051933),(471,34155954726160521744400392),(474,1116998272919207977),(477,1396149423549374486),(480,1139547060267655288),(483,63477857623784878031817731975986577439),(485,105563586273341),(486,1153045206041075745),(493,13909408048058460839965),(503,36876296250373396387782697),(504,2324564503104732889116),(506,37478951172067865758367772),(507,4464607518975018131481),(509,139100906020916),(512,5192893616968061177321394935857214),(515,9445872508950931685428),(516,139100905775156),(517,16443547700),(521,134698496884788),(535,8227810873355314585631),(537,10201538657),(539,8892312538760978399368),(540,1387177408666705956),(541,139100905914420),(544,968361341596360756),(545,16442687540),(546,9335174030109158121524),(549,500937686014194698329746387982416809009185),(553,9076811512392852299977),(563,68010157882999076662984851),(564,14094325904834191605825),(583,446504633550722663928413208842008329781254),(591,136354475982934),(593,48362825751357528080531601),(597,9335178538108174180404),(599,1022632168259496368033604354070),(600,16643792983),(603,1040453574142926980),(604,9335137994716411568180),(605,584378126589241337263773245580),(614,210013230948383),(618,20771641863224013919619664273029185565),(619,1121520016971981000),(622,16643711049),(624,37480722248666069948809260),(625,67405547466815706261233797),(626,136352864862328),(631,5940558740992236617758),(634,15033376793),(636,9335097462319832473652),(638,37783101322570960462135344),(642,911220587149068666456068571181),(643,13577312602189103489072),(645,1720437186371264559),(649,42041399413999077003695193706546102324),(650,122060220588179),(651,136349643374689),(654,1108005919286091926),(656,9445872508950931791924),(660,72846562295392469364818062),(662,1153058409174196425),(663,73752924452052735045443636),(664,2515298598248603967193475201966124),(665,14020088513049668362285),(666,11363649242107862130708),(668,86321663098932),(669,14093870985745684758575),(672,1040453574143369366),(689,596759038729724023150615117876),(691,76472859846120726573711412),(694,126035018222850515277357075),(700,983142),(711,122060220711062),(714,1013428127551529110),(715,9335137992517187502281),(733,8518839840797944699027570823626778),(735,711654513232584737),(736,419277059835457252561782950781553643692037),(741,13909408043659810168880),(743,9335174023513431007433),(745,40047780588730089052999092848896155689),(753,9076811512392449597590),(754,8560329705973458854023),(755,9335065932723656401095),(781,532374971318814406173913153682),(790,2398324455052759318560),(794,596756318240729450374000459909),(813,107598714970261185723138084),(816,4464607518425933602857),(822,10201538633),(827,14094753692918695297071),(834,1842040971433844782),(835,309516143055693821953406476320),(855,125357748330601),(862,16644751385),(863,116010960257179),(869,945823972746265074029241401375),(877,132506789388328),(903,16710533160),(914,7221300427746963705813745826824212),(919,309521583959927514208957612092),(924,66498484090637877402304657),(932,123710024106014),(935,3568425521622208092015495920009815091633791005),(941,1085493418036633736),(949,124829523650764230888316990),(954,8855477612803018793113),(957,5030513005692728290866909575946281),(959,57127685373382296546582590),(960,933471773848556985929699876905),(965,13422764057),(969,1139540462862303411),(987,20771134706411903997629874393642631184),(988,9335137995816191992004),(1018,1139537714687353033),(1019,76473450493252543580921908),(1020,77380144799409572540940448),(1023,71637415141873852511551689),(1046,4611978784842451255318),(1052,68010194902618253036880031),(1057,222652312633348),(1059,7932816108158431928453),(1064,3547445),(1067,111225344864161882050388047),(1068,1878034033922203674),(1070,72846340961481333920702609),(1077,212942311368808125136680042500),(1080,3350807),(1082,14362091545),(1083,3514649),(1089,14362935417),(1093,3318049),(1103,3449129),(1104,3481897),(1105,8412152194057900466201),(1106,3547433),(1109,217707194990636),(1111,222105241501740),(1123,3137847),(1126,3547447),(1129,218259904036963),(1130,9076766473647195152519),(1138,3547457),(1139,93695551328666361425813529),(1142,3318085),(1148,3514697),(1149,224307217989731),(1154,3318097),(1155,3318105),(1157,3383607),(1158,8560302678328783478967),(1159,49186385326458575875424773454640259110),(1163,36574286156368385428193288),(1165,37783101318059662709833774),(1166,16711606324),(1172,126034354072493372836585513),(1175,36574286156377731746758687),(1176,8892371098750474723463),(1180,3416421),(1186,3449191),(1187,3481959),(1198,8892362091551219843205),(1199,33854018585804027250196524),(1202,4612194981816907989030),(1203,3481969),(1206,15237560107816880586802),(1207,11437373174605322534943),(1218,562997785868541983),(1223,943345372953688209717109497897),(1230,9445746393866841956512),(1302,136352864600089),(1306,13423018105),(1308,8560320698774203703348),(1327,255035295425001063863829135382),(1347,11806479192864413949969),(1353,14362288153),(1365,13422764129),(1366,15034138745),(1370,110511187443849),(1373,3416445),(1377,14094708639879320035350),(1378,1013432525530955935),(1382,3383679),(1384,4612194981816908087344),(1387,9445818456959444811977),(1389,130300450308196),(1400,111225640025578959729721392),(1412,210015110414398),(1413,999917328266420359),(1414,1720442134173589559),(1415,1720443783441031223),(1419,4501500985682430394400),(1423,9445818456959310438560),(1430,16980549684),(1432,3320765255823988736044),(1433,968384434159108228),(1435,77380587570808036982833302),(1437,36574286156377732686512160),(1439,86321931657268),(1440,84122639171612),(1442,1044947826982305928),(1445,9445872508949925167261),(1453,3449209),(1454,299616552193046382318341840913),(1455,299616552193046385068060434461),(1456,299616552525263421529548652561),(1457,1013428126947205273),(1458,3383655),(1460,63477857623784878031817731975785250847),(1469,633901471333153050184327495877),(1474,37783101291024319976439840),(1475,84122774044702),(1485,74357940935342691024519315),(1487,1441205211434975263),(1494,1396151622304153638),(1499,76473782561670216627486877),(1500,86321931657350),(1501,16711360564),(1502,16710533144),(1505,16710631448),(1512,594282856124500891624589729940),(1514,3726535069304258691113),(1540,7748821399743472791143216371433527),(1543,89770933429067899971493926),(1546,93694038664121072536961028),(1547,4169428083101386858537),(1550,75566055071195379098968221),(1551,89464680070542517336350758),(1553,8117414155484079988869),(1554,11437373174605322436639),(1568,76473745654669070161535025),(1576,19647332212727234408218646),(1580,8302025743298712887456),(1583,1720442133703827487),(1588,89464347903039054343880729),(1597,118210789040275),(1604,287236245327382478658266857508),(1606,13577312604388663361577),(1607,16711688244),(1610,9445818456958974943392),(1619,16912425077),(1621,16108011631),(1624,2535603292889062655211326757535792),(1629,299612925378716573780503093289),(1630,1153045214563803169),(1639,15301812341),(1644,1117010368754810905),(1649,4612194981816908169281),(1651,1026930674324349033),(1652,1720443782971269151),(1653,9298194926832661831741),(1654,1950094376000806937),(1656,131956697145449),(1658,1080990369707925609),(1660,138553766912117),(1668,13208377720165559099433),(1669,999917328266616967),(1675,14094708639879320035353),(1676,11806425149670160670752),(1677,16643792921),(1683,1117018059497611305),(1685,1720513060794449982),(1687,108202698242202934377373737),(1690,1004420928229703839),(1694,7261716721353962852075719434764389),(1699,7932996253789706584092),(1702,1711436585461653564),(1705,1711436585461653596),(1707,1040453574142976132),(1708,118209782145156),(1709,210014908588079),(1714,8458022326779099100543935393898502),(1715,113945095885355380191453225),(1718,544994935452770372),(1726,210013029670971),(1728,14020088513049668231213),(1729,1441220604597854240),(1730,108312969494662),(1731,89464348029139843910148101),(1733,7932955736241568268447),(1735,118203875909655),(1740,1819489987478298665),(1743,968389382095954055),(1750,31133566412661804285370376),(1751,89464311009554755215458329),(1754,122060219670551),(1757,4612122897830362996761),(1758,9445872508951535780027),(1763,60754426100887967289737362),(1764,13422567449),(1768,981902929958609095),(1772,37783433323410446352719904),(1774,9076766473647598149791),(1775,8560329696077853892743),(1786,107599010100150317097787465),(1791,14020088513050138124341),(1796,68010157747890537482051728),(1801,9076811512392851906713),(1805,12953509940),(1806,14093821435703349223455),(1807,8301967182756440096913),(1816,77380144848956865694474416),(1823,1396151622304153622),(1826,9076883578784056991945),(1831,37782437136186119910039598),(1838,7416307274094698725521),(1847,11806208975237504278545),(1857,9187577559523157352663),(1859,9445746397715937599641),(1872,115466288269738199998799927),(1875,1013428127148531847),(1879,8302034745000006516893),(1880,1441187618913247257),(1883,8892362091551219982469),(1886,8302025738900263403679),(1887,4612194981816908365865),(1888,1441187618913443888),(1895,111225344864159681416273961),(1904,10921224649951651635208),(1906,1108007568822427798),(1907,131407076245681),(1910,9335137994716412084412),(1916,30829748465705265861550086),(1918,8080498149338322731155),(1920,8744801651410163278022),(1925,3320765255824324354092),(1926,36574286156377731746750493),(1928,1396180210076278806),(1932,123709689569481),(1940,563016480854884414),(1947,1130538761300140182),(1951,1693422187489140777),(1958,1040449724912705683),(1962,9445818456959444263057),(1974,1040455223410417811),(1975,1040455223679312073),(1980,122060220711091),(1983,141303955292272),(1984,36574286156377731746750489),(1990,1441187618107940889),(1991,113945095885364726040289321),(1992,107598678058756990325727277),(1997,206716307046501),(1998,4464580491880165728294),(2006,34156176249234388490338350),(2016,210014103412795),(2018,11843354688055209811990),(2020,11806425149670295044137),(2021,14020088509751603486811),(2027,11806479219254303899693),(2028,30829748429675369062522886),(2033,1153060607929049247),(2038,299616552525263421529548627985),(2040,13208422760010325221414),(2043,299616552193217536697978773545),(2061,9335137994716411928752),(2062,8302025743298309906577),(2066,11363487112520941248532),(2070,9335079443514820132892),(2073,108202919607636518030991401),(2076,111225344855152482161532969),(2080,113945723119710775861354537),(2094,1720442135448633391),(2096,1000371018179327175831755169845),(2105,9445818456959310045329),(2107,77380144848943670346776751),(2116,123709890871453),(2120,1085493418036633764),(2123,139103322218702),(2133,11806425167262682431505),(2140,1085494517682479270),(2146,9003096602489420095689),(2152,1441187618040913952),(2154,68010268698597895616839708),(2157,9335151509363181977757),(2159,1121528813736173783),(2181,8302034753246343667857),(2182,9187564039927510933664),(2183,13577348635934797389872),(2185,9445746389468392448153),(2189,97019248719316160239206408),(2210,139103322218524),(2211,1819489987679600669),(2215,13422485529),(2216,7563570437072225681452),(2222,71939609662745419927773329),(2224,1139543212379906212),(2234,14093861959301754970135),(2239,1720437186975457367),(2241,1860034479222349855),(2254,563016481257619518),(2260,8892371100951109099721),(2270,563016481458937918),(2279,1085494519158989007),(2282,96718677764131257546350633),(2288,1108009218089869462),(2291,11806208975237504294929),(2292,8302003219252859297939),(2303,111234310031324049505558573),(2311,563016480854868028),(2313,7933005262641651941521),(2317,4612231011163213062175),(2318,123710025162956),(2321,13423386765),(2325,8302025743298712567953),(2328,9187577559522687508681),(2329,1153045214564819104),(2330,11806425149669824995345),(2336,8560316192426267582662),(2337,36876406930837838443765801),(2349,8707800064226497757277),(2362,933473892936810283072366239785),(2364,299616552525263421529078882321)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2695528 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x40944578905009d 0x397470f80fd212e 0x280c20884150292 0x744d780851f92) (w 0x2984010803d07be 0x2144472800f0006 0x29f43d187c71302 0x64032831d000a)) (q (w 0x10c2cf86510066 0x1ddc29a401d800a 0x5f477c80fd0a76 0xdcc001814902d2) (w 0x2b344c08851001e 0x643d187c712ea 0x1453a86270e7e 0x24e430483c68043))) (q (q (w 0x1f1c4ba8acd12ee 0x29d412380650f46 0x640028043003a 0x35941ee8020804f) (w 0x25f44b3809d14c2 0x17c5ea89771272 0xc7412389170072 0x229400e8a75183e)) (q (w 0x1943d187c71302 0x9c50182250032 0x13740018033000a 0x7600280430f8a) (w 0x3af486a85d31589 0x37fc3778a610ab6 0xf843e987ef0ba2 0x280c11289771576)))) (q (q (q (w 0x25d4566801d19d2 0x10c00c87a30f8e 0xcc00289e90006 0x74328803b0b3e) (w 0x86002804314f2 0x6c476859f08e5 0x24a43928439115e 0x24e44288247034e)) (q (w 0x2b344c088e50cee 0xf843f784e712ea 0x25dc55d87d31bfe 0x643d180430f8e) (w 0x3b8200dc01d000a 0xd04421838700c6 0x15ac469896d0ada 0x9410b87c11156))) (q (q (w 0x222c53b8411082a 0x475468c85cb0b82 0x17483080d900b2 0x6c53a8021063a) (w 0x280c0a480330c4e 0x1f4c1f08ce90cee 0x3c0018167003a 0x260442888a511ca)) (q (w 0x25d456689771576 0x10c00c87a30f8e 0xe4c528401b800a 0x3e00d8003001e) (w 0x3adc8b0816b2035 0x29dc02a8a7314f2 0x1a9435b800314fa 0x6e00c8005001e))))) (q (q (q (q (w 0x7638485530ba5 0x27a42e88abb0751 0x12c0288b1f132e 0x261411c88311406) (w 0xb3c5388a7914a2 0x1545398a3f0fa6 0x2c3d180030036 0x3c35286b70d76)) (q (w 0x1ac453a80050032 0x1240028019001e 0x1f7c5cd880a8017 0x361426c82d106a6) (w 0x4584722847904be 0x1adc53c8adb0f72 0x29f43fa87b10d62 0x2c32685e50f82))) (q (q (w 0x643528a770092 0x6e0078693000a 0x422477e801d09b1 0x50c3e08e451772) (w 0x1adc53c8eb7001a 0x124005864d0bca 0xc02a8a7314ee 0x1a4c00c80050d4a)) (q (w 0xb4c92d401d801e 0x424455d825f0fde 0x136446e870908ea 0x1e8c4d78e09150e) (w 0x1f04722855b0fa6 0x29e475b800d0286 0x29dc024864d0bca 0x280c11286930d4a)))) (q (q (q (w 0xf8400e89e90176 0x1adc005815714a2 0x6c00c800f0d76 0x15453980050086) (w 0x265c58440218006 0x174434483990e3e 0x119c88584110706 0x1d6c07e84d90c22)) (q (w 0x89401080911cba 0x744f480bb1406 0x3adc7228143001a 0xf842f2804314f2) (w 0x55c528864d0f82 0x6c02a8a7314ee 0x1adc35d86930006 0x1400c800f0d4a))) (q (q (w 0x1ac453a800b0092 0xe0028019001e 0x1daa002c5f924e9 0x106c4ba83670246) (w 0x36d433c400b8e42 0x266446689451e22 0x1c3a007c76f133e 0x1b6c04640198006)) (q (w 0x6e0018257104a 0x7600183fb1b79 0x861f3820f0d0d 0x2c3a012c72107dd) (w 0x1f4c8688d830462 0x862ee8020804f 0x12ba019c91b2071 0xe8c13f40399216)))))) (q (q (q (q (q (w 0x14794403b8006 0x1620d86a50f8e 0x28e402680070019 0x19343df90c51e9a) (w 0x1e00186d90816 0x18042c7814b1405 0x32ec2418f9d0bf2 0x29dc20d86a504d6)) (q (w 0x10e20d8780807b 0x1e31380070079 0x2cfc27784410c35 0x28fa024c0030296) (w 0x21c447b4007800e 0xd2c022848d027a 0x2eb41be872b0cea 0x9ac33085a51ace))) (q (q (w 0x106c5b28981119a 0x1c555404592ea 0x189c24f803b14f6 0x1dd401e400784fe) (w 0x2ab4003803b0866 0x1e51f8aab0c4e 0x9a2012c6a10049 0x1c84012826b0d42)) (q (w 0xee5518775153e 0x2942003c00714f5 0x20441bb404b873e 0x12a027c7771fe2) (w 0x12e2198003000e 0x12c4ec839f14b9 0x29ec2cd8003000e 0x12e297800c800f)))) (q (q (q (w 0x2ef2003cd1b000d 0x15600380518006 0x3458582fd1a69 0xc20581c31472) (w 0x1760018bba80b3 0x18e7bf852d10e9 0x9741b286191839 0x1e5446a8ddd001a)) (q (w 0xcac22080590f1e 0x1a032c0030ba2 0x1546e4805500c6 0x23541ac804a80c7) (w 0x1641e787970f2a 0x1eec03284410d0e 0x36ec53889e91406 0x1b5c205859d0042))) (q (q (w 0x6413582130fce 0x294400187c50af2 0x18c51f84a903fa 0x1546e48055000e) (w 0x9ac11d402194f2 0x1ddc316404b8836 0x166135831d004a 0x1c3c10987c50af2)) (q (w 0x1c01080550006 0x1ec043800c8043 0x860108a3e80ab 0x2944031c003191d) (w 0x1e003802100cb 0x1f1c7c7800514e1 0xe8c53e8ca70d4a 0x27341cf8a510972))))) (q (q (q (q (w 0xe8c4e640218006 0x3fdc26a40698006 0x1a9420d879f0562 0x26bc7e291e680d7) (w 0x163c7aa8a030246 0x29842cf8a7116c6 0x1ac53e8825017e 0x32ec38f85f90906)) (q (w 0x9ac35286611f3a 0x106c01089e900d2 0xe7c528800714e6 0x220a010c003139a) (w 0xaec39987f7017e 0xdb453e8825003a 0xf3c072406b8006 0xa4c85c8ec109b2))) (q (q (w 0x2b12037c22f04c6 0x1bc6128a031d7a 0x3ca44cf88e5119a 0x18f400685f91036) (w 0x156c49890c514e2 0x102c53091a91d6e 0x1f4c1cf8a510836 0x1be0018a73045e)) (q (w 0x22941329223121d 0x2604172895f0396 0x14441e783d507ca 0x46743978f290f8e) (w 0x102c03784a90d76 0x19341cf8a510836 0x1e7c53c8a770d86 0x2cfc0038a73045e)))) (q (q (q (w 0x18cc3b4406f8006 0xa1c17f82f50a52 0x152c49884932172 0x13648e788830e62) (w 0x29cc03785ef0bd2 0x29e453b86c3000e 0x13642fb8ebc80df 0x2e1c1128e5d1c12)) (q (w 0x44400680bb1406 0x3adc49890c514e2 0x1cbc35d8a612352 0x1f9c03789e90796) (w 0x106c53b806900d6 0x29440288a7b0042 0x273453c8a73073e 0x8600180070816))) (q (q (w 0xdc2035c0031c35 0xc08c406f8006 0x1e6001836a80eb 0x2cb203dc003071d) (w 0xc205407d8006 0x216001834c80ff 0x972044c00307f5 0xc204408b8006)) (q (w 0x23e0018b40811b 0x2472049c0030825 0xc21d40958006 0x2660018440812f) (w 0x111204ec0030885 0xc1fa409f8006 0x2a600188a28147 0xdba055c0030955))))))) (q (q (q (q (q (q (w 0xc25c40ad8006 0x2c6001838c815f 0x28e205bc00309f1 0xc28940b98006) (w 0x30600185208177 0xfc2062c003080d 0xc16c40c98006 0x33600180f48197)) (q (w 0x159a068c0030ac5 0xc1b640d38006 0x35e001811081ab 0x14e206cc003167d) (w 0xc17640db8006 0x396001839e81bf 0xdd2074c0030745 0xc08940ed8006))) (q (q (w 0x26e001809a81df 0x6da078c0030559 0xc08d40f38006 0x3b040d584548007) (w 0x1c53940f58836 0x3f606c84a281ef 0x2d6352842f0169 0x35406887330575)) (q (w 0xf541f281c081a3 0x3563978f29233a 0x36461187390055 0x152c079402ba456) (w 0x29f4412801b212e 0x29ea079c0f70037 0x3dc86f80210052 0x2fc53e40f381e6)))) (q (q (q (w 0x198438f80bf946a 0x40e86f8a7b02ce 0x59c51a91a914ed 0x74068410b8206) (w 0x2a7c5538707104a 0xa486f81030216 0x29ec01080f701e6 0x8200ec0f721be)) (q (w 0x297a068c01d1526 0x298480d841b0616 0x82400d85790b42 0x2bc53889e9025e) (w 0x6453d401b94fa 0x3142079c0d1015f 0x44343b481f30616 0x2c3c58485f90e3e))) (q (q (w 0x4bc1be88cd133e 0x15e4538882b04d6 0x1b642ad841b14f6 0x3dc00e80d10036) (w 0x8200dc0f30042 0x6e00e801b0272 0x6c00ec0ed14a1 0xdf46c7812681a3)) (q (w 0x9ac0278acd1036 0x25d45b28981119a 0x3ce0038252809f 0x1a943e380b50499) (w 0x3cc8d48a770f3e 0x84068801b01ee 0x29ec0108167146a 0x29ea05ac0f721be))))) (q (q (q (q (w 0x34654984a903fa 0x2944068806319b1 0x8400d80b51526 0x862f881828037) (w 0x6e51f801b14f1 0x1f6428285070a61 0x236c4b08ecf0e8e 0x12c3908c17004a)) (q (w 0x12e35c831d0836 0x2d66be81d10775 0x3a068c41b2379 0xfdc3e38ea10e92) (w 0x15ec390869d0016 0x94c007ca770836 0x1a4003801b01ee 0x3cc014801c81e7))) (q (q (w 0x7600c8a7b00d2 0x74041878b09c9 0x1cfc00c806902ce 0x198200ec0f70036) (w 0x1cfc079ca771956 0x2400e801b14a2 0x2762081c0f714fa 0x2a7a01dc5cf0076)) (q (w 0x2982085c9d500ba 0x1cfc328804b0076 0x29f400e80f70036 0x272402e8a5c8077) (w 0x29f4004810b0076 0x3fc201dc10301ee 0x16401283af02de 0x106c13587210d42)))) (q (q (q (w 0xec00e801b14ee 0x32a01dc00704a6 0x185401a8d570a3a 0x1663df864d0296) (w 0x3dc081c08314c1 0x446a085c01b0e7e 0x1c429e91e70402 0xac4d74071863a)) (q (w 0x2340e580a100e2 0x23c4f49145045e 0x1504065410d8cda 0x2c348f085f9096e) (w 0x236c7e28acd0246 0x7e478684550eda 0x1efc326866d021a 0x3dc35b831d0836))) (q (q (w 0x29f4085801d0036 0x16450140cb8076 0x32c51a80f70076 0x1cfc07b803b0106) (w 0x26ea02cca7d0036 0x34c05080710056 0x8bc06c85f1011a 0x60442c4071802e)) (q (w 0x41743bb8bac8143 0x2b34485841b04ca 0x5c02c8a7a8197 0x1e00382530076) (w 0x33ac4ce8eaf09b1 0x111c419810314d2 0xee2fc801b0e7e 0x40368015091d)))))) (q (q (q (q (q (w 0x25b41a5803b005a 0x40e405e85b50b72 0x7cc65e88f711f6 0x3f5c22a83d50d0a) (w 0x229447c89671f92 0x172c39485f911ca 0x26044ba897f12fa 0x1e7c8ce88331e52)) (q (w 0x19443e286b71e7e 0x1f9c07b857b0e7e 0x9418e841b088e 0x6c00387d3003a) (w 0x14ac2e88cb08003 0x1814321863f017a 0x1f4c5848b0f0bf2 0x42bc40158836))) (q (q (w 0x1c3e9801d004a 0x46f453b40018036 0xb6003801b085a 0x273401dc0e514a1) (w 0x40cc6da803880b3 0x29dc655874904d6 0xb439f8b650af6 0x1adc0038f3f12ea)) (q (w 0x1e00d80f7003a 0x452880e51469 0x1cfc07b80070106 0x18c53d40078036) (w 0x4003801d94a2 0x454980688003 0x231c4b74007815e 0xb63b6877118be)))) (q (q (q (w 0x157472e8ddf01ad 0x27a473789af0073 0xb45018b870176 0x106c46d89750f8e) (w 0xb653885a3139a 0x2d847e2876d22e9 0xe44d7820b1cde 0x280c5c380bb13d2)) (q (w 0x2e40168acd2306 0x19343fa86c7016e 0x168c20d80f3139a 0x3dc39f8a7d0326) (w 0x29c4003801b0d6e 0x1362016ca610002 0x17e407584db1d0e 0x2c3c4198e4f0796))) (q (q (w 0x32c223841b1f92 0x1644e688e5159a 0x3cfc549898112ea 0x29c4530802d0fce) (w 0x407b801b0e7e 0x64a016c7c5000e 0x94032403984da 0x1c8435080390fa6)) (q (w 0x19653d857904d6 0x192036c61722b9 0x3dc00d8007005a 0x29ec0008067005b) (w 0x64c0258a7680cb 0x1c03280170ca2 0x12e00d80f7005a 0x1f142bc80251785))))) (q (q (q (q (w 0x12c3e9800700ca 0x453885a10036 0xf3c5af4001805a 0x10640fc8454800f) (w 0xae11b802a8037 0x28fa016c31d1f19 0x12e07880018002 0x10cc032c0b10001)) (q (w 0x114c51a406794e6 0x3bb440290970f22 0x209400087c300fe 0x406a041c06700ca) (w 0x25c05f8a3505f6 0x2b6c03380650106 0x20e53e8a790ca2 0x4041809514f5))) (q (q (w 0x19e0338a7a8107 0x1dc4b58ced1405 0x29f43778713221e 0x19c03289cd063a) (w 0x29dc0418a7b0096 0x367a057c001019a 0x1fc06d8bb70f22 0x1db458b40b78002)) (q (w 0x2b205cc4211e1a 0x1dc2c885ed08ea 0x2e4501874902ba 0x15ec04d80b713d2) (w 0x1a8418e8a7d0f86 0x19451a80af0e42 0x29dc041804b00ce 0x2b653d8001019a)))) (q (q (q (w 0x17b43a48f371015 0x356412085e30842 0x2bc056806f0116 0x26c042807f146a) (w 0xc7453e87c30af6 0x12c03380650d42 0x33453b808314f6 0x18427040678002)) (q (w 0x43447e08af1191a 0x239456689671a32 0x19444c0897512fa 0x4350831d0136) (w 0x236a030c7210096 0x108422b8a03025a 0x19c58b83cf0822 0x1c8403087c70eda))) (q (q (w 0x1a8418e809b14f6 0x40668a770106 0x18600080950096 0x57404380531405) (w 0x1454006863512ba 0x28d436c890d1a16 0x11a453c898111ca 0x2b3403289cd09ea)) (q (w 0x1f9c65387c712ea 0x3340258a770d4a 0x15ec0308a7b0002 0x46f410d8a0280a7) (w 0x1944e68053005a 0x1f1c4c0897511ca 0x29ec65386a50fa6 0x40668a770096)))))))) (q (q (q (q (q (q (q (w 0x404a80610fce 0x14e3e884008097 0x4030c0b11399 0x19402586bc80cb) (w 0x2732025c001012a 0x1ac528406581ca 0x6025800100cf 0xf44d786cd10b9)) (q (w 0x29d43d086b116ba 0x273455580e90002 0x29cc53c8a3f1406 0x346c5288a7114f6) (w 0x2445a2403d94e6 0x1efc02684950d9a 0x239453b80411556 0x1ac47cd8981008a))) (q (q (w 0x273453c8a75039a 0x27340748001147e 0x1065288a7114f6 0x102022c65b0cbd) (w 0xf6539803d1a36 0x29ec020c0b10865 0x3f6201eca73007a 0x3e742858319026a)) (q (w 0x2e7c56184cd1c3a 0x239420d860100b6 0x25d45668981119a 0x17e4070404b9f36) (w 0x3a453b84b7041e 0x484c0058075011e 0x239485589af14ea 0x2aac000841b1302)))) (q (q (q (w 0x33c40258a031f36 0x453a8a3f0e7e 0x29c401e8a7b0866 0x29ca01eca5114e6) (w 0xf601e8a7b0082 0x10601e84f500c9 0x145a025c2790609 0x104548803d01ca)) (q (w 0x29d2020c019007b 0x2a4028404d8002 0xf6000803d0082 0x3de40ad80db00dd) (w 0xf453940418b1e 0x274c12d89d4807b 0x9b202dc0011392 0xc5c064406584d6))) (q (q (w 0x1a6c135924312ca 0x1bc44c78d4d0fa6 0xf2035c7a50e42 0x1674028407f8962) (w 0xf6539807f007a 0x156c0de825915ad 0x30203fc001104a 0x1fc1988613212e)) (q (w 0x356459b40838166 0x1b341ab8f012482 0x4412855b092a 0x23e3528ff68117) (w 0x2a634b87a10211 0x1fe2056c10709b1 0x28d2057c82503b6 0x490406240b780fe))))) (q (q (q (q (w 0x12e2ad84950096 0x2341178b4b015d 0x1c4d140b9904a 0x425c26c90730186) (w 0x76c8f38a77018e 0x282a003c0b9104a 0x1dfc32240bb840e 0x425c26c85570186)) (q (w 0x76c00380bb018e 0x1f1c4c088e5104a 0x106c01e804314f2 0x1343d086b10f8e) (w 0x29c453e8069139a 0x3a407889c6800f 0x8dc06180ae8177 0x7e459d89a9079e))) (q (q (w 0x2604472842123ce 0x2e405889e30f8e 0x11c4fe40af807a 0x11e01e80b1015e) (w 0x1e8402380b11491 0x2012023c04d0d62 0xf4412807d00a6 0x2ec02389cc80a7)) (q (w 0x1e53e8a71000e 0x181406a80a91661 0x46747948d5b0a22 0x2b3449c8421125e) (w 0x26044728d8312ea 0x1f1c4bb8abb0a66 0x11e02687d30f42 0x2eb4009803710d5)))) (q (q (q (w 0x9940e8829d0532 0x35401382eb061a 0x239420d8005161e 0x14cc4c088a5119a) (w 0x1c3e989771576 0x1ac43e38975159a 0x28fa002c04d0f42 0x3a400280078162)) (q (w 0x41da002c9cd14e2 0x209484b88010a96 0x17453d4013812e 0x27c1b484d8804f) (w 0xde06f84d70be2 0x4e04b832d0025 0x273204bcc0f1b59 0x1601d8005004e))) (q (q (w 0x9e2ad81bd0241 0x29f2002c0051399 0x59c68b85f9016e 0x25d45668981119a) (w 0x1fc53e403b807a 0xec01e807f8e92 0x140b38a35000a 0x20940258a348077)) (q (w 0x1a4c34b8a7d14ee 0x13401e803b1f36 0xee000800502ce 0x434418a83bb049d) (w 0x3e041fb8eb11a2e 0x233447281ff0252 0x1f1c4ba8acd1302 0x12e02687a10d62)))))) (q (q (q (q (q (w 0x12c53b86cd052d 0x1ac43e380050086 0xf402687a10076 0xee0028167146a) (w 0xa601d80290009 0x1fc059830b1f01 0xee01e8a7d037a 0x35b402a846d086d)) (q (w 0x30c37791e91ba2 0xc2c4d783cf00a6 0x10847c091e71d62 0x1e843e3898111ca) (w 0x76c0458a770ab6 0x1da021c03d104a 0x280c3a4804b8702 0x28fc53e803b0086))) (q (q (w 0xa43c5803d0f42 0x20a01dc04d000a 0x29f451a8043904a 0xf401d86930d62) (w 0xee0028167009a 0x28fa023c1ff008d 0x1d3a029c02901e2 0xf410f8a0307ce)) (q (w 0x31ec3ca81e080ab 0x1b341ab849501f2 0x2604472805480ff 0x1202ac7a10f8e) (w 0x11c02980550f16 0xee01d804d000a 0xf451f807f14ed 0xa4026803b0d2e)))) (q (q (q (w 0xa6000803b0d5e 0x29da01dc03d0326 0x17e4013828b009e 0x10b41fb921b0e3e) (w 0x1f1c01e823314a2 0xa4002803b0f42 0x9e002878b009a 0x156c71887ff14ed)) (q (w 0x1a4c01e86af0002 0x294441883370002 0x9c34b86b1007a 0x6ba013c029009a) (w 0x16ac080403b8952 0xa4002803d0076 0x2a4c0024027804e 0x10a013ca79004e))) (q (q (w 0x645168029837a 0x48742cb403b94fa 0x20942f8808d1696 0x24c91883b48087) (w 0x11e53e800906e6 0xdc1da404f807a 0x366201bc00906e6 0x3fc42181050142)) (q (w 0x5d4124830d090e 0x21dc6d78c691a5e 0x232446588a1128e 0x239c1358073118a) (w 0x106c2bc8a6113d2 0xdc027812903fe 0xf40b38a7d0076 0xc6c04b8c68806f))))) (q (q (q (q (w 0x9ac0398227135e 0x29ec2bc8a6105c6 0x11c501804f8c2a 0x13420d803b006e) (w 0xf4013800502ce 0xf453e800914a2 0x12ec0538b328013 0x161c03c80b301f6)) (q (w 0x30459b832d0332 0x30c1c0870d018a 0x76c2ca85e3212e 0xde3e18085104a) (w 0x1314018802f00dd 0x76c2ad80c31ba2 0x138c90e402f904a 0x21c01780130b2e))) (q (q (w 0x10c11e80371ab2 0x2094049855b02e2 0x12a009c08514fa 0x48c452580130c2a) (w 0x28fa009ca7d0126 0x4c516802f812a 0xc601e8167088e 0x24c91883c10025)) (q (w 0x18c1e0401394fa 0x14004803114a2 0x2601e802714fa 0x28b453e80470051) (w 0xf43498e8302ce 0x1acc07840298126 0xa40098a4b14da 0x29c400486931d06)))) (q (q (q (w 0x59c026803d0126 0x29ea004c027000a 0x37d43654013804e 0x23144668939133e) (w 0x19244738129105a 0x15e4501841b1bb2 0x13453087d3003a 0x1362014c027000a)) (q (w 0x7cc0cb8c950556 0x18c00480050052 0x37c26b882b0032 0x22018c03d0026) (w 0xf406f80190052 0xfc4ff40098026 0x59c01880090b7e 0x260098063000a))) (q (q (w 0x7401e841b009d 0x4c06f80190012 0x9c002804d007a 0x3a0a002c013005e) (w 0x14349801300f6 0x1653c8a71007a 0x2653d80690b46 0x1b348898fe30159)) (q (w 0x460c53b8a611406 0x27342bd808f00ae 0x401e8a7d104a 0x260447289cd000e) (w 0x1e8435887c712ea 0x142d18005009a 0x2c3c2be82ea8027 0x1f1c4ba8acd011e))))))) (q (q (q (q (q (q (w 0x13400287a10d62 0x2400989cd000e 0x1e02c80050b46 0x1a004c2d304c1) (w 0x1e53d80050b46 0x14400340138032 0x8246208c50804f 0x9ac01c812f0836)) (q (w 0x28fc05589e90d36 0x140268a7d14ee 0x156c0138013002e 0x20ac37187cf0f0e) (w 0x4e003803d00f6 0x13dc5bd8ee71c61 0x4610684d30022 0x156c37180130fce))) (q (q (w 0x20ac00b80050af6 0x4e000803d000e 0x14009914f004d 0xa62d080e68027) (w 0x5c2ad86e30021 0xa4000803d1056 0x15ec01e862701c6 0x9c00280070026)) (q (w 0x1404a8006800b 0xa9453b400594f2 0x49e4003c00b1342 0x271c35487a10f8e) (w 0x3a44e789d313b2 0x460008005007a 0x1e4c001800900dd 0x36411780d317a2)))) (q (q (q (w 0x1439f8011076a 0x17c4046807d088e 0x260008a7d007a 0x46002872100c9) (w 0x24bc16180b50145 0xc740658fc908da 0x2442ae8145098a 0x24e45668a771a8e)) (q (w 0x2c4d188e5119a 0x49e44c0897712ea 0x278c35487a10f8e 0x27bc4f589bf13ea) (w 0x1084002803d0012 0x1a004c0010952 0x1aa43d087c716c2 0x273c4e989d9138e))) (q (q (w 0x4002803d01d2 0x4e00083a6800f 0x9e12186f50089 0xa68a389070b65) (w 0x9c01480a10509 0x2ad478c84c508da 0x2a7c69e8f4d1ede 0x2d6c0098a9914e2)) (q (w 0x237c5b280cb1272 0x6c00888db11ba 0x349c18e83b5147e 0x111c01e8627000e) (w 0x7e42548421000a 0x26d2003c0010012 0x333c5ae808d0056 0x2a0454c902d13de))))) (q (q (q (q (w 0x14693803d0c4e 0x74471f40098002 0x90c7c88b690ef2 0x32c7e480b50146) (w 0x23944668939159a 0x24bc4c0897712ea 0xc7421087a11f36 0x1c4538401b800a)) (q (w 0x2400d89f514c2 0x29f401e801114ee 0x40028d270842 0x3a44e68007147e) (w 0x15c5314007939a 0x4c2bc40098002 0x349c00888df16b6 0x14210831d08aa))) (q (q (w 0x292a00dc00103f2 0x2d6c00d8a451f36 0x349c18e845511be 0x108400381f900d2) (w 0x280c003c001000a 0x9e24a8b628037 0x371c3c980030281 0x17c406c80ef17a2)) (q (w 0x29dc01389eb011a 0x8940748d270022 0x1f4002873f007a 0x844df40038002) (w 0x29f401e8003139e 0x1bc04486be8007 0x1e6400f802301a6 0x1d4423877b0606)))) (q (q (q (w 0x1efc6ab84a11c26 0x349c0088a77006a 0x894074814b16c6 0x185403e8447000a) (w 0x244e68001007a 0x6c53e803d0006 0x34c27985648007 0x26431e80fd18b2)) (q (w 0x52c5b185f101b2 0x278c30a8049044a 0xf40018a41138e 0x1c53e80050e7e) (w 0x3fb44db40038036 0x2a7c54a901d0f42 0xf45b180270bce 0x4542003c001000a))) (q (q (w 0x207426c87d90e4e 0x3af42fc8611161a 0x106c002803d0c7a 0x440038a70803f) (w 0x29f400280e91a4e 0x420d80030036 0x27541da8080800f 0x27643548f9b0016)) (q (w 0xf400389cf13a6 0x400d8005088e 0x18f4295844a800f 0x34ac53b8035212e) (w 0x2b344b38fc908aa 0x26044ba897d11ca 0x185420d807d0026 0x1418e814b044a)))))) (q (q (q (q (q (w 0xf400480e90022 0x1bc044819a8017 0x88401187990606 0x1d43bd8e131dca) (w 0xd43df8f6d0942 0x440058a9f096e 0x3a40a58b631a4e 0x1f42238005044a)) (q (w 0xf40048615033e 0x29f400389cd0002 0xe51f80030036 0x5478c85b50c19) (w 0xc7422a81f30c86 0xf54342892b01d2 0x239455d8acd1812 0x26044bb89750bf2))) (q (q (w 0x4c79487290e4e 0x106c0028627233a 0x1e000803d036a 0x264fa822f02c5) (w 0x2400386b701d1 0x1cfc3f38833007a 0x2cea003c447000a 0xf4794920f079a)) (q (w 0x1adc0a28cf48013 0x6d4002873f0012 0xf9c53d8001007a 0x1cfc3f38833000e) (w 0x29c420d8447000a 0x1e51f89cd0006 0x282454a80350ac9 0x40e43db86f1019e)))) (q (q (q (w 0x32f43219233002a 0x3a418e845503e6 0x17e44728acd12ce 0x25d44be83d507ca) (w 0x2479487291302 0x33e4673919d0f8e 0x1439f862701a2 0x401e841b0fce)) (q (w 0x1cfc3f3883314f6 0xc5388447000a 0x18451f89cd000e 0x29140088a948007) (w 0x17400140078002 0x271c02d80188013 0x5c00284470012 0xe00180950006))) (q (q (w 0x1401e82a5001d 0x260029235135e 0x2394004878b0005 0x1343548f9b1302) (w 0xed451f80050006 0x29ec223800302ce 0x47fc7e081248013 0x24e4390864905de)) (q (w 0x25d45668b6512ee 0x147cd897d12ce 0x125423b832e8017 0xa0c2c78551001a) (w 0x1439f80771d4e 0x57401e86150f86 0xa7402f8a350002 0x4c1318981114a))))) (q (q (q (q (w 0x115450184111b16 0x3c4693831d005a 0x2140018167000a 0x2600080090136) (w 0x2d6c0008cf10025 0x1439f800911be 0x442bc400994f6 0x254349800d947e)) (q (w 0x1f1453e80190542 0x22007c03d0f76 0x361c60a40118032 0x227c09486ad1bb2) (w 0x237c5238a951216 0x10840168b8511b6 0x1418e87d303fe 0x9454a40138002))) (q (q (w 0x560008005148a 0x1cfc20d8cab09f9 0x6e002831d0d5a 0x120c1e7823f0081) (w 0x2b4430a8c8913c6 0x27f439081a519c6 0x1e94378801b148e 0x4418e8013002a)) (q (w 0xf403d8017000a 0xc004800f0fa6 0xe5388009012a 0xf2004c03d0326) (w 0xc528400f8326 0x162009c0ed0023 0x17e41ce40158006 0x8d478c88390c7a)))) (q (q (q (w 0xf453b89e91ede 0x25d456687e70f16 0x354c2e886f12082 0x5400889771576) (w 0x4c79f804d07b6 0x72004c0050012 0x3c2a004c0090006 0x36044b085df10ae)) (q (w 0x25947e58b651aa6 0x3afc684806b131e 0x1f4c390924304d6 0x1435686f10f4a) (w 0xc03380088023 0x3744ba400394e2 0xc3e383670836 0x1439086a90f42))) (q (q (w 0x13401e862704a6 0x3f047d690408013 0xbbc005838b22fe 0x25d44728b65159a) (w 0x1e8404d87c71302 0x14390804d0d52 0x64c0018009147e 0x2940e24009807a)) (q (w 0x17c406c80ef21aa 0x2e01e8225033e 0x26bc00f806d212d 0x27a473783e307a6) (w 0x1d1c295871f0016 0x2b340048a772072 0x167c530897d12ce 0x3f241e780cb063a))))))))) (q (q (q (q (w 0x29f4501822501d2 0x273401e89752306 0x1aa43e3898111ca 0xc02687a1000a) (w 0x436c78c40098836 0x762005c03d0016 0x4e00180050e4e 0x5600185a300d1)) (q (w 0x3d41e981a30b75 0x1bcc530800b13d2 0x167c50186ef0dea 0x29f44e68009079e) (w 0x168c0658fc908aa 0x460c0098015063a 0x25d45ad88e5159a 0x27420d87c71302))) (q (q (w 0xc02686a90f42 0xf43138253000a 0x2e2d180608013 0x260018009147e) (w 0x11541ea8cbd0065 0x180c47289671f92 0x25f42e587290bf2 0xc748ce8f291302)) (q (w 0x106c00a86b71e7e 0x111c4198003007a 0x243f380050e7e 0xc0058a3f0f8a) (w 0x1642d180028013 0x1a8400340038012 0x2a6400b8a95000a 0x29ea003c0010006)))) (q (q (w 0x2e00c80098006 0x2c00386ad0019 0x3c001c003000a 0x295c0088a58800b) (w 0x5c002800b0006 0x2403180010012 0x2540044001947e 0x2)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h42 h44 h59 h63 h64 h92 h106
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3995 u42 42) u106 106)
  have u81 := (R (R Z3996 u42 42) u106 106)
  have u33 := (R (R Z4081 u42 42) u106 106)
  have u97 := (R (R Z4082 u42 42) u106 106)
  have u53 := (R (R Z4118 u42 42) u106 106)
  have u117 := (R (R Z4119 u42 42) u106 106)
  have good : Claims4 f s2695528 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3204,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z785,Z3969,Z785,Z785⟩,Z1541,(R u63 Z2392 63)⟩,⟨⟨Z177,Z3456,Z177,Z177⟩,⟨Z980,Z4125,Z980,Z980⟩,(R (R Z1763 u97 97) u106 106),Z2630⟩,⟨⟨Z462,Z3668,Z462,Z462⟩,(R u85 Z1168 85),Z1957,(R Z2776 u53 53)⟩,⟨⟨Z621,Z3864,Z621,Z621⟩,(R u92 Z1370 92),Z2183,(R u121 Z2932 121)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3302,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z808,Z4026,Z808,Z808⟩,(R u63 Z1563 63),(R Z2432 u127 127)⟩,⟨⟨Z247,Z3512,Z247,Z247⟩,⟨(R u92 Z1017 92),Z4152,(R u92 Z1017 92),(R u92 Z1017 92)⟩,Z1811,Z2654⟩,⟨⟨(R Z511 u106 106),Z3747,(R Z511 u106 106),(R Z511 u106 106)⟩,Z1202,(R u101 Z1996 101),(R u63 Z2811 63)⟩,⟨⟨Z672,Z3895,Z672,Z672⟩,(R u92 Z1433 92),(R u44 Z2232 44),(R u57 Z2948 57)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3323,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z894,Z4055,Z894,Z894⟩,(R Z1601 u127 127),Z2485⟩,⟨⟨Z332,Z3570,Z332,Z332⟩,(R u21 Z1080 21),Z1854,Z2673⟩,⟨⟨Z539,Z3784,Z539,Z539⟩,Z1235,Z2033,Z2863⟩,⟨⟨Z718,Z3919,Z718,Z718⟩,(R u85 Z1481 85),(R u101 Z2310 101),(R u121 Z3040 121)⟩⟩,⟨⟨⟨Z146,Z3395,Z146,Z146⟩,⟨(R Z932 u81 81),(R (R Z4103 u42 42) u106 106),(R Z932 u81 81),(R Z932 u81 81)⟩,(R u92 Z1644 92),Z2579⟩,⟨⟨Z404,Z3617,Z404,Z404⟩,(R u21 Z1131 21),(R u37 Z1908 37),Z2689⟩,⟨⟨Z559,Z3826,Z559,Z559⟩,(R Z1311 u28 28),Z2057,Z2906⟩,⟨⟨Z763,Z3944,Z763,Z763⟩,Z1513,(R Z2351 u42 42),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3208,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z789,Z3973,Z789,Z789⟩,Z1545,(R u63 Z2401 63)⟩,⟨⟨Z181,Z3467,Z181,Z181⟩,⟨(R Z985 u81 81),Z4131,(R Z985 u81 81),(R Z985 u81 81)⟩,Z1782,Z2642⟩,⟨⟨Z473,Z3703,Z473,Z473⟩,Z1180,(R u37 Z1961 37),Z2791⟩,⟨⟨Z645,Z3874,Z645,Z645⟩,(R u92 Z1421 92),Z2211,(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3306,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z813,Z4032,Z813,Z813⟩,Z1570,Z2437⟩,⟨⟨Z287,Z3519,Z287,Z287⟩,(R u92 Z1029 92),Z1818,Z2658⟩,⟨⟨Z518,Z3756,Z518,Z518⟩,Z1215,Z2009,(R u63 Z2815 63)⟩,⟨⟨Z684,Z3902,Z684,Z684⟩,(R u92 Z1437 92),(R u44 Z2242 44),(R u57 Z2955 57)⟩⟩,⟨⟨⟨Z113,Z3328,Z113,Z113⟩,⟨Z899,Z4061,Z899,Z899⟩,Z1608,(R u57 Z2490 57)⟩,⟨⟨(R Z348 u69 69),Z3577,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u85 Z1103 85),(R Z1869 u108 108),Z2677⟩,⟨⟨Z544,Z3791,Z544,Z544⟩,(R u57 Z1248 57),Z2044,(R Z2883 u64 64)⟩,⟨⟨Z722,Z3925,Z722,Z722⟩,(R u85 Z1490 85),(R u101 Z2317 101),(R u92 Z3085 92)⟩⟩,⟨⟨⟨Z152,Z3415,Z152,Z152⟩,⟨Z944,Z4107,Z944,Z944⟩,(R u92 Z1651 92),Z2590⟩,⟨⟨(R u1 Z411 1),Z3632,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u21 Z1141 21),(R u37 Z1914 37),Z2693⟩,⟨⟨Z566,Z3830,Z566,Z566⟩,(R u92 Z1325 92),Z2064,Z2910⟩,⟨⟨Z772,(R (R Z3950 u42 42) u106 106),Z772,Z772⟩,Z1517,Z2359,Z3178⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u63 Z3226 63),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z794,Z3979,Z794,Z794⟩,Z1553,Z2412⟩,⟨⟨Z185,Z3491,Z185,Z185⟩,⟨Z993,Z4138,Z993,Z993⟩,Z1796,Z2646⟩,⟨⟨Z488,Z3725,Z488,Z488⟩,Z1190,(R u37 Z1972 37),Z2795⟩,⟨⟨Z651,Z3879,Z651,Z651⟩,(R u92 Z1425 92),(R Z2219 u108 108),(R u121 Z2940 121)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3310,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z817,Z4041,Z817,Z817⟩,Z1574,(R Z2459 u64 64)⟩,⟨⟨(R Z296 u69 69),Z3525,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1044 21),(R u44 Z1833 44),Z2662⟩,⟨⟨Z524,Z3769,Z524,Z524⟩,Z1221,Z2023,Z2838⟩,⟨⟨Z694,Z3908,Z694,Z694⟩,(R u92 Z1441 92),(R u44 (R Z2247 u42 42) 44),(R u121 Z2977 121)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3339,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z906 u17 17),(R (R Z4068 u42 42) u106 106),(R Z906 u17 17),(R Z906 u17 17)⟩,(R (R Z1629 u28 28) u64 64),Z2541⟩,⟨⟨Z371,Z3591,Z371,Z371⟩,(R u85 Z1107 85),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2681⟩,⟨⟨Z548,Z3810,Z548,Z548⟩,(R u121 Z1274 121),Z2048,Z2888⟩,⟨⟨Z731,Z3931,Z731,Z731⟩,Z1501,Z2329,Z3105⟩⟩,⟨⟨⟨Z160,Z3430,Z160,Z160⟩,⟨Z956,(R (R Z4114 u42 42) u106 106),Z956,Z956⟩,Z1728,Z2594⟩,⟨⟨(R u65 Z443 65),Z3644,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u21 Z1145 21),(R u101 Z1934 101),Z2764⟩,⟨⟨(R u44 Z574 44),Z3841,(R u44 Z574 44),(R u44 Z574 44)⟩,Z1339,(R (R Z2086 u33 33) u42 42),(R u57 Z2918 57)⟩,⟨⟨Z776,Z3954,Z776,Z776⟩,Z1521,Z2371,(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R u63 (R Z3233 u59 59) 63) u64 64),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z804,Z4022,Z804,Z804⟩,Z1559,Z2421⟩,⟨⟨Z190,Z3505,Z190,Z190⟩,⟨(R Z1011 u28 28),Z4145,(R Z1011 u28 28),(R Z1011 u28 28)⟩,Z1801,Z2650⟩,⟨⟨Z499,Z3730,Z499,Z499⟩,Z1197,(R u101 Z1986 101),(R Z2802 u117 117)⟩,⟨⟨(R Z668 u69 69),Z3883,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u92 Z1429 92),(R u44 Z2228 44),(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3318,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z822,Z4048,Z822,Z822⟩,Z1585,Z2471⟩,⟨⟨Z309,Z3564,Z309,Z309⟩,(R u85 Z1066 85),Z1845,Z2666⟩,⟨⟨Z531,Z3776,Z531,Z531⟩,Z1227,Z2028,(R (R Z2853 u117 117) u127 127)⟩,⟨⟨Z702,Z3914,Z702,Z702⟩,(R u21 Z1449 21),(R u37 Z2287 37),(R u121 Z3027 121)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3357,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z925,Z4072,Z925,Z925⟩,(R u92 Z1637 92),Z2563⟩,⟨⟨Z400,Z3608,Z400,Z400⟩,(R u85 Z1111 85),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2685⟩,⟨⟨Z555,Z3820,Z555,Z555⟩,Z1288,Z2052,Z2897⟩,⟨⟨Z749,Z3937,Z749,Z749⟩,Z1507,Z2343,(R u63 (R u57 Z3117 57) 63)⟩⟩,⟨⟨⟨Z173,Z3439,Z173,Z173⟩,⟨Z969,(R (R Z4120 u42 42) u106 106),Z969,Z969⟩,Z1754,(R Z2615 u59 59)⟩,⟨⟨(R u65 Z450 65),Z3658,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1158 85),(R u101 Z1938 101),Z2768⟩,⟨⟨(R u92 Z599 92),Z3860,(R u92 Z599 92),(R u92 Z599 92)⟩,(R (R Z1364 u28 28) u59 59),(R (R Z2112 u97 97) u106 106),(R u57 Z2927 57)⟩,⟨⟨Z780,Z3963,Z780,Z780⟩,Z1532,Z2382,Z3197⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3205,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z786,(R (R Z3970 u42 42) u106 106),Z786,Z786⟩,Z1542,(R u63 Z2394 63)⟩,⟨⟨Z178,Z3460,Z178,Z178⟩,⟨Z981,Z4126,Z981,Z981⟩,Z1765,Z2636⟩,⟨⟨Z465,Z3670,Z465,Z465⟩,(R u85 Z1169 85),Z1958,(R Z2777 u53 53)⟩,⟨⟨Z622,Z3866,Z622,Z622⟩,(R u92 Z1372 92),Z2188,(R u121 Z2933 121)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3303,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z809,Z4027,Z809,Z809⟩,Z1565,(R Z2433 u127 127)⟩,⟨⟨(R Z272 u5 5),Z3514,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u92 Z1020 92),Z4162,(R u92 Z1020 92),(R u92 Z1020 92)⟩,(R Z1813 u97 97),Z2655⟩,⟨⟨Z512,Z3749,Z512,Z512⟩,Z1205,(R u101 Z1997 101),Z2812⟩,⟨⟨Z674,Z3896,Z674,Z674⟩,(R u92 Z1434 92),(R u44 Z2233 44),(R u57 Z2950 57)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3325,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z896,Z4056,Z896,Z896⟩,(R Z1602 u127 127),(R Z2486 u108 108)⟩,⟨⟨Z334,Z3572,Z334,Z334⟩,(R u21 Z1081 21),(R Z1865 u108 108),Z2674⟩,⟨⟨Z541,Z3786,Z541,Z541⟩,(R u57 Z1239 57),Z2034,Z2866⟩,⟨⟨Z719,Z3922,Z719,Z719⟩,(R u85 Z1482 85),(R u101 Z2311 101),(R u121 Z3041 121)⟩⟩,⟨⟨⟨Z147,Z3397,Z147,Z147⟩,⟨Z936,Z4104,Z936,Z936⟩,(R u92 Z1645 92),Z2586⟩,⟨⟨Z405,Z3618,Z405,Z405⟩,(R u21 Z1132 21),(R u37 Z1910 37),Z2690⟩,⟨⟨Z560,Z3827,Z560,Z560⟩,(R Z1312 u28 28),Z2058,Z2907⟩,⟨⟨Z764,Z3945,Z764,Z764⟩,Z1514,(R Z2352 u42 42),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3209,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z791,Z3974,Z791,Z791⟩,Z1546,(R u63 Z2402 63)⟩,⟨⟨Z182,Z3473,Z182,Z182⟩,⟨(R Z986 u81 81),Z4133,(R Z986 u81 81),(R Z986 u81 81)⟩,Z1785,Z2643⟩,⟨⟨Z476,Z3716,Z476,Z476⟩,Z1182,(R u37 Z1962 37),Z2792⟩,⟨⟨Z647,Z3875,Z647,Z647⟩,(R u92 Z1422 92),Z2214,(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3307,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z814,Z4034,Z814,Z814⟩,(R u63 Z1571 63),(R u44 Z2440 44)⟩,⟨⟨Z288,Z3521,Z288,Z288⟩,(R u92 Z1032 92),Z1822,Z2659⟩,⟨⟨Z519,Z3757,Z519,Z519⟩,Z1217,Z2011,(R u63 Z2823 63)⟩,⟨⟨Z687,Z3903,Z687,Z687⟩,(R u92 Z1438 92),(R u44 Z2243 44),(R u121 Z2973 121)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3331,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z901,Z4062,Z901,Z901⟩,Z1620,(R (R (R Z2511 u17 17) u33 33) u53 53)⟩,⟨⟨(R Z349 u69 69),Z3578,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1104 85),(R Z1870 u108 108),Z2678⟩,⟨⟨Z545,Z3792,Z545,Z545⟩,(R u57 Z1251 57),Z2045,(R Z2884 u64 64)⟩,⟨⟨Z723,Z3928,Z723,Z723⟩,(R u85 Z1493 85),(R u101 Z2320 101),(R u92 Z3091 92)⟩⟩,⟨⟨⟨Z155,Z3424,Z155,Z155⟩,⟨Z945,Z4110,Z945,Z945⟩,Z1656,Z2591⟩,⟨⟨(R u65 Z434 65),Z3635,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1142 21),(R u37 Z1915 37),Z2695⟩,⟨⟨Z567,Z3832,Z567,Z567⟩,(R u92 Z1326 92),(R u57 Z2076 57),Z2911⟩,⟨⟨Z773,Z3951,Z773,Z773⟩,Z1518,Z2365,(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u63 Z3227 63),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z796,Z4017,Z796,Z796⟩,Z1554,Z2413⟩,⟨⟨Z186,Z3495,Z186,Z186⟩,⟨Z996,Z4139,Z996,Z996⟩,Z1797,Z2647⟩,⟨⟨Z491,Z3726,Z491,Z491⟩,Z1191,(R u37 Z1973 37),Z2796⟩,⟨⟨Z654,Z3880,Z654,Z654⟩,(R u92 Z1426 92),(R Z2220 u108 108),(R u121 Z2941 121)⟩⟩,⟨⟨⟨Z87,(R Z3312 u127 127),Z87,Z87⟩,⟨Z818,Z4042,Z818,Z818⟩,Z1580,Z2464⟩,⟨⟨(R Z297 u69 69),Z3540,(R Z297 u69 69),(R Z297 u69 69)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u44 Z1835 44),Z2663⟩,⟨⟨Z528,Z3773,Z528,Z528⟩,Z1223,Z2025,Z2839⟩,⟨⟨Z698,Z3909,Z698,Z698⟩,(R u92 Z1442 92),(R u44 Z2248 44),(R u121 Z2979 121)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3341,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z922,Z4069,Z922,Z922⟩,(R Z1630 u64 64),Z2554⟩,⟨⟨Z372,Z3596,Z372,Z372⟩,(R u85 Z1108 85),(R u101 Z1889 101),Z2682⟩,⟨⟨Z550,Z3816,Z550,Z550⟩,(R u121 Z1277 121),Z2049,Z2889⟩,⟨⟨Z733,Z3932,Z733,Z733⟩,Z1503,Z2332,(R u63 (R u57 Z3106 57) 63)⟩⟩,⟨⟨⟨Z161,Z3432,Z161,Z161⟩,⟨(R Z957 u17 17),(R (R Z4115 u42 42) u106 106),(R Z957 u17 17),(R Z957 u17 17)⟩,(R (R Z1734 u33 33) u42 42),Z2601⟩,⟨⟨(R u65 Z446 65),Z3645,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1154,(R u101 Z1935 101),Z2765⟩,⟨⟨(R u44 Z578 44),Z3854,(R u44 Z578 44),(R u44 Z578 44)⟩,Z1341,(R u121 Z2102 121),(R u57 Z2923 57)⟩,⟨⟨Z777,Z3957,Z777,Z777⟩,Z1524,Z2375,Z3183⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R u63 (R Z3234 u59 59) 63) u64 64),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z805,(R (R Z4023 u42 42) u106 106),Z805,Z805⟩,(R u63 Z1560 63),Z2426⟩,⟨⟨Z191,Z3508,Z191,Z191⟩,⟨(R Z1013 u28 28),Z4146,(R Z1013 u28 28),(R Z1013 u28 28)⟩,Z1808,Z2651⟩,⟨⟨Z502,Z3732,Z502,Z502⟩,Z1199,(R u101 Z1987 101),(R Z2803 u117 117)⟩,⟨⟨(R Z669 u69 69),Z3884,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u92 Z1430 92),(R u44 Z2229 44),(R u121 Z2945 121)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3319,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z823,Z4050,Z823,Z823⟩,Z1587,(R Z2482 u108 108)⟩,⟨⟨(R Z323 u5 5),Z3566,(R Z323 u5 5),(R Z323 u5 5)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z1847,Z2667⟩,⟨⟨Z532,Z3778,Z532,Z532⟩,Z1228,Z2029,(R (R Z2856 u117 117) u127 127)⟩,⟨⟨Z703,Z3915,Z703,Z703⟩,(R u21 Z1452 21),Z2299,(R u121 Z3028 121)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3378,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z927,Z4075,Z927,Z927⟩,(R u92 Z1638 92),Z2564⟩,⟨⟨Z401,Z3614,Z401,Z401⟩,(R u85 Z1112 85),Z1905,Z2686⟩,⟨⟨Z556,Z3821,Z556,Z556⟩,Z1305,Z2054,Z2899⟩,⟨⟨Z751,Z3938,Z751,Z751⟩,Z1510,Z2344,(R u63 (R u57 Z3118 57) 63)⟩⟩,⟨⟨⟨Z174,Z3441,Z174,Z174⟩,⟨Z971,(R (R Z4121 u42 42) u106 106),Z971,Z971⟩,Z1757,(R Z2616 u59 59)⟩,⟨⟨Z455,Z3661,Z455,Z455⟩,(R u85 Z1159 85),(R u101 Z1939 101),Z2769⟩,⟨⟨(R u92 Z605 92),Z3861,(R u92 Z605 92),(R u92 Z605 92)⟩,(R (R Z1365 u28 28) u59 59),Z2170,(R (R u57 Z2929 57) u59 59)⟩,⟨⟨Z781,Z3964,Z781,Z781⟩,Z1533,(R u63 Z2385 63),Z3198⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3206,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z787,Z3971,Z787,Z787⟩,Z1543,(R u63 Z2398 63)⟩,⟨⟨Z179,Z3463,Z179,Z179⟩,⟨Z982,Z4129,Z982,Z982⟩,Z1773,Z2639⟩,⟨⟨Z470,Z3694,Z470,Z470⟩,(R u85 Z1170 85),(R u37 Z1959 37),(R Z2778 u53 53)⟩,⟨⟨Z624,Z3868,Z624,Z624⟩,(R u92 Z1375 92),(R Z2196 u59 59),(R u121 Z2934 121)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3304,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z810,Z4030,Z810,Z810⟩,(R u63 Z1566 63),(R Z2434 u127 127)⟩,⟨⟨Z284,Z3515,Z284,Z284⟩,⟨(R u92 Z1023 92),Z4163,(R u92 Z1023 92),(R u92 Z1023 92)⟩,(R Z1814 u97 97),Z2656⟩,⟨⟨Z515,Z3752,Z515,Z515⟩,Z1206,(R u101 Z1998 101),Z2813⟩,⟨⟨Z675,Z3897,Z675,Z675⟩,(R u92 Z1435 92),(R u44 Z2240 44),(R u57 Z2951 57)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3326,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z897,Z4057,Z897,Z897⟩,(R Z1604 u127 127),(R Z2487 u108 108)⟩,⟨⟨Z335,Z3574,Z335,Z335⟩,(R u21 Z1083 21),(R Z1866 u108 108),Z2675⟩,⟨⟨Z542,Z3787,Z542,Z542⟩,(R u57 Z1242 57),Z2042,(R Z2880 u64 64)⟩,⟨⟨Z720,Z3923,Z720,Z720⟩,(R u85 Z1487 85),(R u101 Z2313 101),Z3052⟩⟩,⟨⟨⟨Z149,Z3399,Z149,Z149⟩,⟨Z941,Z4105,Z941,Z941⟩,(R u92 Z1649 92),Z2588⟩,⟨⟨Z406,Z3619,Z406,Z406⟩,(R u21 Z1133 21),(R u37 Z1911 37),Z2691⟩,⟨⟨Z562,Z3828,Z562,Z562⟩,(R Z1314 u28 28),Z2060,Z2908⟩,⟨⟨Z770,Z3946,Z770,Z770⟩,Z1515,(R Z2355 u42 42),(R (R Z3155 u117 117) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3210,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z792,Z3977,Z792,Z792⟩,Z1547,Z2404⟩,⟨⟨Z183,Z3488,Z183,Z183⟩,⟨Z989,Z4134,Z989,Z989⟩,(R Z1787 u33 33),Z2644⟩,⟨⟨(R Z481 u42 42),Z3719,(R Z481 u42 42),(R Z481 u42 42)⟩,Z1187,(R u37 Z1969 37),Z2793⟩,⟨⟨Z648,Z3876,Z648,Z648⟩,(R u92 Z1423 92),(R Z2217 u108 108),(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3308,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z815,Z4035,Z815,Z815⟩,(R u63 Z1572 63),(R u44 Z2442 44)⟩,⟨⟨Z291,Z3522,Z291,Z291⟩,(R u92 Z1035 92),(R u44 Z1823 44),Z2660⟩,⟨⟨Z520,Z3762,Z520,Z520⟩,Z1218,Z2019,(R u63 Z2824 63)⟩,⟨⟨Z688,Z3906,Z688,Z688⟩,(R u92 Z1439 92),(R u44 (R Z2244 u42 42) 44),(R u121 Z2974 121)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3333,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z903,Z4063,Z903,Z903⟩,(R Z1627 u28 28),(R u121 Z2516 121)⟩,⟨⟨(R Z352 u69 69),Z3579,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1105 85),(R u37 Z1873 37),Z2679⟩,⟨⟨Z546,Z3793,Z546,Z546⟩,(R u121 Z1265 121),Z2046,(R Z2885 u64 64)⟩,⟨⟨Z724,(R (R Z3929 u42 42) u106 106),Z724,Z724⟩,Z1496,(R u101 Z2322 101),(R u92 Z3096 92)⟩⟩,⟨⟨⟨Z157,Z3427,Z157,Z157⟩,⟨Z946,Z4111,Z946,Z946⟩,Z1712,Z2592⟩,⟨⟨(R u65 Z440 65),Z3639,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u21 Z1143 21),(R u101 Z1932 101),Z2696⟩,⟨⟨(R u44 Z569 44),Z3833,(R u44 Z569 44),(R u44 Z569 44)⟩,(R u92 Z1328 92),(R u57 Z2080 57),(R u57 Z2915 57)⟩,⟨⟨Z774,Z3952,Z774,Z774⟩,Z1519,Z2369,(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R u63 Z3231 63),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z797,Z4018,Z797,Z797⟩,(R u63 Z1557 63),Z2415⟩,⟨⟨Z187,Z3500,Z187,Z187⟩,⟨Z1001,Z4141,Z1001,Z1001⟩,Z1799,Z2648⟩,⟨⟨Z496,Z3727,Z496,Z496⟩,Z1193,(R u37 Z1974 37),Z2797⟩,⟨⟨Z657,Z3881,Z657,Z657⟩,(R u92 Z1427 92),(R Z2221 u108 108),(R u121 Z2942 121)⟩⟩,⟨⟨⟨Z88,(R Z3314 u127 127),Z88,Z88⟩,⟨Z819,Z4043,Z819,Z819⟩,Z1582,Z2465⟩,⟨⟨(R Z298 u69 69),Z3545,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1060 85),(R u44 Z1836 44),Z2664⟩,⟨⟨Z529,Z3774,Z529,Z529⟩,Z1224,Z2026,Z2842⟩,⟨⟨Z699,Z3910,Z699,Z699⟩,(R u92 Z1445 92),Z2276,(R u121 Z2981 121)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3349,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z923,Z4070,Z923,Z923⟩,(R (R Z1631 u28 28) u64 64),Z2560⟩,⟨⟨Z378,Z3598,Z378,Z378⟩,(R u85 Z1109 85),(R u101 Z1891 101),Z2683⟩,⟨⟨Z551,Z3817,Z551,Z551⟩,(R u121 Z1280 121),Z2050,Z2893⟩,⟨⟨Z747,Z3933,Z747,Z747⟩,Z1504,Z2333,(R u57 Z3111 57)⟩⟩,⟨⟨⟨Z163,Z3433,Z163,Z163⟩,⟨(R Z959 u17 17),(R (R Z4116 u42 42) u106 106),(R Z959 u17 17),(R Z959 u17 17)⟩,Z1750,Z2606⟩,⟨⟨(R u65 Z447 65),Z3649,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u85 Z1156 85),(R u101 Z1936 101),Z2766⟩,⟨⟨(R Z586 u28 28),Z3858,(R Z586 u28 28),(R Z586 u28 28)⟩,Z1358,(R u121 Z2106 121),(R u57 Z2924 57)⟩,⟨⟨Z778,Z3958,Z778,Z778⟩,Z1525,(R Z2377 u106 106),(R Z3184 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R u63 (R Z3236 u59 59) 63) u64 64),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z806,Z4024,Z806,Z806⟩,Z1561,(R Z2429 u127 127)⟩,⟨⟨Z192,Z3509,Z192,Z192⟩,⟨(R Z1014 u28 28),Z4150,(R Z1014 u28 28),(R Z1014 u28 28)⟩,Z1809,Z2652⟩,⟨⟨(R Z508 u106 106),Z3737,(R Z508 u106 106),(R Z508 u106 106)⟩,Z1200,(R u101 Z1988 101),(R Z2804 u117 117)⟩,⟨⟨(R Z670 u69 69),Z3885,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u92 Z1431 92),(R u44 Z2230 44),Z2946⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3321,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z824,Z4053,Z824,Z824⟩,Z1591,(R Z2483 u108 108)⟩,⟨⟨(R Z326 u5 5),Z3568,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u21 Z1077 21),Z1848,Z2668⟩,⟨⟨Z534,Z3780,Z534,Z534⟩,Z1229,Z2030,(R (R Z2858 u117 117) u127 127)⟩,⟨⟨Z705,Z3916,Z705,Z705⟩,Z1470,(R u101 Z2304 101),(R u121 Z3029 121)⟩⟩,⟨⟨⟨Z139,Z3384,Z139,Z139⟩,⟨Z929,Z4076,Z929,Z929⟩,(R u92 Z1639 92),Z2565⟩,⟨⟨Z402,Z3615,Z402,Z402⟩,Z1129,(R u37 Z1906 37),Z2687⟩,⟨⟨Z557,Z3823,Z557,Z557⟩,(R Z1309 u28 28),Z2055,Z2902⟩,⟨⟨Z754,Z3940,Z754,Z754⟩,Z1511,Z2345,(R u57 Z3124 57)⟩⟩,⟨⟨⟨Z175,Z3445,Z175,Z175⟩,⟨Z972,(R (R Z4122 u42 42) u106 106),Z972,Z972⟩,(R (R Z1759 u97 97) u106 106),(R Z2618 u59 59)⟩,⟨⟨Z459,Z3663,Z459,Z459⟩,(R u85 Z1166 85),(R u101 Z1940 101),Z2770⟩,⟨⟨(R Z613 u108 108),Z3862,(R Z613 u108 108),(R Z613 u108 108)⟩,(R (R Z1366 u28 28) u59 59),(R u44 Z2177 44),(R u121 Z2930 121)⟩,⟨⟨Z782,Z3965,Z782,Z782⟩,Z1536,(R u63 Z2388 63),Z3199⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3207,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z788,Z3972,Z788,Z788⟩,Z1544,(R u63 Z2399 63)⟩,⟨⟨Z180,Z3465,Z180,Z180⟩,⟨(R Z983 u81 81),Z4130,(R Z983 u81 81),(R Z983 u81 81)⟩,Z1775,Z2641⟩,⟨⟨Z471,Z3701,Z471,Z471⟩,(R u85 Z1171 85),(R u37 Z1960 37),Z2790⟩,⟨⟨(R Z643 u5 5),Z3873,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1393,Z2207,(R u121 Z2935 121)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3305,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z812,Z4031,Z812,Z812⟩,(R u63 Z1569 63),Z2435⟩,⟨⟨Z286,Z3517,Z286,Z286⟩,⟨(R u92 Z1026 92),Z4165,(R u92 Z1026 92),(R u92 Z1026 92)⟩,(R Z1817 u97 97),Z2657⟩,⟨⟨Z516,Z3753,Z516,Z516⟩,Z1214,(R u101 Z2000 101),(R u63 Z2814 63)⟩,⟨⟨Z678,Z3900,Z678,Z678⟩,(R u92 Z1436 92),(R u44 Z2241 44),(R u57 Z2953 57)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3327,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z898,Z4058,Z898,Z898⟩,Z1606,Z2488⟩,⟨⟨(R Z347 u69 69),Z3575,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u21 Z1085 21),(R Z1868 u108 108),Z2676⟩,⟨⟨Z543,Z3789,Z543,Z543⟩,(R u57 Z1245 57),Z2043,(R Z2881 u64 64)⟩,⟨⟨Z721,Z3924,Z721,Z721⟩,(R u85 Z1488 85),(R u101 Z2316 101),(R (R (R Z3074 u28 28) u59 59) u64 64)⟩⟩,⟨⟨⟨Z151,Z3412,Z151,Z151⟩,⟨Z943,Z4106,Z943,Z943⟩,(R u92 Z1650 92),Z2589⟩,⟨⟨(R u1 Z408 1),Z3620,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1140 21),(R u37 Z1913 37),Z2692⟩,⟨⟨Z565,Z3829,Z565,Z565⟩,(R u92 Z1317 92),Z2061,Z2909⟩,⟨⟨Z771,Z3949,Z771,Z771⟩,Z1516,Z2358,Z3158⟩⟩⟩,⟨⟨⟨⟨Z35,(R u63 Z3225 63),Z35,Z35⟩,⟨Z793,Z3978,Z793,Z793⟩,Z1548,Z2409⟩,⟨⟨Z184,Z3489,Z184,Z184⟩,⟨Z990,Z4137,Z990,Z990⟩,(R Z1791 u33 33),Z2645⟩,⟨⟨Z486,Z3722,Z486,Z486⟩,Z1189,(R u37 Z1970 37),Z2794⟩,⟨⟨Z650,Z3877,Z650,Z650⟩,(R u92 Z1424 92),(R Z2218 u108 108),(R u121 Z2939 121)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3309,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z816,(R (R Z4039 u42 42) u106 106),Z816,Z816⟩,(R u63 Z1573 63),(R u44 Z2448 44)⟩,⟨⟨Z293,Z3524,Z293,Z293⟩,Z1038,(R u44 Z1829 44),Z2661⟩,⟨⟨Z522,Z3763,Z522,Z522⟩,Z1220,Z2022,(R Z2829 u53 53)⟩,⟨⟨Z690,(R (R Z3907 u42 42) u106 106),Z690,Z690⟩,(R u92 Z1440 92),(R u44 (R Z2245 u42 42) 44),(R u121 Z2976 121)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3337,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z904 u17 17),Z4067,(R Z904 u17 17),(R Z904 u17 17)⟩,(R (R Z1628 u28 28) u64 64),(R (R (R Z2537 u81 81) u97 97) u117 117)⟩,⟨⟨Z353,Z3589,Z353,Z353⟩,(R u85 Z1106 85),(R u37 Z1875 37),Z2680⟩,⟨⟨Z547,Z3797,Z547,Z547⟩,(R u121 Z1271 121),Z2047,Z2887⟩,⟨⟨Z728,Z3930,Z728,Z728⟩,Z1500,Z2325,(R Z3099 u108 108)⟩⟩,⟨⟨⟨Z158,Z3428,Z158,Z158⟩,⟨Z954,Z4112,Z954,Z954⟩,Z1724,Z2593⟩,⟨⟨(R u65 Z441 65),Z3641,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u21 Z1144 21),(R u101 Z1933 101),Z2753⟩,⟨⟨Z570,Z3835,Z570,Z570⟩,Z1331,(R u57 Z2083 57),(R u57 Z2916 57)⟩,⟨⟨Z775,Z3953,Z775,Z775⟩,Z1520,Z2370,(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R u63 (R Z3232 u59 59) 63) u64 64),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z799,Z4019,Z799,Z799⟩,Z1558,Z2417⟩,⟨⟨Z188,Z3501,Z188,Z188⟩,⟨Z1002,Z4144,Z1002,Z1002⟩,Z1800,Z2649⟩,⟨⟨Z497,Z3729,Z497,Z497⟩,Z1195,(R u101 Z1985 101),Z2799⟩,⟨⟨(R Z665 u69 69),Z3882,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u92 Z1428 92),Z2222,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3317,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z821,Z4046,Z821,Z821⟩,Z1584,Z2469⟩,⟨⟨Z308,Z3563,Z308,Z308⟩,(R u85 Z1062 85),Z1841,Z2665⟩,⟨⟨Z530,Z3775,Z530,Z530⟩,Z1226,Z2027,Z2851⟩,⟨⟨Z700,Z3911,Z700,Z700⟩,(R u92 Z1446 92),(R u37 Z2278 37),(R Z2998 u106 106)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3351,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z924,Z4071,Z924,Z924⟩,(R (R Z1632 u28 28) u64 64),Z2562⟩,⟨⟨Z379,Z3602,Z379,Z379⟩,(R u85 Z1110 85),(R u101 Z1895 101),Z2684⟩,⟨⟨Z554,Z3818,Z554,Z554⟩,(R Z1282 u81 81),Z2051,Z2894⟩,⟨⟨Z748,Z3936,Z748,Z748⟩,Z1506,Z2339,(R u57 Z3112 57)⟩⟩,⟨⟨⟨Z172,Z3437,Z172,Z172⟩,⟨(R Z962 u17 17),(R (R Z4117 u42 42) u106 106),(R Z962 u17 17),(R Z962 u17 17)⟩,Z1751,Z2613⟩,⟨⟨(R u65 Z449 65),Z3651,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u85 Z1157 85),(R u101 Z1937 101),Z2767⟩,⟨⟨(R u92 Z594 92),Z3859,(R u92 Z594 92),(R u92 Z594 92)⟩,(R (R Z1363 u28 28) u59 59),(R u121 Z2109 121),(R u57 Z2925 57)⟩,⟨⟨Z779,Z3959,Z779,Z779⟩,Z1530,(R Z2380 u106 106),Z3193⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3301,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z807,Z4025,Z807,Z807⟩,(R u63 Z1562 63),(R Z2431 u127 127)⟩,⟨⟨Z193,Z3510,Z193,Z193⟩,⟨(R Z1015 u28 28),Z4151,(R Z1015 u28 28),(R Z1015 u28 28)⟩,Z1810,Z2653⟩,⟨⟨(R Z510 u106 106),Z3742,(R Z510 u106 106),(R Z510 u106 106)⟩,Z1201,(R u101 Z1995 101),Z2806⟩,⟨⟨Z671,Z3886,Z671,Z671⟩,(R u92 Z1432 92),(R u44 Z2231 44),(R u57 Z2947 57)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3322,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z883,(R (R Z4054 u42 42) u106 106),Z883,Z883⟩,Z1596,(R Z2484 u108 108)⟩,⟨⟨Z331,Z3569,Z331,Z331⟩,(R u21 Z1078 21),Z1850,Z2672⟩,⟨⟨Z538,Z3783,Z538,Z538⟩,Z1230,Z2031,Z2859⟩,⟨⟨Z715,Z3918,Z715,Z715⟩,(R u85 Z1475 85),(R u101 Z2307 101),(R u121 Z3039 121)⟩⟩,⟨⟨⟨Z141,Z3385,Z141,Z141⟩,⟨(R Z930 u81 81),Z4077,(R Z930 u81 81),(R Z930 u81 81)⟩,(R u92 Z1643 92),Z2567⟩,⟨⟨Z403,Z3616,Z403,Z403⟩,(R u21 Z1130 21),(R u37 Z1907 37),Z2688⟩,⟨⟨Z558,Z3825,Z558,Z558⟩,(R Z1310 u28 28),Z2056,Z2904⟩,⟨⟨Z757,Z3943,Z757,Z757⟩,Z1512,Z2349,(R u121 Z3137 121)⟩⟩,⟨⟨⟨Z176,Z3446,Z176,Z176⟩,⟨Z979,Z4124,Z979,Z979⟩,(R (R Z1760 u97 97) u106 106),(R Z2619 u59 59)⟩,⟨⟨Z460,Z3665,Z460,Z460⟩,(R u85 Z1167 85),(R u101 Z1941 101),Z2771⟩,⟨⟨Z618,Z3863,Z618,Z618⟩,(R u92 Z1369 92),(R u44 Z2179 44),(R u121 Z2931 121)⟩,⟨⟨Z783,Z3966,Z783,Z783⟩,Z1539,(R u63 Z2390 63),Z3200⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
