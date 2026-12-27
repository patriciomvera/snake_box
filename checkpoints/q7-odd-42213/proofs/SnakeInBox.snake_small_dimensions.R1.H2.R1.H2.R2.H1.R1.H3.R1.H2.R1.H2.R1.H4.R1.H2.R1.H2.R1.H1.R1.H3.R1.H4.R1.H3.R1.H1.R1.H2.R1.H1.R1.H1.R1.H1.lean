import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2753261 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457383) (lf 57349) (lf 57349)) (lf 127005875314855) (lf 123709085556881) (lf 69826438291503)) (node (node (lf 927837190414786694) (lf 86871887822876) (lf 927837190414786694) (lf 927837190414786694)) (lf 62125695672361) (lf 136904298930389) (lf 8389566517)) (node (node (lf 47832447049751) (lf 2080894) (lf 47832447049751) (lf 47832447049751)) (lf 4094124083) (lf 69825364418591) (lf 1153061708313116862)) (node (lf 86441664369572614550765582) (lf 1459221259950268420) (lf 61029808136231) (lf 3227955))) (node (node (node (lf 11074117765) (lf 3424633) (lf 11074117765) (lf 11074117765)) (lf 1044931881915957412) (lf 1744981) (lf 62129856946257)) (node (node (lf 1812127763) (lf 100066161770526) (lf 1812127763) (lf 1812127763)) (lf 1466419) (lf 14967070931) (lf 140754200363224)) (node (node (lf 118209782210711) (lf 125359358771296) (lf 118209782210711) (lf 118209782210711)) (lf 68723570860061) (lf 122609976598687) (lf 3162371)) (node (lf 53328528793625) (lf 117661570228358) (lf 62129454243941) (lf 3178821))) (node (node (node (lf 13355835527) (lf 3408255) (lf 13355835527) (lf 13355835527)) (lf 12685025453) (lf 990910679573102740) (lf 141303419347121)) (node (node (lf 46732801155093) (lf 136350717116456) (lf 46732801155093) (lf 46732801155093)) (lf 93091568025196665124454420) (lf 105181121531399715726917660) (lf 1144052860663316666)) (node (node (lf 972861642219094152) (lf 138555109113976) (lf 972861642219094152) (lf 972861642219094152)) (lf 851282596235411612) (lf 141302345474257) (lf 3244301)) (node (lf 88521223381137) (lf 14832771277) (lf 136905372803241) (lf 3293521))) (node (node (node (lf 9887797121270329483268) (lf 136349106503696) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7449468943) (lf 999917878962077846) (lf 1007699)) (node (node (lf 117108257235077) (lf 117659958689846) (lf 117108257235077) (lf 117108257235077)) (lf 100617260679318) (lf 9298167940976811344076) (lf 1139548160517701820)) (node (lf 51129237069845) (lf 140200551833759) (lf 59930162274341) (lf 3359007)) (node (lf 125905424130181) (lf 14966972615) (lf 132507057823917) (lf 3211615)))) (node (node (node (node (lf 1204357) (lf 3211631) (lf 1204357) (lf 1204357)) (lf 819750800968704134) (lf 1728595) (lf 132507192058031)) (node (node (lf 44533509398541) (lf 1277980) (lf 44533509398541) (lf 44533509398541)) (lf 7583703081) (lf 1117015867454570708) (lf 8523817079)) (node (node (lf 100615582834835) (lf 126458065109076) (lf 100615582834835) (lf 100615582834835)) (lf 12819341499) (lf 140202833862875) (lf 141304359002337)) (node (lf 87421577519247) (lf 116561924366468) (lf 108203214782563847118569510) (lf 3506485))) (node (node (node (lf 13221798021) (lf 3539321) (lf 13221798021) (lf 13221798021)) (lf 163831125229612) (lf 102762974726248130400632900) (lf 62129856716849)) (node (node (lf 10403111059) (lf 123155906297886) (lf 10403111059) (lf 10403111059)) (lf 12282405043) (lf 53332555816989) (lf 140754200363224)) (node (node (lf 1253401) (lf 139653010145376) (lf 1253401) (lf 1253401)) (lf 8389107757) (lf 9371954918371161129118) (lf 3252619)) (node (lf 53328528777241) (lf 1794253) (lf 62129454243881) (lf 3211591))) (node (node (node (lf 7305658333200028598407) (lf 3539327) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15906218149) (lf 52232641372183) (lf 8892402629997261095088)) (node (node (lf 46732801122309) (lf 1474612) (lf 46732801122309) (lf 46732801122309)) (lf 103366241173652) (lf 123709890977949) (lf 14020088513050675347516)) (node (lf 32437673631771) (lf 4228309023) (lf 8302034753247350751392) (lf 3178773)) (node (lf 1008894837821505688) (lf 15906611405) (lf 1117024664621449384) (lf 3473749))) (node (node (node (lf 112710479126669) (lf 98966247473176) (lf 112710479126669) (lf 112710479126669)) (lf 11879702671) (lf 66526426882133) (lf 2056419)) (node (node (lf 117110136348821) (lf 131953610063926) (lf 117110136348821) (lf 117110136348821)) (lf 8120623157) (lf 69825498701915) (lf 14093884496544902529086)) (node (lf 103914386186381) (lf 516157) (lf 107598678076773038304034852) (lf 3211559)) (node (lf 125906229436549) (lf 16040714383) (lf 139104127590573) (lf 3473761)))) (node (node (node (node (lf 4630585349) (lf 3457393) (lf 4630585349) (lf 4630585349)) (lf 26940786663461) (lf 6107619411) (lf 140203773452495)) (node (node (lf 7674566190327676371080) (lf 125354795368476) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 132503030849705) (lf 6376104027) (lf 8523800663)) (node (node (lf 118208171548823) (lf 139652204838996) (lf 118208171548823) (lf 118208171548823)) (lf 12819325083) (lf 123710025162911) (lf 141304224751857)) (node (lf 8191210140627843104918) (lf 56630687883271) (lf 127008828350631) (lf 3391803))) (node (node (node (lf 2617368583) (lf 3391869) (lf 2617368583) (lf 2617368583)) (lf 12483674284) (lf 102762974726246480931749908) (lf 13577312605488510992464)) (node (node (lf 7748434236364146507923) (lf 136350046027806) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12282388627) (lf 68725987057749) (lf 8389615675)) (node (node (lf 119307280507029) (lf 139653278580836) (lf 119307280507029) (lf 119307280507029)) (lf 68723570745373) (lf 12986944728738600517712) (lf 3350935)) (node (lf 6509830169) (lf 6241787981) (lf 136904835916005) (lf 3162443))) (node (node (node (lf 92918464454791) (lf 98965710602256) (lf 92918464454791) (lf 92918464454791)) (lf 1433647) (lf 103367511405016791359471638) (lf 974965)) (node (node (lf 117108257235091) (lf 125356405981236) (lf 117108257235091) (lf 117108257235091)) (lf 1499191) (lf 139103322218709) (lf 14020088509751603462204)) (node (lf 10404369013426366930962) (lf 69823216705567) (lf 9445746396616225063072) (lf 3277079)) (node (lf 55528894341157) (lf 7449747535) (lf 62129722662957) (lf 3408215))) (node (node (node (lf 9961593105863934074886) (lf 117657945423896) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 16040452263) (lf 66526963769429) (lf 1859763)) (node (node (lf 1237015) (lf 1736788) (lf 1237015) (lf 1237015)) (lf 434217) (lf 53332690001951) (lf 141304358985919)) (node (lf 6936696433977169445004) (lf 516129) (lf 1062977070778040516) (lf 3162411)) (node (lf 56628003282983) (lf 62128917192781) (lf 1135037413527748780) (lf 3375461)))) (node (node (node (node (lf 9463472261) (lf 3424627) (lf 9463472261) (lf 9463472261)) (lf 128104447402149) (lf 14295916691) (lf 1144046262788145326)) (node (node (lf 7674638256168252833928) (lf 138548935098396) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030833297) (lf 8255135771) (lf 7986667575)) (node (node (lf 100615985488019) (lf 131955757547606) (lf 100615985488019) (lf 100615985488019)) (lf 4094124085) (lf 140202699612375) (lf 1157564759124410592)) (node (lf 1318945) (lf 118211393151111) (lf 1044962122311188646) (lf 3408193))) (node (node (node (lf 10134560903) (lf 3506557) (lf 10134560903) (lf 10134560903)) (lf 4094009381) (lf 990910679573217476) (lf 132507192107241)) (node (node (lf 46731190509587) (lf 100066832859176) (lf 46731190509587) (lf 46731190509587)) (lf 29140480991253) (lf 68725718556749) (lf 16980598971)) (node (node (lf 119307817394325) (lf 139653412798566) (lf 119307817394325) (lf 119307817394325)) (lf 103915996946589) (lf 12986944727638820388896) (lf 3383707)) (node (lf 123705863954589) (lf 7315497029) (lf 136904835915945) (lf 3293515))) (node (node (node (lf 92919001325701) (lf 117657408552976) (lf 92919001325701) (lf 92919001325701)) (lf 4228243495) (lf 122609976533143) (lf 974947)) (node (node (lf 86321931657349) (lf 138550545711156) (lf 86321931657349) (lf 86321931657349)) (lf 100617327796375) (lf 139103322218653) (lf 139104127525053)) (node (lf 120407194837147) (lf 140200551866551) (lf 15436906723) (lf 3277083)) (node (lf 95119098552453) (lf 7449731087) (lf 68726792429613) (lf 3539287))) (node (node (node (lf 96217938927759) (lf 131951596797976) (lf 96217938927759) (lf 96217938927759)) (lf 1450033) (lf 119311441764505) (lf 8121131109)) (node (node (lf 47832447000599) (lf 1884262) (lf 47832447000599) (lf 47832447000599)) (lf 991273) (lf 69825364451415) (lf 140203773386943)) (node (lf 1302559) (lf 1613893) (lf 1062977070777794724) (lf 3309867)) (node (lf 100617059377319) (lf 132506252353743) (lf 62129856897071) (lf 3506533))))) (node (node (node (node (node (lf 155655) (lf 3506535) (lf 155655) (lf 155655)) (lf 127004935774343) (lf 132506252353681) (lf 13503521126143398363182)) (node (node (lf 927837191354310790) (lf 92369446043676) (lf 927837191354310790) (lf 927837191354310790)) (lf 3288702993) (lf 123709622493337) (lf 7852564565)) (node (node (lf 47832446984199) (lf 117661971955796) (lf 47832446984199) (lf 47832446984199)) (lf 4228341811) (lf 105785658228184424664121374) (lf 1148555359906676926)) (node (lf 105014166282391) (lf 125908377247941) (lf 108203214782563847118798918) (lf 3309875))) (node (node (node (lf 13221601413) (lf 3449251) (lf 13221601413) (lf 13221601413)) (lf 1044928033423917192) (lf 48933972369477) (lf 62129856946225)) (node (node (lf 3422740499) (lf 1294366) (lf 3422740499) (lf 3422740499)) (lf 3959857203) (lf 1810525) (lf 17181909224)) (node (node (lf 118209782145159) (lf 126458870415456) (lf 118209782145159) (lf 118209782145159)) (lf 4094074925) (lf 140202699579551) (lf 3187075)) (node (lf 2214846481) (lf 126457663250566) (lf 66527500755045) (lf 3227973))) (node (node (node (lf 11208417415) (lf 3441023) (lf 11208417415) (lf 11208417415)) (lf 15906250925) (lf 1761367) (lf 141303419314385)) (node (node (lf 29139004465157) (lf 138549740404776) (lf 29139004465157) (lf 29139004465157)) (lf 103915996995749) (lf 105181121517887267174711324) (lf 2072701)) (node (node (lf 972865490711134344) (lf 139654620758136) (lf 972865490711134344) (lf 972865490711134344)) (lf 1135011022429847708) (lf 141302345474209) (lf 3244303)) (node (lf 123705863938201) (lf 14832738501) (lf 1117024664621465828) (lf 3375445))) (node (node (node (lf 86321394720901) (lf 85772107743256) (lf 86321394720901) (lf 86321394720901)) (lf 91277957943850287122137102) (lf 999917328870719638) (lf 1007667)) (node (node (lf 117110136316053) (lf 123157516910646) (lf 117110136316053) (lf 117110136316053)) (lf 104465886920854) (lf 9298167940976811278492) (lf 1153060608667254972)) (node (lf 33537319477269) (lf 140200551768223) (lf 107598678076773038304280644) (lf 3522847)) (node (lf 99517413499013) (lf 16040714439) (lf 139104396091597) (lf 3318163)))) (node (node (node (node (lf 1204359) (lf 3285391) (lf 1204359) (lf 1204359)) (lf 1035923583082487942) (lf 5839167571) (lf 140203907735759)) (node (node (lf 82209907429036952849072136) (lf 116558702215196) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 7583703057) (lf 1008925627905638552) (lf 8121147495)) (node (node (lf 118207768879251) (lf 131955623329876) (lf 118207768879251) (lf 118207768879251)) (lf 12685107379) (lf 123710025195679) (lf 141304358969585)) (node (lf 105014032031895) (lf 125358017388676) (lf 128108608643271) (lf 3522869))) (node (node (node (lf 7231862348606289805445) (lf 3187075) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1433773) (lf 102762089264516544363790356) (lf 62129722695729)) (node (node (lf 12013723795) (lf 125354929586206) (lf 12013723795) (lf 12013723795)) (lf 12550840499) (lf 68725718605909) (lf 2056315)) (node (node (lf 18143619768341) (lf 126459138850916) (lf 18143619768341) (lf 18143619768341)) (lf 8389107741) (lf 1843297) (lf 3260675)) (node (lf 2214830097) (lf 1794255) (lf 66528037642341) (lf 3227975))) (node (node (node (lf 9739988966106397196292) (lf 83572547584016) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 12684992653) (lf 103367511432038939215151174) (lf 9445818464107209818288)) (node (node (lf 83417800140907063963435012) (lf 116560312827956) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 99517749035156) (lf 139103053766869) (lf 14020088513050675216444)) (node (lf 50029859676187) (lf 8523341879) (lf 9445746397716005191840) (lf 3326229)) (node (lf 1008894837821505680) (lf 15906480269) (lf 1941613) (lf 3490133))) (node (node (node (lf 918828891648401540) (lf 100065759117336) (lf 918828891648401540) (lf 918828891648401540)) (lf 16040468655) (lf 48934106603545) (lf 2056403)) (node (node (lf 117110136283269) (lf 136351656640566) (lf 117110136283269) (lf 117110136283269)) (lf 450601) (lf 53332690034719) (lf 14093884496544902398014)) (node (lf 121508719730843) (lf 4228358193) (lf 130307766132901) (lf 3227943)) (node (lf 1026915284316102788) (lf 1712209) (lf 139104127393965) (lf 3490145)))) (node (node (node (node (lf 2483200005) (lf 3482023) (lf 2483200005) (lf 2483200005)) (lf 2751782949) (lf 5839151123) (lf 140203773452463)) (node (node (lf 7674638247921714299016) (lf 126454307012636) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132503030849681) (lf 6241869851) (lf 8523800631)) (node (node (lf 100615582834823) (lf 123159664394326) (lf 100615582834823) (lf 100615582834823)) (lf 16845889723) (lf 140202833862863) (lf 141304224751841)) (node (lf 8191210140627843104910) (lf 1468220762757849094) (lf 131407143297191) (lf 3522875))) (node (node (node (lf 2617434119) (lf 3416479) (lf 2617434119) (lf 2617434119)) (lf 1417261) (lf 102762974726248130400518164) (lf 13577312605488510992432)) (node (node (lf 1220629) (lf 138549069316126) (lf 1220629) (lf 1220629)) (lf 837769598330101906) (lf 53332555767837) (lf 8523833435)) (node (node (lf 88520954929289) (lf 131956831289446) (lf 88520954929289) (lf 88520954929289)) (lf 103916399665309) (lf 12986944728738600517664) (lf 3416479)) (node (lf 6509830161) (lf 7315529805) (lf 128108608659625) (lf 3195211))) (node (node (node (lf 92919001325703) (lf 100065222246416) (lf 92919001325703) (lf 92919001325703)) (lf 3288719399) (lf 103367511432038939215052822) (lf 1007733)) (node (node (lf 99516339626131) (lf 126455917625396) (lf 99516339626131) (lf 99516339626131)) (lf 30239992635415) (lf 123709890928797) (lf 139105067180221)) (node (lf 10404369013426501148690) (lf 69823216672815) (lf 1859683) (lf 3326231)) (node (lf 55528894275589) (lf 6375989319) (lf 68727060930637) (lf 3424599))) (node (node (node (lf 9961593105864873598982) (lf 123155503644696) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 12819226767) (lf 53332287332377) (lf 1728691)) (node (node (lf 47830433718291) (lf 1753174) (lf 47830433718291) (lf 47830433718291)) (lf 434201) (lf 69825498701903) (lf 141304358887615)) (node (lf 8117288054694580748428) (lf 499761) (lf 1062977070778040484) (lf 3195179)) (node (lf 56628540203047) (lf 62128917192721) (lf 1957999) (lf 3391845)))) (node (node (node (node (lf 10000343173) (lf 3252619) (lf 10000343173) (lf 10000343173)) (lf 128104447402121) (lf 14698602707) (lf 1144045712428351662)) (node (node (lf 1204243) (lf 139648446742556) (lf 1204243) (lf 1204243)) (lf 132503030800529) (lf 104576584825608357357961242) (lf 2039929)) (node (node (lf 118208171532435) (lf 136353804124246) (lf 118208171532435) (lf 118208171532435)) (lf 4094124061) (lf 122610245099679) (lf 1157564759124345056)) (node (lf 2214846493) (lf 127007486173319) (lf 1071984270166769830) (lf 3506497))) (node (node (node (lf 11208302727) (lf 3539325) (lf 11208302727) (lf 11208302727)) (lf 3020201997) (lf 990910679573217428) (lf 132507192107185)) (node (node (lf 46732801122323) (lf 1376296) (lf 46732801122323) (lf 46732801122323)) (lf 4094074901) (lf 51132995575837) (lf 17114816731)) (node (node (lf 119307280490633) (lf 136355548954736) (lf 119307280490633) (lf 119307280490633)) (lf 139100905971885) (lf 141302345490649) (lf 3211529)) (node (lf 88521357598865) (lf 5167947789) (lf 136905372803301) (lf 3342667))) (node (node (node (lf 92919001391241) (lf 123154966773776) (lf 92919001391241) (lf 92919001391241)) (lf 3154436111) (lf 999917878962176198) (lf 974931)) (node (node (lf 99516339658901) (lf 139650057355316) (lf 99516339658901) (lf 99516339658901)) (lf 105015642742935) (lf 139103053717709) (lf 1153060609606910172)) (node (lf 981886983818403986) (lf 140200551866527) (lf 1876069) (lf 3293467)) (node (lf 125905692598437) (lf 14027448519) (lf 13429788191944442740780) (lf 3391835))) (node (node (node (lf 113810124972175) (lf 136349643374616) (lf 113810124972175) (lf 113810124972175)) (lf 62125695688745) (lf 136904298930391) (lf 8121131093)) (node (node (lf 47830836371475) (lf 1966192) (lf 47830836371475) (lf 47830836371475)) (lf 991257) (lf 69825364451359) (lf 1153061709118554334)) (node (lf 52231030431771) (lf 55531042086981) (lf 1892455) (lf 3326251)) (node (lf 96218610196615) (lf 123709085573265) (lf 69826572574799) (lf 3359079))))) (node (node (node (node (node (lf 141838207991812) (lf 3539303) (lf 141838207991812) (lf 141838207991812)) (lf 127005875364007) (lf 1080987069898670284) (lf 140203907735783)) (node (node (lf 44531361898505) (lf 98966515908636) (lf 44531361898505) (lf 44531361898505)) (lf 7583703085) (lf 136903762026649) (lf 7852564533)) (node (node (lf 84022336846697872777953286) (lf 123159530176596) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 8254873627) (lf 105785658223678075989245982) (lf 141304359002361)) (node (lf 122606352326807) (lf 125907840311429) (lf 108203214782563847118798886) (lf 3391797))) (node (node (node (lf 11074183301) (lf 3473785) (lf 11074183301) (lf 11074183301)) (lf 1044931881915957384) (lf 48933972254741) (lf 62129856913489)) (node (node (lf 10134659219) (lf 116558836432926) (lf 10134659219) (lf 10134659219)) (lf 3959873587) (lf 53332555817045) (lf 17181909208)) (node (node (lf 7895918115861830975622) (lf 136354475212896) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 4094074909) (lf 140202699514015) (lf 3195139)) (node (lf 6509830175) (lf 181425459019852) (lf 57731273498665) (lf 3342661))) (node (node (node (lf 13355901063) (lf 3473791) (lf 13355901063) (lf 13355901063)) (lf 12684992677) (lf 52232775721031) (lf 9445818464107210014928)) (node (node (lf 46731190509573) (lf 139649252048936) (lf 46731190509573) (lf 46731190509573)) (lf 103915996881045) (lf 123709890978005) (lf 68726792364093)) (node (node (lf 972865490711117960) (lf 139654889193596) (lf 972865490711117960) (lf 972865490711117960)) (lf 1564735) (lf 141302345441441) (lf 3326223)) (node (lf 123705863905425) (lf 15906480325) (lf 1080992019110461608) (lf 3391829))) (node (node (node (lf 95117487743109) (lf 86871619387416) (lf 95117487743109) (lf 95117487743109)) (lf 11879702695) (lf 1777753) (lf 811091)) (node (node (lf 99516339626117) (lf 125356540198966) (lf 99516339626117) (lf 99516339626117)) (lf 855784546461073558) (lf 1826911) (lf 2089087)) (node (lf 85837127663781805736280084) (lf 860289795624386718) (lf 107598678076773038304280612) (lf 3178789)) (node (lf 125906229502117) (lf 13893165199) (lf 139104396091565) (lf 3375457)))) (node (node (node (node (lf 9798992004) (lf 3375473) (lf 9798992004) (lf 9798992004)) (lf 1035927981531652230) (lf 6107603027) (lf 140203907735727)) (node (node (lf 97316510998665) (lf 117658213859356) (lf 97316510998665) (lf 97316510998665)) (lf 91882494582086001678942224) (lf 1117012018962530456) (lf 8121147479)) (node (node (lf 87421443301511) (lf 136353669906516) (lf 87421443301511) (lf 87421443301511)) (lf 12685107355) (lf 123710025162959) (lf 141304358969569)) (node (lf 7010483411371519295630) (lf 1630279) (lf 131407277777063) (lf 3408183))) (node (node (node (lf 1105927) (lf 3219847) (lf 1105927) (lf 1105927)) (lf 1532077) (lf 102762974726248130400632852) (lf 62129722499121)) (node (node (lf 14161207443) (lf 126454441230366) (lf 14161207443) (lf 14161207443)) (lf 12148170899) (lf 51133398294557) (lf 8523849851)) (node (node (lf 84628054144109948558278664) (lf 136354743648356) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 68723570810925) (lf 53332690051153) (lf 3293443)) (node (lf 6509830173) (lf 14631420108) (lf 62129454227497) (lf 3293511))) (node (node (node (lf 9740061028098481635332) (lf 85771570872336) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 15906349229) (lf 103366625961301253300994070) (lf 9445818464106941382832)) (node (node (lf 86321931657363) (lf 117659824472116) (lf 86321931657363) (lf 86321931657363)) (lf 846776247694688404) (lf 121510733455517) (lf 14020088513050138345532)) (node (lf 32437673615379) (lf 8523341871) (lf 9445746397716005126304) (lf 3211543)) (node (lf 1351717) (lf 5436465223) (lf 68727060930661) (lf 3539285))) (node (node (node (lf 918828892453707908) (lf 1245208) (lf 918828892453707908) (lf 918828892453707908)) (lf 12819226791) (lf 66526963769431) (lf 2056371)) (node (node (lf 6641530511650192507012) (lf 138550679928886) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 450585) (lf 53332690001999) (lf 14093884496544365527102)) (node (lf 121508719763613) (lf 4228358177) (lf 128108474179749) (lf 3326247)) (node (lf 1026919682631049348) (lf 62128917192783) (lf 1080994217999302828) (lf 3514795)))) (node (node (node (node (lf 4630683653) (lf 3359091) (lf 4630683653) (lf 4630683653)) (lf 89464347790445215167578120) (lf 14430150867) (lf 131407143362735)) (node (node (lf 7674638256168252850316) (lf 131951865233436) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 97318390276241) (lf 8255168603) (lf 7986798679)) (node (node (lf 118207768879239) (lf 125358687682646) (lf 118207768879239) (lf 118207768879239)) (lf 9224227824150620029082) (lf 123710025097375) (lf 141304224686305)) (node (lf 8191210140627843072142) (lf 1468229558850871302) (lf 1071984270166999238) (lf 3350935))) (node (node (node (lf 4764917767) (lf 3441021) (lf 4764917767) (lf 4764917767)) (lf 3288703013) (lf 117112149942421) (lf 13577312605488242360368)) (node (node (lf 46730922074131) (lf 139648580960286) (lf 46730922074131) (lf 46730922074131)) (lf 1482805) (lf 68725987057741) (lf 8523833403)) (node (node (lf 119307817394327) (lf 136354877866086) (lf 119307817394327) (lf 119307817394327)) (lf 139100906021045) (lf 12986944728738600452128) (lf 3449251)) (node (lf 88521357631641) (lf 5436448781) (lf 136905372803303) (lf 3244363))) (node (node (node (lf 84122371432581) (lf 1179664) (lf 84122371432581) (lf 84122371432581)) (lf 3288719375) (lf 122610110881943) (lf 958547)) (node (node (lf 117108525670547) (lf 131953475846196) (lf 117108525670547) (lf 117108525670547)) (lf 34638307581975) (lf 139103322218701) (lf 141304224653501)) (node (lf 87421711769747) (lf 69823216672799) (lf 6913040483) (lf 3522841)) (node (lf 10773132750418941878276) (lf 7449731143) (lf 68727060930605) (lf 3473751))) (node (node (node (lf 87420906365063) (lf 125354526933016) (lf 87420906365063) (lf 87420906365063)) (lf 16040583343) (lf 123709622509781) (lf 137454121795762)) (node (node (lf 47830836387863) (lf 1835104) (lf 47830836387863) (lf 47830836387863)) (lf 991285) (lf 53332689936415) (lf 141304358756543)) (node (lf 8117414157133615939732) (lf 499745) (lf 1044961022799544484) (lf 3244331)) (node (lf 56628540137479) (lf 12396644407632502292496) (lf 69826572574823) (lf 3424613)))) (node (node (node (node (lf 11074084997) (lf 3375481) (lf 11074084997) (lf 11074084997)) (lf 128104447385737) (lf 14430134419) (lf 1974385)) (node (node (lf 1543675923) (lf 92369580261406) (lf 1543675923) (lf 1543675923)) (lf 1080961229026328744) (lf 14967087323) (lf 13872496543863466164312)) (node (node (lf 118209782145171) (lf 138552827412566) (lf 118209782145171) (lf 118209782145171)) (lf 8389107771) (lf 140202699612319) (lf 1157564758855909600)) (node (lf 53328528793629) (lf 127008023044231) (lf 1071983720075411622) (lf 3522881))) (node (node (node (lf 13355786375) (lf 3359103) (lf 13355786375) (lf 13355786375)) (lf 7315365933) (lf 972894631594852500) (lf 141303419363505)) (node (node (lf 46731190542357) (lf 117659019165736) (lf 46731190542357) (lf 46731190542357)) (lf 3557072917) (lf 68725718556701) (lf 17114816699)) (node (node (lf 720660063086346376) (lf 138554572243056) (lf 720660063086346376) (lf 720660063086346376)) (lf 139100905971869) (lf 141302345490593) (lf 3227913)) (node (lf 123705863954585) (lf 7315628109) (lf 132506789388457) (lf 3178833))) (node (node (node (lf 684626317392527492) (lf 126453501706256) (lf 684626317392527492) (lf 684626317392527492)) (lf 7449468967) (lf 999917878962176150) (lf 974899)) (node (node (lf 117108525703317) (lf 1490998) (lf 117108525703317) (lf 117108525703317)) (lf 104465887019174) (lf 139103053717661) (lf 1153060609606910140)) (node (lf 981886983952621714) (lf 105015642808479) (lf 59930162520133) (lf 3326235)) (node (lf 99517145063557) (lf 14966989007) (lf 139104396091621) (lf 3178845))) (node (node (node (lf 113810124955783) (lf 138548666662936) (lf 113810124955783) (lf 113810124955783)) (lf 3288719377) (lf 123709622509721) (lf 8389566565)) (node (node (lf 47832446984211) (lf 2031736) (lf 47832446984211) (lf 47832446984211)) (lf 1531963) (lf 69825364418639) (lf 1153061709118554302)) (node (lf 86441664369572614550798358) (lf 55531042021381) (lf 61029942616103) (lf 3457327)) (node (lf 127005338443943) (lf 132505178595473) (lf 69826572574767) (lf 3408231))))) (node (node (node (node (node (lf 1106053) (lf 3309933) (lf 1106053) (lf 1106053)) (lf 127005875298439) (lf 1080978823360118928) (lf 132507192058063)) (node (node (lf 44533509398543) (lf 100066027552796) (lf 44533509398543) (lf 44533509398543)) (lf 3288670225) (lf 136904298930329) (lf 7852433461)) (node (node (lf 87421443301523) (lf 125358553464916) (lf 87421443301523) (lf 87421443301523)) (lf 94905178124558541550665754) (lf 123710025195735) (lf 141304359002353)) (node (lf 122608365609119) (lf 125908377182341) (lf 108203214755541699262988326) (lf 3473717))) (node (node (node (lf 13221666949) (lf 3506553) (lf 13221666949) (lf 13221666949)) (lf 1044931881915941000) (lf 51132995510293) (lf 62129856913457)) (node (node (lf 14161191059) (lf 117658348077086) (lf 14161191059) (lf 14161191059)) (lf 11289668611578937106450) (lf 68725987057755) (lf 16712007896)) (node (node (lf 7896026205551422750854) (lf 138553498501216) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 8389107765) (lf 8265145767599913156766) (lf 3227907)) (node (lf 2214830105) (lf 1695949) (lf 66528037642343) (lf 3162439))) (node (node (node (lf 13356032135) (lf 3506559) (lf 13356032135) (lf 13356032135)) (lf 11611185293) (lf 48934106488855) (lf 9445818464107210014896)) (node (node (lf 46732801187861) (lf 100067638165556) (lf 46732801187861) (lf 46732801187861)) (lf 103366241173668) (lf 139103322218715) (lf 14020088513050675347548)) (node (lf 17044376608787) (lf 8523341883) (lf 9445746397716005191888) (lf 3522833)) (node (lf 725166411895472272) (lf 13758931085) (lf 1117020816129425576) (lf 3424597))) (node (node (node (lf 95118293082253) (lf 92369177608216) (lf 95118293082253) (lf 95118293082253)) (lf 12819243183) (lf 53332287348821) (lf 111830139851395718072385586)) (node (node (lf 117108525670533) (lf 126456051843126) (lf 117108525670533) (lf 117108525670533)) (lf 450613) (lf 53332690034775) (lf 14093884496544902529118)) (node (lf 85837127663781805736230924) (lf 1144019321196232862) (lf 107598678058756990325784612) (lf 3227941)) (node (lf 125905692565637) (lf 16040845519) (lf 139104127590605) (lf 3408225)))) (node (node (node (node (lf 1089541) (lf 3408241) (lf 1089541) (lf 1089541)) (lf 1384489) (lf 5704933395) (lf 132507191861423)) (node (node (lf 6493974569610265067656) (lf 123155772080156) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 97318524493969) (lf 1117015867454570648) (lf 8523800679)) (node (node (lf 100615985504407) (lf 138552693194836) (lf 100615985504407) (lf 100615985504407)) (lf 16845873339) (lf 140202833862871) (lf 141304358904033)) (node (lf 8191075032088930599054) (lf 56630687948871) (lf 128108608413863) (lf 3522871))) (node (node (node (lf 1543626759) (lf 3375485) (lf 1543626759) (lf 1543626759)) (lf 1532079) (lf 102762974708232082422267924) (lf 62129454063665)) (node (node (lf 14161240211) (lf 131951999451166) (lf 14161240211) (lf 14161240211)) (lf 12550856883) (lf 53332555767885) (lf 8389615707)) (node (node (lf 88520954929301) (lf 138553766936676) (lf 88520954929301) (lf 88520954929301)) (lf 68723570810909) (lf 53332287299617) (lf 3326211)) (node (lf 2214797329) (lf 5436448837) (lf 66527500738601) (lf 3342663))) (node (node (node (lf 84122371432583) (lf 86871082516496) (lf 84122371432583) (lf 84122371432583)) (lf 15906218125) (lf 103367511432038939215151126) (lf 9445818463007429755056)) (node (node (lf 99516071190675) (lf 123157382692916) (lf 99516071190675) (lf 99516071190675)) (lf 103366241058964) (lf 123709890928845) (lf 114852565098911132447113276)) (node (lf 10404368998033204142098) (lf 8523341855) (lf 9445746397715736690848) (lf 3227927)) (node (lf 55528088969221) (lf 6376005711) (lf 62129722662989) (lf 3359063))) (node (node (node (lf 1171471) (lf 116558433779736) (lf 1171471) (lf 1171471)) (lf 11745419407) (lf 53332287348761) (lf 1859795)) (node (node (lf 7822122132367603810436) (lf 139650191573046) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 991287) (lf 69825498701911) (lf 14093884494345342271550)) (node (lf 121508719730829) (lf 516145) (lf 130307497435301) (lf 3375401)) (node (lf 1368103) (lf 53331750412305) (lf 1135039063399170220) (lf 3539297)))) (node (node (node (node (lf 4630814725) (lf 3391859) (lf 4630814725) (lf 4630814725)) (lf 92919941079177) (lf 14698586323) (lf 1080995317645164718)) (node (node (lf 7674638256168252850312) (lf 136349911810076) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132503030833321) (lf 6376087579) (lf 7986798647)) (node (node (lf 118209782161559) (lf 126458199326806) (lf 118209782161559) (lf 118209782161559)) (lf 1548349) (lf 140202833862815) (lf 141303956250849)) (node (lf 8191210140077751713934) (lf 127008023109831) (lf 1071984270166999206) (lf 3375425))) (node (node (node (lf 4765048839) (lf 3473789) (lf 4765048839) (lf 4765048839)) (lf 7315267629) (lf 121510599237781) (lf 13577312604388730732592)) (node (node (lf 29139004465171) (lf 98967321215016) (lf 29139004465171) (lf 29139004465171)) (lf 33538661834773) (lf 68725987057693) (lf 17114833147)) (node (node (lf 119307280507017) (lf 138553901154406) (lf 119307280507017) (lf 119307280507017)) (lf 139100906021021) (lf 12986944728738332016672) (lf 3547567)) (node (lf 88521357631633) (lf 6241755205) (lf 132506789404841) (lf 3260747))) (node (node (node (lf 92918464454789) (lf 116557896908816) (lf 92918464454789) (lf 92918464454789)) (lf 7449485359) (lf 119311441649815) (lf 1007735)) (node (node (lf 117110136283283) (lf 136351522422836) (lf 117110136283283) (lf 117110136283283)) (lf 93696104730988573316399126) (lf 123709890863261) (lf 141304224522429)) (node (lf 102815008792731) (lf 105015911309471) (lf 15504023779) (lf 3244315)) (node (lf 99517413531813) (lf 7449862223) (lf 68726792429645) (lf 3490135))) (node (node (node (lf 113809185431687) (lf 126454038577176) (lf 113809185431687) (lf 113809185431687)) (lf 16040452239) (lf 136903762043093) (lf 8389599349)) (node (node (lf 47830433718279) (lf 1867876) (lf 47830433718279) (lf 47830433718279)) (lf 335897) (lf 69825498701855) (lf 140204578824383)) (node (lf 8117414157133615890572) (lf 1441185969645944864) (lf 1062975421309026468) (lf 3260715)) (node (lf 10846928735012546469894) (lf 12396716465226540220432) (lf 62129856897103) (lf 3457381)))) (node (node (node (node (lf 13221568645) (lf 3408249) (lf 13221568645) (lf 13221568645)) (lf 792726454291169416) (lf 981902380739747986) (lf 62129856946281)) (node (node (lf 3422724115) (lf 98966650126366) (lf 3422724115) (lf 3422724115)) (lf 1080961229026328720) (lf 14832853147) (lf 141303956185305)) (node (node (lf 100615985488007) (lf 139652339056726) (lf 100615985488007) (lf 100615985488007)) (lf 68723570860085) (lf 140202699579599) (lf 1157563659344281824)) (node (lf 2214846489) (lf 126458200178887) (lf 1908841) (lf 3547567))) (node (node (node (lf 11208351879) (lf 3383707) (lf 11208351879) (lf 11208351879)) (lf 11879686309) (lf 990909030104334484) (lf 141303419347177)) (node (node (lf 46730922074117) (lf 123156577386536) (lf 46730922074117) (lf 46730922074117)) (lf 33538661720085) (lf 68725718491165) (lf 16846119099)) (node (node (lf 972865490711134356) (lf 139654083887216) (lf 972865490711134356) (lf 972865490711134356)) (lf 139100905906333) (lf 141302345474265) (lf 3178765)) (node (lf 123705863954577) (lf 14027432133) (lf 136904835899561) (lf 3211601))) (node (node (node (lf 24740957921293) (lf 131951059927056) (lf 24740957921293) (lf 24740957921293)) (lf 7449600047) (lf 972895731106496662) (lf 1007715)) (node (node (lf 99516071190661) (lf 116560447045686) (lf 99516071190661) (lf 99516071190661)) (lf 104465887019158) (lf 139103053652125) (lf 1153060609606779068)) (node (lf 1286173) (lf 140200551833775) (lf 59930430971973) (lf 3522845)) (node (lf 125906229469349) (lf 16040730831) (lf 132507057823949) (lf 3277149))) (node (node (node (lf 113811198828687) (lf 139648178307096) (lf 113811198828687) (lf 113811198828687)) (lf 7583703087) (lf 136903762043033) (lf 8389566549)) (node (node (lf 47830836371463) (lf 2064508) (lf 47830836371463) (lf 47830836371463)) (lf 4228358203) (lf 52232641437727) (lf 1153061709118423230)) (node (lf 86441664369572614550798350) (lf 1459212463857246212) (lf 57731273252903) (lf 3211569)) (node (lf 100616656707719) (lf 132506252353741) (lf 69826438291535) (lf 3424615))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x251e1c784ed0895 0x2526481846d1209 0x252423884691225 0x252e02a800c9293) (w 0xce4167494d809e 0xb7a4a7c0e503c6 0x77416749518552 0x1ab4375495381ca)) (q (w 0xd56349835512ab 0x5c24abc40b089d 0x1baa4acc245048e 0x1fca4adc65b0cc2) (w 0x257e407895d9066 0x1136229865b0899 0x1f3a229c51f08b5 0x13dc1aa465b907e))) (q (q (w 0x258e419883092c3 0x14cc36389658fce 0x25a62eb84b512cf 0x165a4b5c2770101) (w 0x17d4374496d8ce2 0x1b403b809292df 0x19ac37d4077875a 0x5dc186815c92e3)) (q (w 0x1adc36d497382e6 0x25de088845c92eb 0x33c4bcc0df0019 0x25f641f883c92f7) (w 0x2606375897f905e 0x1ab434885010d96 0x55406981709307 0x41c086800c930b)))) (q (q (q (w 0x26264b1880e930f 0x25d24c5c6310d8e 0x6f40a1498d8e0a 0x26462aa8582931f) (w 0x23f44c9c48511e1 0x23d24cbc86d132b 0x21b44ccc8fd090e 0x20f441f881c9337)) (q (w 0x267e071843a933b 0x26863e7883f0f85 0x1eca4d1c8330f31 0x1adc36f49a5905a) (w 0x26a641f87e4934f 0x205433349ab907a 0x11b429b48158e72 0x1adc19d86de935b))) (q (q (w 0x204c3ea49af8e12 0xd8417149b19002 0x26d638586a49367 0x1f124dbc36105bd) (w 0x26ee3f389b99066 0x1f3a4dec9b710fd 0x26fe22589a99352 0x1faa4e0c2010b31)) (q (w 0x14dc3cd89c38fda 0x270c29a49c586ee 0xc140a949c7908e 0x26f443541538932) (w 0x126641187c6860b 0x1b724dec6610dcd 0x75c11849c98d6e 0x27361a586ea9397))))) (q (q (q (q (w 0x269a4e7c83f0f2d 0x168c49049d18e12 0x275641f882e93a7 0x222a3a6c74d0209) (w 0x4f24ebc88501c6 0x6d40c749d9836a 0x27761e586e093b7 0x23c44efc0e31191)) (q (w 0x278e41f880c93c3 0x38c48649e58ff6 0x19b436e49e791ae 0x1de43f187b893d3) (w 0xb824f5c229074a 0xab416449ed83fe 0x324f8c0d713df 0x75c16749f381ae))) (q (q (w 0x10ac32a843293eb 0x8a4398877a8857 0x1dee20a843a8867 0x1224fbc1ff05c5) (w 0xcf436f49f983fe 0x25de291897693f7 0x232a3a7c81b0e9d 0x275e4eb80db01ba)) (q (w 0xb224fec4dd0875 0x1cc43a949ff8552 0x280611f82308ea7 0x23ca3c2c8330f09) (w 0x1f22501c8fd08fe 0x166a502c7f71026 0xcf41644a078402 0x282e0fc82e29413)))) (q (q (q (w 0x20f2506c3590461 0x1fb43e549cf939e 0x283e38286a28f97 0x28460e181b51151) (w 0x207a509c8231041 0x14442304a159372 0x286641f87fa942f 0xb8250dc6b30dd5)) (q (w 0x1de41144a1d8ce6 0x20f64f1883c8ef3 0x13644fd49e38dd2 0x288650a869c943f) (w 0xddc34789cf12dd 0x454085800c9447 0x289e25b8166944b 0x32504c2a91411))) (q (q (w 0x28ae0898a298212 0x208c41a4a2d91de 0x27ce07589f2945f 0x28c62f886490e35) (w 0x1ab4349897f1399 0x28d64bf86c89467 0x28de06c80cd0019 0x5124d1c9a31061)) (q (w 0xf142f74a3981b2 0x28f623286a69477 0x1afc33a4a3f8b1e 0x29060d288648d7f) (w 0x210c521c8230fa5 0x291e35b86fa948b 0x1dd4524c81b0e4d 0x9242f74a4b800a)))))) (q (q (q (q (q (w 0x89a526c5710aea 0x293e2f782430492 0x10fa528c33b0461 0xb2c16786730dae) (w 0x294619a8a5094a7 0x29243da4a558592 0xb7a524c3a5000a 0x1bc615886750de2)) (q (w 0x14e452bc9650d95 0x296e4e582ca94b3 0x159252ec81b0f69 0xaa41654a5f8cbe) (w 0x1a44277844a94c3 0x29960d9853894c7 0x110c533c48b0d4d 0x179e2f3857294d3))) (q (q (w 0x21aa535c3170591 0xcfc1184a6d85ce 0x26ac3754337866e 0xd3c27b853714df) (w 0x1cbe398872e94e3 0xe9439f882b0f61 0x90c3208a3a8e63 0x77c2b982270aea)) (q (w 0x10a433285628e7f 0x1fce39987c50fe6 0xb241ab82450461 0x29ce15489510596) (w 0x39453ac0d30019 0x29e6157867494ef 0x1f5a53dc65b105d 0x34c4f747d78fda)))) (q (q (q (w 0x29f60698a0893df 0x282253fc2af0461 0xdb44aa4a8181ca 0x20bc42185330d96) (w 0x1f4c39c87350fca 0x102c348844b0f9e 0xdb6258867f0d5a 0x10b23e9c6ad0d8d)) (q (w 0x2a0e34384b3018e 0x14e2542c58f0d45 0x26fc2994a8792ca 0x2a264dd8532937f) (w 0x2a2e20586990895 0x17342b8832711a1 0x2a3636386cb0b96 0x14ca547c40b0859))) (q (q (w 0x90c3224a5794ae 0x26a42994a918c9a 0x2a5635e82309527 0x1d5254bc9a30d91) (w 0xfcc29b47558e6e 0x2a6e05e88849533 0x2a763f383eb0a71 0x10b254fc4991069)) (q (w 0x12550c6cb0cc2 0x10b2393c7290e4e 0x1b2a394c7350f8e 0x13bc1b64735864e) (w 0x23dc2e688fa86db 0x1afe20d86be9547 0xb7a552c3b90d8d 0x2aa61028aa794fe))))) (q (q (q (q (w 0x2374555c2011175 0x2abe17b82ed155b 0x10aa558c2ed11b9 0xaa41634ab38166) (w 0x1e3e39b878e956b 0x8c255bc2ad0019 0x2abc4364ab983fa 0x1cde39b878a955f)) (q (w 0x1b1a3c5ca4b0451 0x79455a4a4b8b96 0x2af61e283889577 0x21b255fc2f71175) (w 0x1dd41144ac185e6 0x2b0e54f842c8eeb 0x8044774ac58d8e 0x2b1e17b82ed118a))) (q (q (w 0xe92564c65f0ac5 0xccc11847b58f6a 0x77455b43338672 0x1b42565c2cf0592) (w 0xc3c52d49a39346 0x19843654a5b8cda 0x1f144188429159b 0x204c4084acf8e66)) (q (w 0x18dc568c7e91023 0x7341674ad38a72 0x1c14385893c95ab 0x2514388893e95af) (w 0x2f44444ad995ae 0x2b7601282c895b7 0x21b256fc2450591 0x1c443514ae1957e)))) (q (q (q (w 0x2a6e0608a9a95c7 0x15ca572c3f310a9 0x198c3754ae78bd2 0x1c8c39080048cc7) (w 0xb240128a748e43 0x1c8e1548333156a 0x1bc253ac0ad0ce9 0x9400680a7014a)) (q (w 0x1bc61548ab50592 0x195c546c3791519 0x1f14418844b0852 0x1f9c39c87330f9e) (w 0x12c433f85330fca 0x2a3421447338816 0x1ce633f87c51062 0x22f2391c2050e45))) (q (q (w 0x2a4c53147c585ee 0x1adc37e4a8d89de 0x2ba62058a629527 0x2b2a575c2ed10d9) (w 0x2952576c1fd14a2 0x21b252ac2090552 0x10640064aef85ee 0xe1e1c3857495e3)) (q (w 0x2bce00681e91461 0x3257ac4770d4d 0x1c0c5794af78052 0xb24167866d055a) (w 0xc9c3644af38d46 0xd843814af98d02 0x2bf6033809495f7 0x2bfe20c82b10ce9))))))) (q (q (q (q (q (q (w 0x22ea580c35b0e05 0x2c1646e8b0385d6 0x22f645e82eb11c1 0x2bb452a82051609) (w 0x2abc02388c912f6 0xbc445d4aed91fe 0x2c2623f86a6960f 0x2a32585c0550121)) (q (w 0x2c3648088a3034a 0x2c3e5768201160d 0x2c22588c4850d4d 0x2372589caaf0b1e) (w 0x2c3c5768b1585ce 0x2c3e17388ee95db 0x50a58bc2e711d9 0xd3c3754b198376))) (q (q (w 0x2c762e686c69637 0xe8258fc3e10741 0x1172590c3e108fe 0x116458f4b23882a) (w 0x2c7e50186a688b3 0x14141d289a50fc1 0x269634d8b1e8a0b 0x2c2a58fc26f011d)) (q (w 0xd643814b2580c6 0x2c9e11786bd0412 0x32580c6bd1601 0x4f40aa8b2980b2) (w 0x20613780809657 0x344c38155031d 0xf841ed83e5164a 0xbc45564b2d8742)))) (q (q (q (w 0xa2c1bb4aad85ce 0x28de51b8b2a965f 0x2cae02383e50741 0x20cc38186ab0e71) (w 0x14e439987e709ca 0x102c25883f30366 0x22dc17588c68e73 0x2cc655681fd040a)) (q (w 0x227c4428b2d10a1 0x6640d281ad0366 0x11c5964b33808e 0x64c083815a965b) (w 0xf841f28b01032a 0x11c59683a10756 0x2cd641c8b1c965b 0x2142596c1bb1659))) (q (q (w 0xdb446d8b2d0e72 0x2ccc39984f1113e 0x23341c68b111196 0x276c0da8a368e73) (w 0x114419580f1110a 0x20fc3cd87cf06ee 0x14e43f587e50fda 0x23a3e7c28b07e6)) (q (w 0xa5402d8227048e 0x1a643e788510376 0x8c446382091656 0x1ce4580834506c2) (w 0x1ccc27284f1113e 0x1c2c46a8b311666 0x11c1c6836d11b6 0x12c451f85930b22))))) (q (q (q (q (w 0x2c44465840b15da 0x2c4c466858f155e 0x9141a14733955a 0x29843788b270e73) (w 0x164402387230402 0xab459446f18b26 0x1f3e16582270e47 0x2abc3f5cb1111e1)) (q (w 0x9b457947ed8b1e 0x3410481e304ca 0xb3c16482ad0552 0x102c45e48519596) (w 0xde441187c70852 0x17c43688575106a 0x1c0c38d86490b96 0xc5c361866d0586))) (q (q (w 0x6d445142c38cfe 0x114427880f1027a 0x102c46e86991516 0x20c441987d11406) (w 0x19d400e86ab0d96 0x2c4434d800d083e 0xb2c33f84b10d4e 0x12c458647c792f6)) (q (w 0x23844b088a6917b 0x65c42088bd123e 0x102405780ad1066 0x1b0436886751062) (w 0x29342b8870b0b96 0x1f1c004838903d6 0x8141a182c30596 0x8bc132826d03fa)))) (q (q (q (w 0x28fc2c8838d0456 0xc5c1f283ab1622 0x21443f6867f0962 0xe841d383e107b6) (w 0x1ccc557897b1626 0x163c2c9852b0d86 0x107a057caed008e 0x19d455482c3815a)) (q (w 0x914118830f0612 0x16462c882a914c2 0x1c2c4d2836d1201 0x91412087ce8f8f) (w 0x1c6c38183090462 0x16441048a5b0f8e 0xf6c42887ed015e 0xe841d383ab07c2))) (q (q (w 0x2c4c588873312f6 0x164c2c78047071a 0x1b0c5578a3f0a56 0x18ca057ca8515da) (w 0x2732104c6e7107a 0x91634884ef0d5a 0x1a9a2c8c4870d51 0x2b1c43f8733890e)) (q (w 0x1f1e057858f1252 0x1f3e3688a9f0851 0xbb443989990d4d 0x163c34d820111c6) (w 0x2a143e3870d015e 0x1a9c59086f08fdb 0x21cc46788e312f6 0x22fc17b82f105d6)))))) (q (q (q (q (q (w 0x1c142c780470fda 0x2a143e3870d015e 0x1bc620a843c8b1f 0xb7a3e3c5011635) (w 0x9bc04147ed821e 0x20c61cb848a8107 0x221a428c9e30c65 0x11ec35248bd817a)) (q (w 0x19b411f82c69197 0x64a46ac2430dba 0x17d4373407f80fe 0x278e25e842c92c3) (w 0x28de0a4814b13d5 0x210a51fc83d0c69 0x12043524a4d9046 0x16d438b86a2950b))) (q (q (w 0x8ac11683669517 0x16c42ab8598955b 0x240038124955f 0x2b2e51787f4958f) (w 0x2ad2576c50d08b5 0x3256ec2a915ba 0x26842164af3823a 0x27543fd49a192ae)) (q (w 0x15542e685850d92 0x12f456186ca8ff7 0x2b0e33f86ad13ab 0x2b0a3fdc67d0ff5) (w 0x7ac1634b0d817a 0xb82589c22d0556 0x186258dc045008e 0x18044f54b2187c6)))) (q (q (q (w 0x19942c34b278bfe 0x2cb62ab85969657 0x1fea598c03b0285 0xb2a599c6ad0bea) (w 0x2cde06f8145003a 0x18ca59cc50106a9 0x197c2c1495f92be 0x10c454f86ce9677)) (q (w 0x19f41bd85d7167b 0x1fd641187f4967f 0x592502ca050ac5 0x29343ff4b418296) (w 0x20064098800949b 0x14361fc850d0a9d 0xb7c13281130415 0x17343644b4385ba))) (q (q (w 0x17cc1c6859c968b 0x251428088b2968f 0x204c3fb4b49923a 0x50c00d813e8fef) (w 0xb2418487389697 0x36c16747398596 0x4fc067894c969b 0xb220e2c1c50286)) (q (w 0x2cc36f894d8cda 0x2d3e214842f0946 0x20825a8c20505b9 0x1ab434e86cb145e) (w 0x2cac22848218cee 0x2cae32d881c945f 0x10ec22080ad15ed 0x26764ce869c96a7))))) (q (q (q (q (w 0x2d5634e8b2b089d 0xc525abc4690816 0x29144ab4b5982ae 0x1a244ce895496b7) (w 0x2d7e23a8b2296bb 0x29c5b0cb1b0019 0xb3a5b1c45d08c2 0x25425b2c01b003a)) (q (w 0x28542164b67814a 0x177436e4a158d3a 0x2424205891696d3 0x28061338a0096d7) (w 0x4042808b5b1671 0x1a345ab4b398d32 0x2d6e071843c96af 0xb1a5b6ca9f0d8d))) (q (q (w 0x19c41654b6f8ce2 0x2dce20a8b5a96e3 0xb82397c72f0009 0x1a443e34b75840e) (w 0x2de6184836696ef 0x28324c1c34f1305 0x8bc1a14a0d86be 0x2df60f482ca96f7)) (q (w 0x28aa2a7c3eb0a9d 0x9c416e4b7f966e 0x1adc1af86fd1703 0x254413682e09707) (w 0x273c3774b858552 0x8c24e7c5f506ee 0x16125c3c6b9170a 0x2e145bc4b898aaa)))) (q (q (q (w 0x28844f14b8b92a2 0x288633d840b08d2 0x23f256fcadf0595 0x1c0934b8d85f2) (w 0xa244e74b8f8012 0x14041a789ce9723 0x2e563528b8c9727 0x2cdc165854316a5)) (q (w 0x7bc1a282e28a87 0x6f45c582c896a7 0x50a5cbc2a9027e 0x25ec5b1803b0a7a) (w 0xc5c56a453d81be 0x28863468a2095ab 0x28322a1c97b0a85 0xb825b1c95115be))) (q (q (w 0x14f608b82a90a7a 0xa1e144828710bd 0x19fc5ccc9831145 0x2e6c25e88889737) (w 0x7ac2a188ff11e2 0xc2416e820b0b62 0x83c0e18343045e 0x44c08786a70e26)) (q (w 0xb2418b8a6115be 0x25ec1548b7f0552 0x2e5438689010226 0x12f45cc4543971a) (w 0x2dfe444867f0656 0x242c484832b1725 0x23fc5bf89d7114a 0xa1c0a1898f0332)))))))) (q (q (q (q (q (q (q (w 0x25ec0e2803b040e 0x36c15482e1056a 0x24043488b9701c6 0x1c5c389870d0a86) (w 0x2a5a2a1cb8d172a 0x6641bb867d0b9a 0x1ab41448317122a 0x2b745be8b37069e)) (q (w 0x247448f891901be 0x43c08b8a2b114e 0x1c5c389870d0552 0x263e2a18b95171a) (w 0x1ab448b81ab1445 0x81c14388590656 0x223448e891f1232 0x36c29e897b038a))) (q (q (w 0x25445cb82e1068a 0x1c4c38b8543131e 0x2e541548b8d0e1a 0xbe417588ea838b) (w 0x14f617588dc850f 0x1e7c3ce41c5838a 0x1e761a282dc8a87 0xd74171826f0329)) (q (w 0x288e5068950931f 0x113a54bc5550b0d 0x1ab428087c7148a 0x8fc14e4b8d8d22) (w 0x2e145398b8a9727 0x1b2a5cac2a90592 0xbe44cd4b978d5a 0x7162958129038a)))) (q (q (q (w 0x2e661548b8314a1 0x23a586c40b1619 0x19d25cdc03b007e 0x266c3524b9d814e) (w 0x2c00380ee973f 0x2e8e1af8b509743 0x1ffa5d2c04305b9 0x71443647ff9046)) (q (w 0x19ec5ab41c585ee 0x2d7633b8b5c96af 0x2e9e34380c713c5 0x10f24d0c40b1341) (w 0x268c1bb4ba9803e 0x121c35249a38b9a 0x1d8e3cf87629757 0x4fa51aca3512a9))) (q (q (w 0x7144644bad821e 0xbdc43441c585e2 0x1f1e35687c6975f 0x2ec6476832b110d) (w 0x1c0437f860d1529 0x24dc19588929767 0x23fc1958888976b 0xe9452e87a2976f)) (q (w 0x43c4db4a5d8702 0x49a5ddc2a91773 0x7aa093c2a9055a 0x25aa123c021048e) (w 0xfc041496b87d2 0x20601f80808107 0x2ba25b9c47916e5 0x7045924ae988ce))))) (q (q (q (q (w 0x2ef6347896e964b 0x1baa4a3c695128d 0x1a4c4e64bbf8d12 0x278e33f89e2939b) (w 0x23523e3c6910f8d 0x1a2441048d58676 0x2c362358b0c9043 0x2cfa599c5a11665)) (q (w 0x19f44b44b3f8972 0xdb6233836c92d3 0x268a562c67f1589 0x1a3c5c849a38cfa) (w 0x273e34789ce9723 0x1fea539cb8514e5 0x1cb400247fb8b42 0x1c9639280048e5b))) (q (q (w 0x8a2002c72b0009 0x1dcc114472b8ee2 0x8a63bb82288ee3 0xa9a131c77d04c5) (w 0x1e0c15347738f02 0x1dde3c88306854f 0xe92183c793060d 0x1ecc1d2477d8f62)) (q (w 0x1e0e3db83a48f03 0xe923c8c7b90749 0x1f6c24d43a58f76 0x1e4e40b86668937) (w 0x1d82333c8190ccd 0x20cc3bb4761907e 0x126e419849a8eef 0x98a3c9c8330f25)))) (q (q (q (w 0x208c33342639026 0x1d7e3cf875e8ccf 0xc1a3a3c79f0e8d 0x20ac3d343078f3e) (w 0x1cae415872a8f3f 0x1c923bec82b0ef9 0x20b43b84725905a 0x1e0641687808ee3)) (q (w 0x1d9a39ec81b0e79 0x206c3b547679036 0x1e8e40d87a28ed7 0x1dca3d3c81b0f55) (w 0x202c00247739036 0x8a64058228800b 0x1d6a3c1c80b0f05 0x1f8c3d6475b8fc6))) (q (q (w 0x1eb63f187c08f57 0x1e42396c7e30e59 0x1e543a247918fc6 0x1d763ca875c8e8b) (w 0x1d2a3b6c7950ed9 0x2aa4171474b8f2a 0x1ec63478b328f2b 0x1cfa3d9c1a514e1)) (q (w 0x1c03b473f8b7e 0x2b7c00e81ea80ef 0x19f45a247b78596 0x1eee39c82dc8f73) (w 0x1f062f6824d0dbd 0xb223edc267053d 0x19b435e8adf0686 0x77c15682ca8fc7)))))) (q (q (q (q (q (w 0x204e50682de9017 0x205e33d8679120d 0x159c11b83b913d5 0xbd446342378aca) (w 0x9d41b2481985de 0x206e35b8a470dfe 0x208e1a7834911dd 0xaa4415c1dd0595)) (q (w 0x20ce2d588f6905b 0x20fe346846912ad 0x29c6193832b1109 0x1b6a554c1ff0019) (w 0x19e449747c18f82 0xfe42a34b338cee 0x2bc44cf45478a26 0x228c1a488dc968b))) (q (q (w 0x10e41e287c08693 0x23ec14588549783 0x2f163fb85649787 0xaac5e3c025058d) (w 0x1e841bf4b139626 0xb3c12381769793 0x159432f86c69797 0x2f3633e895d12c6)) (q (w 0x103e207840d1491 0x1bfa5e7c4770d49 0x2c4c1644bd18d6e 0x13a450d4b138556) (w 0xfb41f883a49437 0x2f562e7863097a7 0x2d62275c4eb0a65 0x46c0584bd78556)))) (q (q (q (w 0x34c0aa82ad083a 0x1e4440385da8237 0x201e4d585328bb7 0x2f6625284e91436) (w 0x10b25edc4a509d5 0x1f944dc897d12b6 0xeb25eec5330fce 0x8fc0f54bdf8a32)) (q (w 0xf1e1e3806c97c3 0x10ea5f1c0290715 0xf2436f4be581d2 0x2fa6075843a97cf) (w 0x2fae2aa85f50b05 0x2fb603a8067011d 0x1baa5f7c3f10a71 0x12c429c435186a2))) (q (q (w 0x2fce35687b897e3 0x2fd62e684b11799 0xc845fbc6b10d95 0x2fe60918af28643) (w 0x2fee1fb877d0f79 0x541bf872f0f49 0x2ff63838a4686ff 0x1dd25ffc36117a1)) (q (w 0x2942181c3030ee6 0x15543c9477384e2 0x175c1bd87f29803 0x2fde18e8bf68fe7) (w 0x2e22601c0350b0d 0x103a602c25704a6 0x103e216842b06f6 0xf5e1e983d70b05))))) (q (q (q (q (w 0x1932601c0331805 0x15542b14c078c0a 0x302e0a8817e9813 0x2efe1a386b5177d) (w 0x158a1bfc42706fd 0x155460143bd877a 0x2a5a606c68b1807 0x172c36d4a978d16)) (q (w 0x2b2656486c8981f 0x302a608c5551029 0x181438f425584aa 0x166a605c6ff0e06) (w 0x13942304c138c0a 0x1ad43744c15871a 0xcec2f289c8982f 0x306e38389a69833))) (q (q (w 0x1e2a60ec7a70f69 0x8142cb4c1f8652 0x1c1c60c4c218c12 0x309618b8b969847) (w 0x1bfa613cbf908b9 0x1c1c60c8c29941a 0x195c3764c198d6e 0x48445846ed8dde)) (q (w 0x30ae52686ec8ddf 0x158a616c3970b39 0xebc3638c2f9596 0x1182618c67d0bae) (w 0x18ec36e4c33871a 0x10f41e1838a8c77 0x2406b8c358876 0x10a42af86c6986f)))) (q (q (q (w 0x201e40389548abf 0x30e645984f71289 0x30ee55a8add03d5 0x115c61ec6090b35) (w 0x1b7261fc5b50d4e 0x31061188a510bca 0x13dc621c6ad14ad 0x2e2c5568c3a988b)) (q (w 0x1e3c4024b8b92a2 0x13cc27487b48f1f 0x12cc05e8bdc900b 0x312634986e8988f) (w 0x312e20a84770875 0x2722626c121136d 0x92455a49c98e0a 0x10161ed8404989f))) (q (q (w 0x14ca628c4b10a65 0x19b41654c53896e 0x315e1ce845e98ab 0x1b1a62cc2930129) (w 0x26ec2164c5b8d5e 0xb2262ec5331377 0x9d430b4bc7978e 0x2f9e5f389c898bf)) (q (w 0x128c25989fb110d 0x318e20e800c98c3 0x26ae29989ab0dcd 0x5da632c6ad0dcd) (w 0x136c4ba4c6780d2 0x2e6461d49758bc6 0x2d461ae8b5098d3 0x31ae07483330591))))))) (q (q (q (q (q (q (w 0x2e646348c4f0db9 0x31a63828c4f8d6e 0x1862636c70b0d41 0x2f44f14c6f87be) (w 0xa5c148823098e3 0x2c063248b0118e7 0x14da63ac3c50715 0x181458043d787ae)) (q (w 0x31de01b83929603 0x31e63fc87cb0851 0x31ee1e883cd0b05 0x16dc58043d787ae) (w 0x25c00c80949603 0x31fe0fc82dc98fb 0x10aa640c51908b5 0x161205fc37d017e))) (q (q (w 0x1aac32f87030be6 0x258c50c8c838d96 0x1a2c34e881f103a 0x16542c785968d17) (w 0x11422c458f8dca 0x321623f86a488b3 0x2822643c9c3104d 0xbec4334c8981b6)) (q (w 0x25c00c806c90cf 0x36c1644c8b812a 0x17d43568208991b 0x185c37e42098d1e) (w 0x324638986a4991f 0x2142649c70d0d49 0x2852428c5cd0d5a 0x1b6a50ac4690816)))) (q (q (q (w 0xb8264ac5dd0e2a 0x121c6484c978552 0x197c3328b3c9933 0x1fe43e584308ccb) (w 0x199436785630cc2 0x121c64944318cfa 0x1b3e01d82e08ccb 0xec0a04b3d8286)) (q (w 0x30bc3684c9b85c2 0x30be34283270b9a 0x327629989a9089d 0x99c04986430809) (w 0x72c1b383a900da 0x1bd40c38529155a 0x11c02082af05c6 0x117c22e8b1b0732))) (q (q (w 0x45c22e4399882a 0xeee1dd8166880b 0x2e9c197866114ad 0x14cc3f389b90d0e) (w 0x1540a246438962 0x328638886a4993f 0x328e08b8a1d08bd 0x1174652c3e10745)) (q (w 0x32a61f98636994f 0x2b4a398c73100c1 0x117a569c28b07e6 0x50a655c41d194e) (w 0x32b602781bb021a 0x13dc657c5f50dd9 0x1d9c3a04cb1869e 0x1d9e080883e8e83))))) (q (q (q (q (w 0x7aa41fc4a31939 0x1b42659c0290ada 0xe40a24cb59596 0x198464e4cb7827e) (w 0x2dc42ba4cb994ae 0x2a1e54386d09977 0x7aa65ec96b0e05 0x33061658cbf95be)) (q (w 0x27aa661cbbb1139 0x1bac1ea85fd0d6a 0x196c4be844b0dda 0x331e20b843e998b) (w 0x15ca65ec66d1979 0x1a8a664c5e103ca 0x2bc2cb4ccb8b6a 0x13c429b4ccd8b2a))) (q (q (w 0x196c2274ccf834a 0x334e2dd86a299a3 0x9940474cd58e16 0x1a444aa4cd780f2) (w 0x31462398c5099b3 0x325c0c2751701 0x337608c8cdb823e 0x2aba66fc41508bd)) (q (w 0x2e944a84ce1840e 0x1c446694ba58552 0x1f943308cd099c7 0x1ece34885370f66) (w 0x14ca668c0430415 0x155c6664a6f94de 0x16c43514ce58b62 0x11344d8858299cf)))) (q (q (q (w 0x258634789609363 0x2584674c83d0c61 0x2e0454a4ceb8bea 0x33b650687010dfe) (w 0x1ba2677c2650415 0xce455d4cf1949a 0x33ce0728b7c9577 0x18d267ac12319bd)) (q (w 0x16842b24cf78516 0x9c21d4cf98aaa 0x9341a14cfb8872 0x28e602c8a3899fb) (w 0xe8a67fc1a90a71 0xab457b4d018b72 0x10fc681c2cf0592 0x2f4259842a9a0b))) (q (q (w 0x12cc0d685329a0f 0x3272684c46709de 0x342e08084f1033a 0x1bea686c1df059d) (w 0x11e44bb4d0f8c0a 0x144c3804977882a 0xcac5cb45138c16 0x344e308859c9a23)) (q (w 0x287a68ac5170e01 0xf8422f4d178e26 0x11dc22e4d1988ba 0x117c1f085289a37) (w 0x6ec02d813c9a3b 0x34863828bd09a3f 0x10f2683c4731a0d 0x114a691c43b0786)))))) (q (q (q (q (q (w 0x147c68d4d25872e 0x34a60d285329a4f 0x2732695c59f0d4d 0x1f5c4238d2d8d5a) (w 0x232e38688ca9a5f 0x1172698c70d0d45 0x11dc699c45b008a 0x1c5c3504d35882a)) (q (w 0x34de021845e8d43 0x1a8a69cc61306c9 0x16fc3514d3b8b82 0x1bec62f86fe9a7b) (w 0x34fe06e89fc98bf 0x2c26a0c41508f2 0x42c06782ad083a 0x350e2ab85748163))) (q (q (w 0x1aa26a2c41b1a65 0x1f026a3c7170b82 0x16e43534d49898e 0x353619386d09a97) (w 0x83c2e34d4f9072 0x35461d1845a8b8f 0x1dea6a9c3f3199d 0x11723bdc0e308f2)) (q (w 0x33c4054d558836 0x356615882e09aaf 0x326a6adc2010445 0xe640a14c9b8226) (w 0x357638286a48733 0x303a6afc4850d49 0x1a8a607c5630946 0x11c1d14d618e16)))) (q (q (q (w 0x359610082e09ac7 0x5026b3c0e30595 0x328a6b4c01f004e 0x14a26b5c03b007a) (w 0x35ac1cc4d6d8752 0x35ae2e08b108733 0x29826b7c5b515c5 0xd6c5eb4d7183be)) (q (w 0x11741ce8c6297af 0x16ec5844c6388c2 0x77c15582c69ae7 0x7f414882249aeb) (w 0x2a0c0ce8a889aef 0x1ab44b3419d8966 0x2702544c67f0962 0x3a41654d798aae))) (q (q (w 0x1ab44d54d7b8552 0x6944274d7d8962 0xbcc5364d7f8366 0x29060d88a4094db) (w 0x360605d80c90e5d 0x56a6c1c4b1159d 0x28345494d858622 0x362618482309b0f)) (q (w 0x362e36f86db049a 0x87a6c6c46d0a65 0x87a00cc0210032 0x32026c7c0250036) (w 0x36140c74c818836 0x1226244813e9b0b 0x364608b847d08c1 0x185a6bcc5b31af1))))) (q (q (q (q (w 0x192213bc27707d2 0x295a6c9c38b077e 0x2df26cac4b70656 0xc4c5ce4d9781be) (w 0x363e1208d8e973b 0x2d6a3f6c3450fd9 0x128c4104d99890a 0x38c1648317087e)) (q (w 0x3676075882a9b37 0x36426cfc12313d9 0x37c4164d918a1e 0x77400d82229b43) (w 0x2cb61028b2c9b47 0xb2a4dec9bd089d 0x7945734da58ce6 0x36a63028a929b4f))) (q (q (w 0x16126d5c5b91611 0x17046b04c2b9856 0x1ab427786e69b5b 0x2a3e2588a8e9b5f) (w 0xe8261ec1fd1879 0x4f26d8c59707c6 0x2c426d9c11300a6 0x12bc5f74db58b6a)) (q (w 0x130e1d884c297df 0x332a5acc2af16b1 0x29344b04db78e16 0x346e20a8d1a9b73) (w 0x151a6d4c7071b51 0x168c54b45478e1e 0x30362d18c0c952f 0x35da693c4151a4d)))) (q (q (q (w 0x16dc61e4d778b6e 0x2fae2d08bea987b 0x32aa3f1c6b70fc5 0x1adc5f34cab8016) (w 0x2b3e33f8ace97cf 0x30c23f9c67f0fe5 0x1a3450a4c318762 0x2b2633e8ac8942b)) (q (w 0x311a4dec6911379 0x13bc3d94c478352 0x1a2e33b868a8f67 0x2faa6ddc2f91175) (w 0x106461b4beb8d1e 0x2f9e3828be6986f 0x1fca6d7c6911b5d 0x19ec50a47f38972))) (q (q (w 0x311e2398c46942b 0xe92615c68f1855 0x2b8a6dec4a5095e 0x156433a4dbf8b82) (w 0x370e1b086fe9b83 0x15b6014856d0715 0x371634686951269 0x22ca6e3c6b70ce9)) (q (w 0x21f447689451776 0x7fc1114dc991b2 0x321c29c4dcb80a6 0xe3c5244c878d3a) (w 0x1e043f085029b9b 0x1f862e785628a07 0x6540cb81b502b5 0x12e45528428832f))))))))) (q (q (q (q (q (q (q (q (w 0x307a552c9631372 0x10b421486cb002a 0x32a60fc9631372 0x327a3a4c7210e92) (w 0x33c09f4c9f81be 0x32fc6b34dcf8216 0xe2c21f4cbf81c6 0x13dc278891e9ba3)) (q (w 0x229c27788b49ba7 0x20cc47d4dd59ba6 0x26a64d4844c9067 0x33e252fca5f0f71) (w 0x11b45aa4cb5996a 0x375e1f988fa96ab 0x3e407e81030e91 0xffc26b854c81f3))) (q (q (w 0x94c12e86348a9b 0x1fe1b1807e84bb 0x240c48984b11889 0x31162328485090e) (w 0xddc0c080870a69 0x20e42a187631386 0x68c1a78b971076 0x376e38d8d5e9bb3)) (q (w 0x376425889031ad6 0x5140e189131ba6 0x1b0c48f81a3188a 0x36408788a701e2) (w 0x244a6b5ca2b00b2 0x5142438c45034a 0x1646b588590382 0x43c51588a701b2)))) (q (q (q (w 0x92c6c4491f923e 0x276c0b9817504e6 0x202c61b424b8322 0x11c230480b81ae) (w 0x28fc37649db8086 0xee42e889ea947f 0x1b9a622c5670aca 0x63a6b5c6b309f2)) (q (w 0x1ebc1ca41bf837e 0x13e427e89ea8f5f 0x10041fd83ac9b13 0x2ffe3848bfe9ba7) (w 0xec629b83b10a65 0x198a6ecc49d0a4d 0x16fc353465d8cba 0x21ec23c891a8cc7))) (q (q (w 0x11dc24288709bbb 0xa0c1fb4ddd9bba 0x377e3c089eb0f7e 0x14dc1d8862907a2) (w 0x36f429a4de184ae 0xa1431485fb0866 0x7fc1124de384ae 0x16fc4954de580a6)) (q (w 0xedc2b186a70b72 0x17ec311853513d6 0xa143138cb10c52 0x197c3298a1b034a) (w 0x1bb412b86eb0d6a 0x23ea2b1c4f7069e 0x158c51e86238b82 0xddc6f0846511fa))))) (q (q (q (q (w 0x1e143fb89c30f32 0x1bb40d287870f12 0x13dc37586b51436 0x32c447c4563869e) (w 0x170447d86278b72 0x11943c3c6a70f0b 0x21dc02d885c8f13 0x29b402d88529bc3)) (q (w 0xa2c6588de10402 0xbc445d82f305ce 0x240c23f886e94db 0x37740a88a831bc3) (w 0x6040bf8a630142 0x1f943b189b90cb6 0xf6429b87ef0fce 0x1a9c30183ef07aa))) (q (q (w 0x1ad450d86ed12b6 0x2f72050c4f70dd6 0x1c4448543ef9b7a 0x265c3534603921e) (w 0x2842ff83ef1507 0x89c1108a6d051a 0xbcc17a8653034a 0x10cc13c82f11176)) (q (w 0x1d643b888090efe 0x1ad437682570452 0x2861a784f70dd6 0x282146c421132d) (w 0x73411a87890f0a 0xbc445d85630582 0x1bac329865d05ea 0x23e2050c34f09ee)))) (q (q (q (w 0x17042dc88fb139e 0x13dc17888bb07df 0x1dfe0d2834f0142 0x1e1643c84851215) (w 0x1e262428dbf10f9 0x1e143c486030d45 0x1dfc54146038d4e 0x23ea3bfc2f305ea)) (q (w 0x25543c2c8ff15c6 0x1e8c0e883808f13 0x10bc3da89eb002e 0x17ec35384650762) (w 0x1bb44ad87890bfa 0x1bac32986b51436 0x1e6c4e187991372 0x2843bf83ef06ee))) (q (q (w 0xbc445d85630582 0x194c32e81a505ea 0x23f41a784f70dd6 0x168c473401785ea) (w 0xbc39740a191ca 0x58405b817d02fe 0xbc0bf40b78186 0x3604017c15102fa)) (q (w 0x2dc26180bb0187 0xe943be875d0fba 0x14cc29b83b107a2 0x1e6c4e187970ec2) (w 0x58617a88fc816f 0xf841f7c49d0a51 0x127620a845d0876 0x130e20a8d1d1a35)))))) (q (q (q (q (q (w 0x30e1d2875d0185 0x5822b1c6270d4d 0x189e58384650f0e 0x14dc1d883d10185) (w 0x1f6432d87630fca 0x377a061c0bb018e 0x21f21e8c5370762 0x255447d89a515c6)) (q (w 0x5fa32ec34f09ee 0x1d8c0a8828300e2 0x1fbc3a187570eea 0xf5401a83d10e4e) (w 0x188c32e8a63089e 0x2ec063825712b6 0x1bac35a80c30192 0x13dc0d286ed1436))) (q (q (w 0xbc39640c3869e 0x1fbc3bc87630eb6 0x3240618de3050a 0x286c0d280c70176) (w 0x1bb412b86eb0d6a 0x113a017c4f7069e 0x37746f040c381fe 0x265c2b142838d36)) (q (w 0x188c30143d18d36 0x2dc1bb802f07a2 0x1bb40d282f3160e 0x1bac35a8a1b12aa) (w 0x58400b834f09ee 0x38400640178c4e 0x12741ce82b1005f 0x377408b8ca305c2)))) (q (q (q (w 0x23ac486887b0402 0xe6205bc91b126a 0xf842658d0119f6 0x105468d84c308be) (w 0x21dc48b8d41022e 0x17042dc871b11ce 0xb820b0c6a50d4e 0x16e408b839992da)) (q (w 0x237c484886f0402 0x2dc14181611206 0x5e437282f3160e 0xd3c37685f30a56) (w 0x1a24347869109ee 0x1f6a05bc0170d26 0x2b8c1ed83e5164a 0x28ac48e83a1044a))) (q (q (w 0x58622b891f026e 0x5841e8c2f310e1 0x1a9c5568457111a 0x25b417082dd1636) (w 0x58610085b90b36 0x14c02c8cab0019 0xa2c4e2449d88fe 0x1a9c2e089331bae)) (q (w 0x12740a181c110ba 0x224c43b847f022e 0x5e43728161122e 0x1a3c34886ed0be6) (w 0x2dc179895b033a 0x69427b80170ca2 0x36ac47340b7869e 0x1a4405b886b11c2))))) (q (q (q (q (w 0x5c17986930d1e 0x16cc2cb40b7960e 0x23f20b0c5570402 0x2de00b8689016e) (w 0x119424ecd4b11f1 0x1a3c34480b711fa 0x87a00bcb07002e 0x5341bf40b780b6)) (q (w 0xa8c3bb85350582 0x1dc431685cf0d6a 0x7343b485650ace 0x7bc01b821f03ee) (w 0xa142fa805b1712 0x1a142aa8beb04fe 0x23dc47d8bc30d1e 0x257439b84f711f2))) (q (q (w 0x270c42187ff1082 0xb9c1bb8279108e 0x16e42e0859f05e2 0x21242a18b070b7e) (w 0x21b40d2834f002e 0x28f4299414d85e6 0x27ac17e83668583 0xac408484a505be)) (q (w 0xa141f6800d132e 0x2b8c35388fb04fe 0x7e40ff86e511fe 0x30aa1bfc279044a) (w 0x18bc47c88f70aaa 0xdfc0f087850c52 0x89c11281ef0402 0x5e417982c105ea)))) (q (q (q (w 0x211c4e185370762 0x2c540a68ac109ee 0x150c1bb8279160e 0x6941a780171092) (w 0x23fc5718bc286ff 0x534560837f00b6 0x21242a18377160e 0xdfe0d2834f002e)) (q (w 0xdfc261c4b111e1 0x13dc42389c30582 0x5c0a68ac11622 0x5e0a68a3d034a) (w 0x23f20a6c61b0c91 0x30aa00bc2f5002e 0xb062aa85f50b42 0x1c9c3bc875704a9))) (q (q (w 0x1dac0fb42558e5a 0x11ec648437f8eea 0x139c2528c5c8ac7 0xd41e68a488c07) (w 0x14c400a837b013a 0x10b4214844b12ae 0x211c4dc8a431386 0x1a0c20588411086)) (q (w 0x314a30dc69109de 0x741104623835a 0x9340bb4627844a 0x2ae42cd462d849e) (w 0x1cde08b8b228cbb 0x11823abc46b12ad 0x18c23adcc630746 0x25f42fd86e7079e))))))) (q (q (q (q (q (q (w 0x1d864128811103a 0xd023a6c7250e99 0x1d223b4c22b045e 0x7e453f4771813a) (w 0x1dfe17182df0eef 0x1dde17187771025 0x34a23c2ca0d0e05 0x3ac21f47878962)) (q (w 0x140407a844e8f13 0xf41d047978d22 0x1ed43d383948f37 0x1f7608b82e08f47) (w 0x20260a180a50289 0x214248fc6ad12dd 0x13ec59349338bea 0x35424b7c6e912aa))) (q (q (w 0x16224d2cd35082a 0x17544f545899866 0xb7466882de938b 0x1ebe39787ae9437) (w 0x113a51ec0d90279 0x71445d4a6d81fa 0x2ae60218b3094ff 0x32fa591c1170285)) (q (w 0xaa46b34b258552 0x287650e845c9663 0xb725e1c10f05c5 0x8f42b24c338552) (w 0x168449942398472 0x1640ee8222847b 0xca619489ea9267 0x28be1c88103145d)))) (q (q (q (w 0x34da629c4650d49 0x17e44f54cbf808e 0x12c4233853299a3 0x1b2635686c89a03) (w 0x2ef2593c4a7164d 0x21143dc863306d6 0x28644008963101a 0x1ab42fa85cd0ffa)) (q (w 0x34761078b0686d7 0xe8a69bc4e513b5 0x17fc37340418082 0xdf42b346e789e6) (w 0x4c2b341cf839e 0x305e1a38c169a83 0x4ae5ab812b1429 0x3ce07980f70e5d))) (q (q (w 0x27aa6f0c6ad12c1 0xd1c3bc4de384fe 0x2cec5de4779869a 0x37a608789509bcf) (w 0x1222552c40b1549 0x197c2c24deb81b6 0x37be2fa89611bdb 0x27aa51ec0591479)) (q (w 0x7d45174df189ce 0x28be070814083eb 0x1dc26f9c01f0711 0x145c5ff4df5806a) (w 0x1cbc1c8845097ff 0xef421440f381e6 0x1f7c26043bd86f6 0x12ac5fb44c18f06))))) (q (q (q (q (w 0x1ed23efc7b50eea 0xec46c683cd094a 0x102c34689ad0896 0x1cb415343b188d2) (w 0x1ab455283a48e5b 0x321a6fbc4f909fa 0x30441ca4c878362 0x1ed439787a70146)) (q (w 0x319435683d5074a 0x2e22051c03512fa 0x2eec45442118422 0x37e6067800c9823) (w 0x23746fdcbbb1145 0x37fe19c8bca9bfb 0x32ba608cc1111c5 0x1662700cdef16a6))) (q (q (w 0x1c2450f4e03840e 0x287e35b88e3110e 0x18c2702cc9711d9 0xd42703c3cd07aa) (w 0x1acc1d243518d6a 0x382637686eb07aa 0xbfe35a82ff0dd5 0x382e25c84ab0f69)) (q (w 0x10a422580151be9 0x207c40e89b90cb6 0x1a3433d869d16ae 0x1d326fac4690816) (w 0xfa43814e0d834a 0x6f44404e0f832a 0x13fc08284509c23 0x141d2875107a6)))) (q (q (q (w 0x2ec064840b1b02 0x1d46089800c800b 0x2b7c709ca2b1445 0x21ca70ac2a916fa) (w 0xa9440a4c119822 0xe941d78538854b 0x543a4872f035a 0x385e1078dba8a73)) (q (w 0xa9270cc09d0e99 0x5452e42a58d62 0x233c60889289c37 0x387608f82e29823) (w 0x221c4408bbb1135 0x2f3456a86d09c3f 0x388e5c087849c43 0x223c15480db0595))) (q (q (w 0x389643988cf11c6 0x389e64481b51141 0x1b841e5862d0bd9 0x2942316c1771836) (w 0x2b7c16487851702 0x38a615486b71837 0x30a2715c8e31252 0x30a638486b7135e)) (q (w 0x18b619e86b70c59 0xe92433ce1710cd 0x10a405a837b01e6 0x19ec20580bf085a) (w 0x1c9a05fc4690d1a 0x114406280b90722 0x1fcc32d842d0f6a 0x102c40f881d1372)))))) (q (q (q (q (q (w 0x1fce234868d0cf6 0x304a710c9631c41 0x388440f4e2d8b6e 0x32ea710c5cd0d3a) (w 0x15ca65dc1df0b7a 0x38be2de81db0bc2 0x38c608783610eed 0xd844db866d0dfd)) (q (w 0x32f40ca4e33821e 0x43c1b089b71a3e 0x15542b24cbd9b66 0x38de1b182309c6b) (w 0x206a71ccb9913fd 0x36140ca481b8556 0x239a03ec10d00fa 0x2f3405f85cb1602))) (q (q (w 0x23b443588e51142 0x207432d881f1372 0x1a34234867b0d3a 0x30443540bf90ce) (w 0xbd44644195918e 0x2194060889e918f 0x234c05a80f29603 0x11a4346840b10d2)) (q (w 0x19ec643886c816b 0x23e45c48a5c81e7 0xbbc4ff80be979b 0x32ec0e680f307d6) (w 0x13b427884e5059e 0x10a41bc80b309ce 0x1a3434e881f1372 0x2854234867b0816)))) (q (q (q (w 0x14ac34d88670e3e 0x32ee17d886a817f 0x296c38185f31799 0xb740f781f90402) (w 0x21925e6c2a9075e 0x2f341b08d8585f6 0x2fc07982ef1976 0x13b427884e5118e)) (q (w 0x207450c80b309ce 0x207c4dc8429002a 0x19ec205868d0d3a 0x2fe4338a1508d2) (w 0x37ec079c2ef11b9 0x32ee05f84f1179b 0x234a6fdc0630055 0x29c40f782010d16))) (q (q (w 0x43c1b081b51366 0x1a2e46c889f197a 0x1a2a469c1b51979 0x139440c868b85ea) (w 0x285445d80b309e2 0x2fc65d8e1708d2 0xbec177886a817f 0xaa456f8cec94e3)) (q (w 0x285405984e514e2 0x2f362788bcd017e 0x1cd443e48199032 0x2d633d82fb016a) (w 0xebc5528c8710f9 0xb7410080b5074a 0xd8437f866d0d56 0x207432d89631602))))) (q (q (q (q (w 0x207c4dc8429002a 0x19ec205868d0d3a 0x20643458a1508d2 0x139470b8bcd1176) (w 0x2cc27384ed09e2 0x2d605f8a1508d2 0x2d405fc2ef11dd 0x1fcc6068538875f)) (q (w 0x6d449c889b0172 0x43c49884891aca 0x231443f8dd51ae2 0xad41548dc9016a) (w 0x385c34d84430842 0x285405984f10a56 0x209c4e1881d1432 0x207c4dc840b0852))) (q (q (w 0x11a433d868d0d3a 0xb4427684e705f6 0xbd446d43af875e 0x21f205ac3af016a) (w 0x16c42a43af85f6 0x14e617788ec89db 0x21b2345c5b31a85 0x253c676473585f6)) (q (w 0x26c0e18db3001a 0xad405980cb1112 0x23e240cc1290552 0x57c3f987e31a1e) (w 0x23d447d870f1032 0xf4c22483a50e96 0x10a400a80b509ca 0x26e420587351b76)))) (q (q (q (w 0x2cc710869d103e 0x19ec3468469142a 0x2a5c47c40b581e6 0x3c46b282e103de) (w 0x286432d80b508a2 0x102c6dd82a9103a 0x1a3423480f30d3a 0x386a05ac9010cf6)) (q (w 0x24c45dd88ab09fe 0x2cc6dd8d71016a 0x1a7440f89b90852 0x11a433d840b0d1a) (w 0x2d639a80f3142a 0x2d41dc8a6b0da1 0x10a44b18a150166 0x1a3434e881f1372))) (q (q (w 0xaa4234867b0816 0x29ac36540b581e6 0x3cc15480b5092a 0x207c4b18a150166) (w 0x11a433d868d0d3a 0xbec17a8868816b 0x112617d88688773 0x2d617a80b51191)) (q (w 0x7e4006833312a5 0xb7408f8119092b 0xaa43f9c361136e 0x29ae0598a149033) (w 0x15e205ac0b511fd 0x306a54bc5bd0bba 0x21fc35b8a150166 0x139453882fb0552)))))))) (q (q (q (q (q (q (q (w 0x15542b34b01816a 0x206c1b18bd0979b 0x231240dc2cb14a2 0x1adc71148c59986) (w 0x37541ae8bc2981b 0x294446281f9181a 0x285405982c915be 0x139470b844309e2)) (q (w 0x1c2471c48c58552 0x240453582d11c56 0x139458080f3118a 0x31c43440b5816a) (w 0x21d2462ca9b10c6 0x17b2468c8d10182 0x5dc370806700d2 0x2844708888e80d3))) (q (q (w 0xbd405a88c894d7 0x2a6e1778e26816b 0x2a6c580c2ef110d 0x18b468688ba9837) (w 0x2cc60d833d0c5b 0x29c429c8b0109e2 0x12cc25884a31c2e 0x20400c4539816a)) (q (w 0xd8c03f819304d2 0xac199816900c6 0x3402c81dd12a6 0x6d42448107021a) (w 0x22cc461889901b6 0x36c54d862c8033 0x29c400c8b01067a 0x108429c842f06f2)))) (q (q (q (w 0x385c34d840b0886 0x13c429584a309ca 0x207c4dc84b30962 0x11a433d80b50d3a) (w 0x206444c40198d1a 0x3034528407f9166 0x340ff82dc8103 0x2a0455a81d7141a)) (q (w 0x5a6154833d14fa 0x5a429cc2fb10c5 0x12c4278886700fe 0x372203fc0b50966) (w 0x1fc0948e1f1912 0x12c4259801905a2 0x238a00cc0b509e2 0x17342b4407f85de))) (q (q (w 0x18b60ef868a8ad3 0x64345c2fb10e5 0x75c0ee8e129033 0x2ad419d808094fb) (w 0x29f471284bd124e 0x385c45f88190252 0xb4400c80b509ca 0x37fa00cc0f30552)) (q (w 0x1fcc6c240819576 0x12f429c82a91b76 0x283463f47f3816a 0xaa44ff83390666) (w 0x27ac2fc87a29033 0x1b1418e88790c66 0x9e414b837705f6 0x283411981d7043e))))) (q (q (q (q (w 0x7fc01c82dd068a 0x150c1548125005a 0x1a7441288111052 0xb8407884510d8b) (w 0x207432d800d03fe 0x206406980e50d3a 0x11a4346867b0816 0x2d46dd84b90922)) (q (w 0xaa43f9817909fe 0x20660cc844301e6 0xd7c506833313e9 0xccc0548174904b) (w 0xb740ff81f9024a 0x27d6154882512a2 0xa5436281a31095 0x283422881d7043e))) (q (q (w 0xb8416e80f10072 0x39417d800d03fe 0x207432d89f501a6 0x13fc29c88190d3a) (w 0x102c22187f302f2 0x1244234868d0cf6 0x12f46dd84b90552 0x124605a84a301e6)) (q (w 0x254416e81090929 0x36cc06d82a9104a 0x3224ac0db0386 0x125444444ff93da) (w 0x12f46dd8491092b 0x124600c80f3016a 0x642488c2911fd 0x3cc27280b50946)))) (q (q (q (w 0xd7c6c540199192 0x124608989f6816b 0x65a00cc2f50031 0x9dc0cbc6170756) (w 0x14e60ef8ab484ef 0x1b161ae83570461 0x6448047f39576 0x206617d887e8033)) (q (w 0xb3c33681df00d1 0x3832034c33d0592 0x363400a80350256 0x196c4e184290896) (w 0x2074413809d1372 0x1a745ab8a15103e 0x11a4346867b0816 0x21ac0b488628257))) (q (q (w 0xbec433886910fa 0x6409584b10966 0x21a60648e188257 0x37d2095c2f50255) (w 0x102c2168d8d035a 0x4aa4fac4690cf6 0x664244412b85de 0x209c05989c30a66)) (q (w 0x110c210869d142a 0x11a4346867b0d36 0x28343bb49f78a56 0x2d5c07889f68eef) (w 0x31cc306864a93ef 0x1b741e0833514a2 0x183635b85e30db6 0x207c4dc82f513e9)))))) (q (q (q (q (q (w 0x19ec34e88271386 0x25424fac68d08d2 0x236406d8a9b904a 0x2c0646188ed1132) (w 0x22e44418c89116d 0x26b41f98852916f 0x1c1c0cc81c111d2 0x110c0b489fb1bd6)) (q (w 0x232435b852b0d36 0x2ad20b4c0f10842 0x288c19d89fb83ae 0x22dc0b48887110a) (w 0x385c17780f11602 0x19ec34e88271386 0x128c5ab868d08d2 0x4a44fa84b30962))) (q (q (w 0x323a095c0190256 0x38cc33682010a4a 0x5a61b089b71366 0x2482095c2f50255) (w 0x21aa442c8cf1ae2 0x7342b248b7917a 0x5560aa824a917b 0x3d415489b71151)) (q (w 0x92e078887311c6 0x3d44508a9b1101 0x2cc5ab80f11bea 0x2ffc50f4b01942a) (w 0x92c4338b01075e 0x38e443e43af96ae 0xebc0af80bd116e 0xdda45bca150166)))) (q (q (q (w 0x21d443b819b180a 0x1dd405e832b1c32 0x35941198b01068a 0x1ddc6b889b712a2) (w 0x219c5fb8a710552 0x258c41485430166 0x112c01a87271432 0x5404e881d0cb6)) (q (w 0x26e450a840b0852 0x19ec346869d103e 0x645ab80f108d2 0x2f4384887c8eeb) (w 0x92c3ba83af116e 0x4ac00c8b57142a 0x22cc07a887c8497 0x218c07a8880875f))) (q (q (w 0xaa44db8951104a 0x2d5c078886714e2 0x22de53b88628eeb 0x22dc07a8a771101) (w 0xaa44db82e103fe 0x3c4433877511ba 0xeba3bac4bd16ae 0xaa43bb89b7135e)) (q (w 0x2d5c078877514e2 0x92c251868b10ce 0xbbc224812b0032 0x23741548b628497) (w 0x26e4205842d0166 0x3c4234869d103e 0xbbc1d7c67b0d1a 0x238a224cb571192))))) (q (q (q (q (w 0x37ac50887671536 0x108445f888f01b6 0x2372345c69b0886 0x70c0404495892a) (w 0x22e44418a2301b6 0x128c0788e17092a 0x355c0064495897a 0x1a2c17784948ecf)) (q (w 0x207432d80f11c2e 0x1a34234867b0d3a 0x232422484bd16ae 0x29f419d82c68893) (w 0x2d5a24ac2a91446 0x232400c82ef075e 0xb2c0528750875f 0xaa453e84951b42))) (q (q (w 0x385c45f892700fe 0x1c2471c88dc80ff 0x4ac224807f11fe 0x381224ac24b0032) (w 0x112a345c8ed1552 0x1241c6869d1656 0x14c0fd821f04d2 0x27441628a51001a)) (q (w 0x125406780df0d16 0x102c6dd8b5701e2 0x128c234868d0cf6 0x92c22483af00fe) (w 0x232417780190256 0xe410f401985ea 0x1fe1588d648093 0x16dc30282970c8d)))) (q (q (q (w 0x92e25889f68257 0x2cc05e8a091135 0x11261548d64875f 0x277200cc0191201) (w 0x1a40eb806b0cda 0x254c16781770592 0x1ae0ff8e1c80d3 0x125652886c51415)) (q (w 0x191e029810d0279 0x12520aac10702a9 0x20b44ff8adf19ba 0xa9a345c2a9092b) (w 0x1f4c2ae8815013e 0x542138a5d17ee 0xa9e3c886ad0cf6 0x13640348715169d))) (q (q (w 0x4640064069867a 0xaa424a887c89b3 0x24bc5048890892b 0x125624a88648abb) (w 0x5d416781571395 0x22ac0dc898f0666 0xa9a0abcd711122 0x2a944b1868d0816)) (q (w 0xa9e356867b08d2 0xc04f8c010729 0x4c5e68394813f 0x23dc04f80cb0002) (w 0x4a44ae88dd1ae2 0x1ea4356865b08a2 0x27e27c84fd0f02 0x27408280010195))))))) (q (q (q (q (q (q (w 0xa9c21484bd013e 0x36ec4dc881d0816 0x2a9427e84f90a02 0x37dc3a9874b0d5a) (w 0x1a7440f87350252 0x19ec234868d0032 0x22ac08781568003 0x228a04fcd71110a)) (q (w 0x23e422480cb821e 0x32c594813c82af 0x55c1c8872f0136 0x23746d9809f06fa) (w 0x11a4346840b08a2 0x554006409f94d6 0x16402988891146 0x29ac04f80f1027a))) (q (q (w 0x28542178a210946 0x26e42058df70002 0x1a7440e865b103e 0x139434684690cf6) (w 0x36ec00c850109de 0x1b145e140018e6a 0x29440fc88a3013f 0x55615489ff15be)) (q (w 0x140400088ff11ba 0x66dd87350032 0x1b12153ca211111 0x29442488ab503ae) (w 0x2944133821e89f3 0x12441ae84f88e13 0x237445188ff001a 0x33c06f82a709f3)))) (q (q (q (w 0x140400080b301b6 0x639a8dbb0032 0x2153c6470019 0x382c60f400185de) (w 0x2d74082834d0e9e 0x2efc40f87c70d5a 0x102c225803512fa 0x19ec34e881d0cb6)) (q (w 0x645ab868d08d2 0x1a40ab88ff071e 0x2224535848911ba 0x10843a68015018a) (w 0x207c4dc869b0886 0x102c225803501e2 0x19ec34e881d0cb6 0x274094868d08d2))) (q (q (w 0x35c446e406996ae 0x35021a6c8f702af 0xef41d2872f002a 0x1acc37683d5069a) (w 0x1a45bb834f0cbe 0x25f440f895d1372 0x102c22580351b76 0x19ec34e881d0cb6)) (q (w 0x2d5c04e868d08d2 0x2392034c0190002 0xddc18b8d0d0aba 0x197c0bf8567010e) (w 0x2ddc1a7815107ee 0x4143ae87bf1962 0x1d3c6de87810f46 0x4c4d683b1079a))))) (q (q (q (q (w 0x12243b884270332 0x27d412584af094a 0x274034852b1a12 0x150c34d84430842) (w 0x207c4ae88290ec6 0x25f45df88271386 0x102c225803501e2 0x19ec34e881d0cb6)) (q (w 0x45ab868d08d2 0x1a66dd81290032 0x21e33d84ab0145 0x3822051c15511fd) (w 0x28c1a780fb0e5e 0xd341be808711ba 0x11a4225803512fa 0xedc32d840b0d1a))) (q (q (w 0x26e40348a15085e 0x1a7440e840b103e 0x2d5c34684690cf6 0x1a66dd80190002) (w 0x21e44484bd09f1 0x23fc47d8c9511ed 0x1e8c1be8caf11ea 0x1bb470483d50e5e)) (q (w 0xd3c07d86ab0d66 0x25f404387c716ee 0x196c205844b006a 0x11a433d869d103a) (w 0x128c00c8b570d1a 0x34244444087876e 0x285421780870147 0x2cc06d80cf01be)))) (q (q (q (w 0x270c40f89b900d2 0x102c0008dbb104e 0x11a433d80190d3a 0x15541de40018d1a) (w 0x1cd200cc95d1372 0x646482ef0002 0x1a66bc8b2102c1 0x18ca000c2f50001)) (q (w 0x14c00640878bfa 0x7dc3b587b4820b 0x235c19989fe82a3 0x43c4c7813f090e) (w 0x8740a241558386 0x227c243873314c2 0x5560e181551162 0x5fe08781bd027d))) (q (q (w 0x864125c2a90f75 0x22c444f873314c2 0x554361899902fe 0x22a40878a7282ab) (w 0x31fa0aac155119e 0xb2456f83330d8a 0xd3646482198552 0x36c42cc43b18166)) (q (w 0x2f443d43d58b72 0x77466e44f9912e 0x23143a5ca6114e6 0x14040aa88a30762) (w 0x405984e509de 0x227c50488b282ab 0x1a2e34589268763 0x1d2a1a6c34d0761)))))) (q (q (q (q (q (w 0x326446c474b8166 0x12523a7c8d7118a 0x22cc4408c99017a 0x2cc3a7874b1162) (w 0x233c34588a88e97 0x14040aa834d0e96 0x556059800109de 0x7e416e835f1201)) (q (w 0xd3615482c90666 0x1a2e0e18487027d 0x23223a5c5bf1a61 0xeac30b474f869a) (w 0x107e33a8703083e 0x28aa3a9cad10c69 0x23f23aec2a91056 0x2b400647718002))) (q (q (w 0xc3c3bac5590cea 0xd0c4a88ba50402 0xb246b887390496 0x29840ee82a915be) (w 0x38a41d7887e8687 0x2cc3b883431932 0x2eec27888b08687 0xebe4a1892509f2)) (q (w 0x28b444d80bd10fd 0x1e4605982d1172a 0x8042ac8a75083d 0x1e14125870b1702) (w 0x38a45118a0d19da 0x2b7c0ee87910fc6 0x35c41a183af14c2 0x422184210552)))) (q (q (q (w 0x235a125c4e50166 0xd0e46280010cca 0xac4381896b032d 0x347c38582010cda) (w 0x2f0c16f8a0b045a 0x38c4035810f1c66 0x233c278889f06c2 0x235c46d88c50686)) (q (w 0x13940aa874f0496 0x28aa035c0010166 0x336447f41559b42 0xccc0fc82dd068a) (w 0x2cc15482c91412 0x228c5d284d8832f 0x102c3618b8d0e72 0x3c41548a6103ba))) (q (q (w 0x3522125c6e5172a 0x156433a82c30752 0x36fc38986a30b72 0xaa421086ab11fe) (w 0x3408c88808587 0x12541a280bd174a 0x28ac1618b770dd6 0x7746b884430496)) (q (w 0x1f5c423819714c2 0x1b945ca80f112ae 0x223a125c6910166 0xb0e5cb84bd0962) (w 0xd0e44c8d09124d 0xebe4408d091151 0x107e44780bd10e5 0x333c44a862906ed))))) (q (q (q (q (w 0x28ac20f8d091482 0xd141ae86ed075e 0x36fc52881f905ba 0x65c12582c30686) (w 0x150c4b187e5108e 0x1f643e8865b0fae 0x77418b80f112ae 0x1dc453082c9172a)) (q (w 0x1b9403580b30552 0x1dd2035c8c90d22 0x28345d282dd0402 0x7743c887e31446) (w 0x35c41a68a6115be 0x1ac46480b30552 0x220405e886480d7 0x92e07a8b8c832f))) (q (q (w 0xd74362833313f5 0x342425989ba8587 0x197c11b43438816 0xb1438443af87b2) (w 0x1ab419589d4892b 0x286441c8c828c53 0x26843e187cb09ca 0x2e12384c4bd13c6)) (q (w 0x298419981dd1456 0x1d3e15480db191a 0x1e462058b8d1145 0xd443768493075d) (w 0xddc0be818116ee 0x150c3b1895d108e 0x67c3ec87d10fae 0x2d241d889a10eae)))) (q (q (q (w 0xd143c8887d125e 0xccc12881f905ba 0xb2410c81cd062e 0x110c6b88a0914c2) (w 0x1a44372874f0552 0x99c02481248433 0xccc0fc82dd0586 0x110c024c2c50552)) (q (w 0x336c45142c381a6 0xebe078840b171a 0x1acc2fe85fb1889 0x2ddc1a886ed0cbe) (w 0x1f443eb895d108e 0x36fc280887912ae 0x1a4443e887510ca 0x1ecc04280708763))) (q (q (w 0xedc1d284c10e8a 0x1bb4249826107b2 0x4b40be8181085e 0x1d543b189b9108e) (w 0x1d5c3ec87d10fae 0x102c280819f1342 0x1c4c24540858d22 0xec404288a2876f)) (q (w 0x4940168ba5068a 0x14e40e683af19b6 0x34c07282c3156a 0x1ac22180f10432) (w 0x8663b8874f02be 0xb840ff8a771729 0x86615486e50432 0x2402024c0d30091)))))))))) (q (w 0xebe5d282c3941a 0x2ad40eb8cdb024a 0x39406984430092 0xd3406980e509fe) (w 0x126154874f0432 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66527433515093),(2,31240913371237018213345782707001623060757407244294),(11,572010483016966175),(12,8458052038247732569181269674049613),(23,959350843269857414),(32,126457663250575),(36,30409761938189399442012775913620152372),(52,76775645023141753464930473),(53,3712099416264220234071442211635221),(59,4422080338314117699579800034803847),(62,4503234736435614099234905578946695),(63,1040432130579153043),(64,544748932320315260028465684628),(65,113260906135695),(66,11602052050421992335925708759694030196936720678918),(67,111225861386506744799559727),(79,824253300950163609),(80,8486529194685113376822),(81,12987210459258892771413),(87,1121523314164293729),(88,968373436022988947),(90,77380661434362018496241847),(91,6494015113553259995281),(95,139650191573113),(97,846786653651262990050518097927),(101,100615582834718),(121,1491065),(124,26296165952668867930267652),(130,761192459464155268),(141,968373436358566035),(147,7896021713497137275014),(149,77380661380311127124451497),(166,5152328797761643523430703074508974),(168,222852783928999253625931096070),(169,1270082716897075218),(170,824258248953766039),(171,1031423831812767798),(176,1071983720276615337),(180,5192928280497164641398677627412630),(191,8302007711304795758740),(202,6715425574331791884309),(203,5829873772402676318229),(206,240188780625134525140777033757),(223,68010268423848631332905102),(226,1843241),(231,881448370657337264749968433157),(250,7261949424761318277199185171636231),(260,314474553079800153585719427120),(264,7261394825205866787613916289900581),(276,220455974060076),(283,484581366410975945541715262895598315356196),(284,107598678058756990325727277),(286,314474553264290111771061502000),(290,14093884498192760496183),(291,125355601207437),(293,38388006855147505152417817),(298,26125390024826175387184786943403835493996145197060),(302,13577312602188096593959),(305,128452426897000134244352014),(315,326710787595978910934708934924408722735250),(321,1121515609998917656),(323,16644489257),(326,119311306784792),(338,1022576255735541137062188507191),(339,51083019552978133012594820),(352,38387564200851427920691238),(353,105015642783870),(383,14093884494344268259387),(385,19042574141505591390339090),(386,53803065722096053100396568),(387,130870721258093759498174490),(400,14020088509750529450013),(404,37782252628212985899728942),(409,103915996954781),(411,139100905914525),(417,314471832406320128971765948436),(420,12215107647),(424,14093884494344268242975),(426,14093884498192558907423),(437,108505778346419773464436837),(438,4686035998007800537158),(447,17531416839961858464342022),(451,8560320698775009263749),(460,8781695141205171814550),(466,224306412503116),(471,824258249154945150),(472,12505384419298785470866244852274282370350319062025451734237206),(475,77682819084256840097890456),(476,12080840825),(477,703177750449056501326776868884),(478,59157542118927522824365464420080042061),(483,887303695062114436),(488,117657945423925),(490,75264155684703894810968198),(491,59490092511740755843565005894603890720),(503,9371954918371362455710),(514,8191327264458147291289),(519,56494542830464644668688735767208443908),(527,8264843990133075779605),(533,12544200349672429617172),(536,63140865368410444705342629295335899156),(537,224854020571180),(548,1040432131384615062),(550,12617996333166656798742),(553,9408812373322977894598),(556,14966907031),(580,614085967227608350223638904980),(584,855784545856987271),(586,626455393059973521956687487112),(588,3449173),(589,126035018123768025208995866),(590,136903694557286),(609,116556621946973),(620,824246153117745284),(629,106389051208818866430148639),(630,92919001325584),(636,9150287705672744869909),(639,6752310064630167912580),(641,38084705520614419095715870),(642,38084668604606074516504606),(646,77380144799408473029337248),(649,9445881516150522241214),(668,1031427681043259561),(670,1490985),(673,3547457),(675,9408924968811891458255),(678,77380144799411770892746909),(679,9445746397715736297553),(686,68915524041597745390977052),(687,517285692445250616277695290870702271012946),(689,139104932864215),(692,881451091183207301929778053156),(694,128106796458149),(708,59487456041162078251922754660907933734),(711,9408961004756541432034),(712,1153058409375604889),(739,1117020816129425449),(749,37480722248671019093557292),(755,9335097462319832735908),(769,2352999701897524548000900513529876),(774,77380661434357069687201961),(781,7768477345497524286961957582069845),(785,12987070831177568550941),(787,1044931881915957381),(788,314474553190390535588659044372),(790,1040457421158785193),(797,77380587633869978248642737),(801,309514329740854972839673200669),(803,6235720160275651002503),(813,3383639),(814,71939646596761015184359593),(817,136904567357609),(818,140204444491929),(819,127243944051482240049889330),(837,9187491944945446731924),(848,1121528813937500376),(863,1017933926738911410),(866,105015642783903),(868,14020097521899197530172),(871,824256598411124871),(883,115457101795695841048797263),(886,1720444884026638398),(887,9150553435095270621214),(888,972895731307806868),(900,12806452330346771491095261036152621006356920337052638428446740),(912,213856219611140),(913,6678527591935158329478),(914,216055242866692),(915,218254266122244),(916,127243722573444371188432916),(917,213858904293420),(918,17531416866987303042596868),(919,224851335888900),(920,27203708975702417130758148),(921,136904768757913),(922,1245305),(923,8191327264458348617881),(924,9298019300196190748820),(926,3252489),(927,636377351706831180215142916232),(928,2400525),(930,3350799),(931,3547409),(932,15717068780756244143063044),(933,1148554809546907817),(934,16321605477540953080250372),(936,824242854582960260),(937,13023910283276955811888),(938,3547417),(939,103367511432038389324652566),(941,67103352950438941372235908),(942,6752323575429251391636),(943,3547421),(944,933445177517486532621052477519),(945,3547423),(947,8449424030210530001028),(948,103915929854108),(949,3252519),(950,3350823),(952,136346421878869),(953,1139542110049312935),(954,75566350255106811522760836),(955,1148518521837527190),(956,222109872152620),(957,990910129817165977),(958,213861052039244),(959,855784546058444950),(960,216060075294796),(961,220458121805900),(962,9408965508355497320620),(963,106390084249006641569767455),(964,8117526774614708363397),(965,2140029502323630850052),(967,2941239),(968,47757255910770912399106070),(969,126035018231867610875183154),(970,1040435979809554582),(971,103367843446410118131081241),(973,117661570228361),(974,100617260679231),(975,3187015),(977,3763541157889266212870),(979,3252551),(981,3318087),(982,3318097),(983,3763487110841554223108),(984,38388006967746293205008422),(985,314466089676631058704939343894),(987,8412530547011919970441),(988,14020088513050473963580),(992,77380587633869427754893516),(994,117659019165721),(995,1720444885033213983),(997,3514709),(999,2535588435189964738085235238404156),(1003,3514711),(1005,1080968925809049744),(1006,968374537145335961),(1007,8032775075259130267323151549841452),(1008,881448370989392170525762625604),(1009,1148555905836744852),(1013,136904768168020),(1014,824256599015235647),(1017,8449469073905264353437),(1018,3449189),(1019,3481957),(1021,2535603293493525574025291447631910),(1023,3449191),(1024,3481959),(1026,1783495277937418316),(1027,2576175540340474259280834415018016),(1028,972865490711109768),(1029,972894629648474259),(1032,3481969),(1033,1148518522240204950),(1034,124826092412252981700476978),(1035,125358553636981),(1036,139648178307193),(1037,5192928284427612468745114502856852),(1040,38388007003775639376035900),(1041,139650191056927),(1042,77076068480927015890034836),(1046,824258248953725061),(1048,69823731201487537983512728),(1049,131956697145449),(1054,3137905),(1055,4482704705576210023342435077455894),(1064,2576175540341064627155385100779568),(1076,210466129132569437224426446854),(1115,6678405983748827086872),(1118,107600485893723258083909730),(1122,810733705034899477),(1123,1474681),(1125,140204444491991),(1128,8412526029114077519893),(1129,631416522170802078854182805652),(1130,1153060604975915181),(1167,115457101809206640602046526),(1177,8560104494653659881605),(1187,103366958043227526810714191),(1188,1008923978503233625),(1189,689131017068421254),(1190,138001327235220),(1191,99517413433477),(1192,104465887043734),(1193,846776247090651269),(1194,14093884498194169839678),(1195,103367511432038939215175702),(1196,6383316631413488566420),(1197,1720444882952806462),(1198,3416421),(1199,13171484235866900856880),(1200,14093884496544566927454),(1201,3416445),(1202,3121505),(1203,2535603292888878138225496202870816),(1204,309521885785522518650746675232),(1206,1071984270166614182),(1207,519972560685230351204675234091710829395999),(1208,1153061708313116883),(1209,544759509646406076895413289100),(1210,9445881522748665798861),(1211,1148536116774953113),(1212,815235655194001542),(1213,99516071190662),(1214,3383679),(1215,3137917),(1216,14056991008397483294782),(1217,38388006981251043833643039),(1218,56826191963905616159858828),(1219,87421443301508),(1220,3121521),(1221,2535603292889062664220725840937040),(1222,1148557009912430812),(1224,108203214782563847118823494),(1225,136903761535060),(1226,119307280253012),(1227,119305065365528),(1228,119307280253024),(1229,119305065463832),(1230,14130750960895399886936),(1231,8117540287063797440665),(1232,2393611563733162676467502080507924),(1233,309519165702405850142901403680),(1234,75264118773202451481403598),(1235,1153061709319733436),(1236,13023824702788266934294),(1237,2576168112700718175857000131002400),(1240,19608344260406572436277187413438677014),(1241,1148518521434792086),(1242,140204444623064),(1243,1148518522240098454),(1244,3416405),(1246,945889557857576023181557948438),(1247,2393564522011669832017055712854048),(1248,8560329705973257527465),(1249,3514721),(1250,309519165997544756920166334510),(1251,14130642861308592652320),(1252,1148557009912430780),(1253,837769048171552933),(1254,1720444884831944759),(1255,314470925933343354736590848032),(1257,8412724170455587283040),(1258,2535603292888140214412753074626580),(1259,689132662241525788),(1260,5866771764703841648776),(1261,999917878961823879),(1263,117108257234996),(1264,84122639433780),(1265,102763306749625409193877524),(1266,3023207),(1267,9150274193224595308596),(1268,1153060608666992819),(1269,3320765255823988736044),(1270,824256599686299783),(1271,103366241001619),(1272,117110606307475),(1273,117110136283270),(1276,59848580340445931772117127),(1278,9335025395928627650708),(1279,103366375415956),(1280,105015844151461),(1281,119307280253014),(1282,103065206253218178899132484),(1283,8781695141206178586793),(1284,1139511323186667668),(1285,855784546259771542),(1286,140200551833772),(1287,140204713124072),(1288,725165861937872926),(1289,3449209),(1291,8302007728899599098006),(1292,3383655),(1293,8486358058452854882472),(1294,8191327264456335212694),(1297,1148518522441531542),(1298,118207768879236),(1299,703187724824897537175839735820),(1300,824242854582861956),(1301,100615582834820),(1302,9371635123209427206198),(1303,7969952790685863182469),(1304,349852481295347461224344842026364049948844),(1305,1715941285405900855),(1306,2576175541550174941234547688718396),(1307,23576857594774246954082331),(1308,7969754636151019479173),(1309,1135039063399112876),(1310,6235720159176139391109),(1311,314470926191642825358326612016),(1312,86871619936289),(1313,3449175),(1314,3137879),(1315,1153061709319880926),(1316,3320765255821304053764),(1317,14020592917858611003484),(1318,3137895),(1319,76171182140357687318487176),(1320,139100905971886),(1321,77682818922115706425475220),(1322,76471236595698683505442950),(1323,2535603292888472296343975930331168),(1324,2535603292888472287334577115463712),(1325,9261116804849248575636),(1327,63145550647122476797166260155119534116),(1328,100617461989524),(1329,103367843486943064869191750),(1330,12986944727638820388881),(1331,9187523506980572004504),(1332,9187523506980437295191),(1333,725163659088871452),(1334,846786653651262990050518294547),(1335,2576168112700238546999185020272672),(1336,12215058553),(1339,99516339626118),(1340,1126024165750956215),(1341,3121495),(1343,1843368),(1344,1139511323186667653),(1345,1121523858617827352),(1346,140754200305877),(1347,2535588435190149223542019976560672),(1348,314474552895283167754157989920),(1349,136905372786913),(1350,314466089824209518745889587232),(1351,841837009926003066741935742996),(1352,9445818464106941382829),(1353,1153061709319880894),(1354,140204578291884),(1355,9335137994714465509540),(1356,106389641527148872540094481),(1358,15348632374980956061728),(1359,3121493),(1360,7708157486397560741648699153154068),(1361,131956697178221),(1363,855784546192687254),(1365,127005875298344),(1366,139650795937950),(1367,1121523316177813670),(1368,1490969),(1369,12544457057050414456900),(1370,103366375415972),(1371,99517815898244),(1372,972869339471618183),(1373,1031424932129906845),(1374,130306356584580),(1375,1376281),(1376,1245237),(1377,314474552157359355011298205716),(1378,309521886043754414385807376404),(1379,963857191877664901),(1380,940942028867007175288410374204),(1381,3121509),(1382,14020088509750529646652),(1383,126035128795223068785541180),(1385,279807093712985204193801535505),(1386,99515734925349),(1387,1157565308677881968),(1388,1157562001888608368),(1389,85767611424789),(1390,103366375415941),(1391,99517749108884),(1392,1376408),(1393,139104932995304),(1394,79172421296209),(1395,9335097462319832473764),(1396,12618144956902162473030),(1397,1245239),(1398,8302007728900404797638),(1399,1245225),(1400,117112149426308),(1401,968374535333134468),(1402,136904768676053),(1403,108312969494662),(1404,1711436586065690677),(1405,9408965508355497320607),(1406,62870636653085369849487502),(1407,1126024165952250003),(1409,1376311),(1410,1491112),(1411,1376309),(1412,136904768675993),(1413,62870046267194771252543621),(1414,38388006850642804537008153),(1415,139650191573045),(1416,136904768659609),(1417,1026924081684324520),(1418,1490997),(1419,138550679928885),(1420,7969709596305985249416),(1421,109413689344135),(1422,114852565098911132782731356),(1423,53199193175658590463164552),(1424,1144046262788087982),(1425,7969961814378463568008),(1426,68916630855267512113897604),(1427,2576175538225075449395465706487852),(1428,761192459464155270),(1430,8781695141208258961583),(1431,11806425148020893155345),(1432,959367338091905177),(1433,138553766912117),(1434,129359674934286682879205468),(1435,7969808689242353901701),(1436,38388006855147505353941023),(1437,108203399286036679835312198),(1438,65288746569249658001080455),(1439,309521885785468468857410125844),(1440,703177750965524787600768081940),(1441,69520245214845787398537369),(1442,66498890031610683836121220),(1443,1040455769877504071),(1445,972865490711134341),(1446,846776246755106969),(1448,1040432131183337631),(1449,100615380787239),(1450,2454463750953809599534917992726550),(1452,75564874335441879613825181),(1453,7969952822025031950489),(1454,38388007003775639510253630),(1455,1013431976379195542),(1456,896316943107244164),(1458,103366240837765),(1459,855784546662260883),(1460,9445872513900143747260),(1461,1035945576267300947),(1462,12581242475301330321500),(1463,124807187701924),(1464,124806717800596),(1465,968391031027835033),(1466,1040432131183132807),(1467,1720444884831887391),(1468,1144019321397559454),(1469,1135011021691650204),(1470,1031423832416747653),(1471,5829873758661465792597),(1472,131403921899695),(1473,9445881522744773197999),(1474,100617462079638),(1475,9335183005420965167254),(1476,108203214782563847118823462),(1477,76775202085084813036077206),(1478,38388006855147505152417814),(1479,963870386419851397),(1480,314470925933343354736590790688),(1481,1080961229026295973),(1482,1144014922813980820),(1483,14020097521899197399100),(1484,9445881522745175892149),(1485,6494006103054195196039),(1486,8338788611661828890771),(1487,1153058401858355224),(1488,954848893111279751),(1489,1148544910854865071),(1490,104465887043719),(1491,102763306749625409194074141),(1492,7969952822021810364549),(1493,140754200305817),(1494,7969817686545936883860),(1495,98966247473193),(1496,1135007172124975158),(1497,9445881516150320775340),(1498,1135033560404377661),(1499,16912711741),(1500,1148518522240098457),(1501,1148518522441425049),(1502,14093884496544566927422),(1504,42540427933789595742189732397735125202),(1506,128452648465125391567962148),(1507,103366241173637),(1508,1747442840008957956),(1509,564567155771003225575670390932),(1511,140754200223957),(1512,1153061709319749822),(1513,1837530776884428881),(1514,111225344864159682825683021),(1515,77078245219249011094184093),(1516,314472436869243447634991497248),(1517,106389051204313617334009887),(1518,21103847432788343848839105142306635796),(1519,1148540514956067020),(1520,1026918033095172228),(1521,125358017388709),(1522,8117540287063797440669),(1523,1148557009912176828),(1524,8117540287063797440645),(1525,13208440776058035019846),(1526,435807185773826451725500874887),(1527,106389641527145573804253216),(1528,106390084249003342833516576),(1529,14020097521898996146236),(1530,1032479775865302696979031826468),(1531,1711436585662906427),(1532,118209782145156),(1533,4132476041012858945552),(1534,1148557009375576286),(1535,1148557008301383839),(1537,108203214755541699463929863),(1539,77380661380308928101482672),(1540,107598678076773038438522948),(1541,631425591586668718407550746814),(1543,59155838735760513194089333094957686852),(1544,67704494910301063121977368),(1545,9408924972660920205478),(1546,972895727079120967),(1547,1720444884563640379),(1548,9408979020803646873781),(1550,179776191578188),(1552,8892375605650314944687),(1553,1148557009375109293),(1554,14020376746176210174044),(1555,8191327264458147291268),(1557,314470019275912684102266372134),(1558,8781690634858913194150),(1559,309519165813126866775161995317),(1560,37783433336941040001228877),(1561,104465887043750),(1562,8412688192243149996164),(1563,1026939476591943827),(1564,9372080983420290474079),(1565,8412562074958963245224),(1566,1085494517078286505),(1567,75264524642103917297320087),(1568,77380587633869974691815598),(1569,2576175539736011349473519827648544),(1570,484581366593525060521805575663115454234660),(1571,314471832406347149468475039769),(1572,14093884496544365264951),(1573,1121517267924459668),(1574,1148536114761842847),(1575,77380661434349921385226408),(1576,106390084249006641368006681),(1577,17181909081),(1578,138000857333908),(1579,8523368657784918950023),(1580,72845455265533976401526924),(1581,14020088509751603462235),(1582,2352999702804366491168061698342932),(1583,77380661420845722727334094),(1584,5192923331759285186911614091829302),(1585,8523395679932774531204),(1586,14093884498194169970782),(1587,66498484090639526938181777),(1588,77078356174455570743861416),(1589,959366238379032733),(1590,1148554810352271576),(1591,1144046262788169902),(1592,102763306749625409193877529),(1593,132503634845865),(1594,130307430326404),(1595,1468220762757849127),(1596,107900909459610304393134148),(1597,108203214755541699263078479),(1598,7674638256168252850309),(1600,1148538315999994054),(1602,140754200223897),(1604,1139511323186667673),(1605,515044718053547161499015979150),(1606,846776247694631065),(1608,139104932864216),(1609,140204444491992),(1610,9335178533710396661980),(1611,100617462005910),(1612,139104932864153),(1613,7969817696441138839687),(1614,2393564522011669832017055712542742),(1615,7969808679346279424133),(1616,139104932995288),(1617,7969961822626344386713),(1618,126458804101254),(1619,69521204589670402033369222),(1620,111225344855152483302244369),(1621,1035946675980648595),(1622,972864940955279495),(1623,14093884491596093440062),(1624,14093884491596093464607),(1625,1049447026616762533),(1626,2535588436701712375976671587041316),(1627,972865490711117959),(1628,170160791926406762045179126039182974386198),(1631,972895731106242695),(1632,8412530547011919970436),(1634,4605276766547374598339218445303158230772858924),(1635,990912328840544404),(1636,8892375604550803300525),(1637,140754200436967),(1638,9187550532977523703905),(1639,12986944725439730024479),(1640,279808000370424894123485380652),(1641,140754200436965),(1642,140204444623077),(1643,52896666541324006669254792),(1645,824246153117843588),(1646,100615985488004),(1647,972895731307823254),(1648,9187519006128649724039),(1649,139104932995301),(1650,1121527164602982497),(1651,140754200355045),(1652,14130714927699797540944),(1653,314473646385435442613838397520),(1654,9445881505702342967468),(1655,1035925232349929606),(1656,13245334269154263154750),(1657,1031423832416821381),(1658,7969961830873688367239),(1659,13577312605488242360337),(1660,107598678099293235598630948),(1661,990910679573217413),(1662,1135037410910355612),(1663,106389051208817216625811481),(1664,106390084249006641502658592),(1665,887312492832915590),(1666,66498779337639292866560134),(1667,12544222866020157857817),(1668,12987079838376353505309),(1669,2393564521407059343750801230389277),(1670,1031427680908943508),(1671,9445881521099398504670),(1672,14020097521899197399069),(1673,9408879933364501004454),(1674,9445881514501254660255),(1675,9335178538108174377117),(1676,972895731106570390),(1677,1121518367436087446),(1678,434217),(1679,6235715653377287422097),(1680,1148557009912316094),(1681,972894631594926228),(1682,9408879927867479834831),(1683,9408960992110882447510),(1684,12986944728738600517663),(1685,16711876713),(1686,1720444885033271351),(1687,1544804499565822007),(1688,140204444549345),(1689,999917878962176135),(1690,1121518367436087431),(1691,972895728220299359),(1692,77077839584536372819968158),(1693,140754200436905),(1694,140754200338601),(1695,9335025395928627650713),(1698,999919528296767623),(1699,1121528813467664553),(1701,136904701575337),(1702,14020088509751603462197),(1703,15790975940827720417333),(1704,69521425955105635693084806),(1705,106389641527145573938094097),(1706,999919528296767638),(1707,1031423831812808851),(1708,100616455241875),(1709,8560329682331811217544),(1710,140204713124056),(1711,140754200207513),(1712,140204444623080),(1713,126457663250599),(1714,1040432131183288470),(1715,959366238378950809),(1716,972885831676248197),(1717,14093884494345342246999),(1718,9371954918370355814558),(1719,139104932995303),(1720,1031424932129874068),(1721,1121528813736091801),(1722,1031427681311695017),(1723,1085494515534733448),(1724,1040457421293019305),(1725,959367338091905181),(1726,2576175540340953888138649257287712),(1727,86871083065377),(1728,1842018980395655174),(1729,1032479775975951629076266516540),(1731,9445881522748464226476),(1732,38386900045993434027507756),(1733,9445872513898734149806),(1734,106389936675054052161806368),(1735,6973648475517619445893),(1736,9408852905718818726041),(1737,596759038729728526199278665860),(1738,309521886338924840862032855069),(1739,1031423832416788613),(1740,9187437930889862357145),(1741,289955472827329395325251849783807281266776),(1742,959366238378991749),(1743,968374537145360519),(1744,824258248953766021),(1745,8560104494653659848837),(1746,116010624778388),(1747,9335097462319832539309),(1748,1148557009375518910),(1749,1121523315238051993),(1750,140204444623017),(1751,14093884498193632993367),(1753,6752269527285920596103),(1754,1121528813870293145),(1755,140204444623079),(1756,13245334269153927553118),(1757,1376377),(1759,139104932995241),(1760,1126026365982359730),(1761,9445881521098123042975),(1762,136354877857879),(1763,1148557008368713906),(1765,8560113501852780404871),(1766,255042852133805447216663412740),(1767,7969961813278951940243),(1768,68916889244808478203216004),(1769,123709689569425),(1770,1144031963700273247),(1771,131947905556497),(1772,8265145769249180598430),(1773,76776087826070365852573849),(1774,977398225181523992),(1775,277325772619590373231051546670),(1776,14093884498193834369118),(1777,34155475169369098174210092),(1778,8560113505701406646407),(1779,63477898215840277688793395428265082942),(1780,855784546662342809),(1782,108203399286036679835312166),(1783,7748766872050815147554488925798438),(1784,240189082819664412155060797484),(1785,116561924366473),(1788,815235655193903236),(1789,59243416400319521383055493),(1790,1148517421049888798),(1792,63477898354499234011857771059120758878),(1793,8560329705973257527431),(1795,13577312604388730724423),(1796,1010274529158647972564272996414),(1797,1783494178157273166),(1799,631424986090556572836222460054),(1802,9408870902524001067156),(1806,855784545655709831),(1807,54709649410832983379918876),(1814,9408924972108949561510),(1815,1085493419445690537),(1818,107598678076773038438522916),(1819,1148522920823586975)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753261,get4 s2753261 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753261 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14045bb8a450ead 0x156433a86ab1146 0x8661548d710d22 0x166c38988310741) (w 0x8642dc86a30d4e 0x110c2108125015a 0xf64524421981e2 0x10bc3768011028e)) (q (w 0x211c096817d0302 0x1f5c3aa87631372 0x12ec25687d90fa2 0x67c04289a10eae) (w 0x86401688a30a02 0x1e4452883b11702 0xd1416d86c50e72 0x35c407886910816))) (q (q (w 0x7341548adf0592 0x1dc4024875d14c2 0x296c3ba401180d6 0xb74042c1f90402) (w 0xb240ee8011174a 0x461548d7114c2 0x4b6052811312f1 0x51e16d8d8f0d89)) (q (w 0x86620586291111 0x7e4528834d91fe 0x2b74563814705ba 0x44052812d01de) (w 0xaa403584430842 0x1c5c69d40118092 0x29c5c38674825b 0x14e407781d70ab2)))) (q (q (q (w 0xd345288add156a 0xb840ff8b9512f6 0x1b940088449170a 0x124154806b0842) (w 0x2b7c16182dc8023 0xb246b880850552 0xebc53081dd0552 0x25e2042c2a915be)) (q (w 0x51c09242c3814a 0x51e05282c301de 0x51c161cadd0019 0x51e05282a905ba) (w 0x23e434a87091111 0x240447f83170816 0x7e40f780f114a2 0x2140a382db0402))) (q (q (w 0x110c024801100d6 0x21405282c30842 0x44c07741478022 0x51c161c0a5000e) (w 0x440248421010a 0xb245288738810b 0x161412b8228828f 0x2fdc0a9865f0eb2)) (q (w 0x20e41bb81650d96 0x1f2c2a1875f1432 0x5e434a87cd0f86 0x24e40d384bd13c6) (w 0x21fc44d8945155a 0x54e11983450816 0x8a62df874b14cd 0x23fc20589d51111))))) (q (q (q (q (w 0x8a42ac86750d56 0x26c06780a702a6 0x26e15484430842 0x1f2c41c8aa30da1) (w 0x102c44484bd13c6 0x89c2e085bf11fe 0x90404d84ff0036 0xb141848a510462)) (q (w 0x51c0f78449062e 0xaa44a88b8505c2 0x8c45ce800c8137 0x2ad429c81d70ab2) (w 0x7fc0a3809b15ba 0x11244a88b8505c2 0x1dc40248011010a 0x4646482a900d6))) (q (q (w 0x36ca024c705134d 0x1e6c112406b836a 0x2c841f18231052e 0x16e44b689c104ea) (w 0xb84157867105c6 0x7dc3b587de810b 0x94c1428c3112c6 0x37841048ceb1082)) (q (w 0x2e24222838f0722 0x2a8c2fa836b17d6 0x324c47f89010d5a 0x23ec34a85551932) (w 0x23dc47c88f510da 0x1a9c2e085b90b7e 0x1194168820f0ee2 0x46008846b08ce)))) (q (q (q (w 0x3204dc5b90d45 0x36846ab81539b96 0x1a8c35387130916 0x23dc47f85bf03be) (w 0x19fc34188fd0886 0x2b9a114c4210002 0x8a4464425383b6 0x26243dc40118022)) (q (w 0x13bc69789568453 0xd36304859684af 0xebe1188a9517ad 0xec627881a51939) (w 0x183c32543d98202 0x124e52886d90522 0x26e44ae83bd1c11 0x3143f3865f0e5e))) (q (q (w 0x13bc30d8a8d0dd6 0xd2c1a18d0917b2 0x12ee0d684b30816 0x2cea260c05117d9) (w 0x16f42b944ff8bea 0xcf45a645dd8bba 0x2dbc57382308bfb 0x89c1328a511aea)) (q (w 0x41c00647098446 0x36c34586470e97 0x121c0de8a39037a 0xb2c65b81268e9f) (w 0x36c3a781c30d16 0x8743534127890e 0x121c0e180db028a 0xb2c65b8ab68e9f)))))) (q (q (q (q (q (w 0x121c0e180db1472 0x51465b87228eab 0x228c05981bd0596 0x1ab459c84bd158a) (w 0x102c48088891546 0x121c6a386650ab6 0x1d2a3aac75511fe 0x6f4059813f196e)) (q (w 0x2a8c45184bd158a 0x102c3568b391112 0x24042438d470ab6 0x1d540ee874f11fe) (w 0x1dc4008866511ba 0x1d5600888dc8e9f 0x12c42778a330d95 0x36c167831711ea))) (q (q (w 0x6cc52b47578d5a 0x27bc68f831710aa 0x95c32380f1001a 0x23d40da84b109de) (w 0x2ce43ab81dd1146 0x1d5434c874f0d5a 0x184c2c7475781b6 0xd8c381458f8b72)) (q (w 0x18cc45184e50be6 0x3e414283b112ae 0xef42b2801313d6 0x20444a386af085a) (w 0x205415284990fea 0x20bc41a88370cb6 0x2a8c47c86d10aaa 0x36b42c784b111f6)))) (q (q (q (w 0x19b4128890111ea 0xb2c18b83330542 0x156c20582cf16e2 0x1dc406d815f0d32) (w 0xebc27888a28ebb 0x3e42c789570666 0x15941be88f90aa6 0x12643fa842919f2)) (q (w 0x102c58e8ac5106a 0x1f44258815f0d32 0x6d4323476b97ea 0xab4278800d1146) (w 0xc5c07c82c912ae 0x10b421486d106fa 0x1fe43fb87cb106e 0x1f443b5865f0aca))) (q (q (w 0x12c447d8aa317ea 0x77448088f51b5a 0x1d5c3ae81cd03ae 0x1dc4205815f01b6) (w 0x1d5434c874f0ab6 0x191c391813c8eaf 0x40c25d47238596 0x23d412b80fd0977)) (q (w 0x89a3aec6991112 0x262c12083f309da 0x33342c785f30462 0x20542aa88f90b72) (w 0x1dae18b86d1105e 0x251c1d281f50e5d 0xfb46f141f58d32 0x8c431886330466))))) (q (q (q (q (w 0x16e4666858f0be6 0x1abc35881f511f2 0x31405c837b0ed6 0x126440889e30852) (w 0x20d441b865b1432 0xa8415586d1105e 0xb3c5b882cb062e 0x23ec25986990816)) (q (w 0x7d62ad8dad1546 0x20e43b5cbb70da1 0x222405989e30f96 0xa1413f8df08eeb) (w 0x18cc17e862307da 0x163c2f982311316 0x23e42a985b9199a 0x10a467c856506f6))) (q (q (w 0x2c7441a84990fea 0x203c3f384b30816 0x20dc3b5455397ea 0x154c32f85650fee) (w 0x1dd40fa81cd03ae 0x36b425988fb1546 0x1d74480888911ea 0x156c3b8840b0eae)) (q (w 0x4120fac7550e9e 0xaac646455380b2 0x23fa2c7c3330462 0x172c3e741f583ea) (w 0x15d42b984b106f2 0x49c5b8831711c6 0x23942df81df1a1a 0x49e06d840b0886)))) (q (q (q (w 0x1d9c00681071155 0x1d9c49846239672 0x1a2c65b8a390c46 0x36c24386650386) (w 0x16439f86a28c47 0x355c3238b71001a 0x284445485bf03be 0x1c8a323c0db1242)) (q (w 0x228c07881df036a 0x2ce4323825711ee 0x15ca12bc69901b6 0x2dc419c85751476) (w 0x16fc0ef8d0d19aa 0x188c12b88f71202 0x1dc400880db024e 0xaac67e412783ea))) (q (q (w 0x34345b882cb0ae6 0x95e47b81df0b7e 0x102c44886291261 0x18a655e85728c47) (w 0x188c323c5bf0e65 0xefc04846238cca 0x172c2bc8389078e 0xc5c12086d1053e)) (q (w 0x2dbc00681fb007e 0x4e439f82270446 0x335435386a30276 0x24042df80df019e) (w 0x12c421687cb1072 0x188c47b821911ea 0x102c21082570166 0x49e3b881f5024e))))))) (q (q (q (q (q (q (w 0x7d409381df11ed 0x36c19982ce824f 0x49e09388fe83eb 0x49e093867f11fd) (w 0xd2c5ec861b195d 0x23ec47c84b3035a 0x237447a84ef1112 0x206c16742198d22)) (q (w 0x17cc6eb8cf684af 0xd8c68f8a9310aa 0x4043f488a31022 0x139464e853301e2) (w 0x12cc0d6870504ae 0x23d444488fb1202 0x16e410c88dd0d32 0x29442fe840b0b82))) (q (q (w 0xf52080cc99059e 0x95e0fe822300a6 0x1c1412b82191201 0x32640808ae30d46) (w 0x110c1678b7114a2 0x80c00641018bfa 0x16e4353813b0446 0x17f46df82190407)) (q (w 0x1f212bc0df019e 0x13c462f88a30756 0x26e43f3853309ca 0x1c1435b842d0272) (w 0x3425981ad1aba 0x102c44488f51202 0x36fc10180b30d06 0x95c06f80cf0bfa)))) (q (q (q (w 0x40647b81011932 0xf5413580530449 0x32340fe86710b2e 0x3112101c33d0b1e) (w 0x290c35a86b3128e 0x2104421879312ba 0x323437682510542 0x17d41a5833d0b1e)) (q (w 0x734205821909de 0x155434c868303ae 0x2f9c2f689c88433 0x1a0c63c856684af) (w 0x186e34c8d0a8b1f 0x1346eb828b0115 0x1d0c39d885500e6 0x1c9c39287471a3e))) (q (q (w 0xe3c3f780f101fa 0x26fc64e85330722 0x228c1b18d2109ca 0x6b42c7837d0c36) (w 0x294444482510966 0x8644808257067a 0x1a64094820f0816 0x4040e681d711ba)) (q (w 0x36fc47d8c9911ea 0x1dc409388f90aaa 0x75c101404d8022 0x2e425d40738b72) (w 0x6b41a184ef193a 0x222447a89010966 0x16e4351870500e6 0x326446e8699009a))))) (q (q (q (q (w 0x49c080840b0886 0x13634180110ee2 0x2404444834311e9 0x32643418dbf04ae) (w 0x13405980db058a 0x1dc4093810103ae 0x15ca026c8f70022 0x22e1678b710daa)) (q (w 0x154c07ec1df0e11 0x16fc101cd570203 0x1360938771009a 0xa2c0f780b710a9) (w 0xdac4288b8904f2 0x16e447c85f50696 0x23ec33289010e66 0x25f45de40b79a8e))) (q (q (w 0x23e467c834b0fe2 0x199448087330b72 0x2dc0e68d4711f6 0x1ab46a388f71546) (w 0x1a6432386651202 0x23fc47a88dd0cfe 0x23d205bc46708ca 0x119c05b81279932)) (q (w 0x1363b88011009a 0x253205bcaeb11b9 0x2f44448d17067a 0x8d431942198166) (w 0x13400880b684af 0xf1409685ee8023 0xb3c2ba8573049a 0x1360ef85bf16e2)))) (q (q (q (w 0x15d42b980271579 0x1dcc1358220858b 0x2dc41678ccd14a2 0xb3c15589ca84d7) (w 0x154e19984bb8592 0x3272260c2950981 0x7cc2c2458f8342 0x174c4e2461b8bf2)) (q (w 0x4600888c88c47 0x132626484d70759 0x2cd226bca050851 0x10a426b87cb0cbe) (w 0x163a323c5cd0cfe 0x303c214458f89e2 0x20e436346b58d06 0x10a426b87cb0cbe))) (q (q (w 0x135e34185d706f6 0x124a36ac4871a8d 0x16f408043f987f2 0xae42b341019aae) (w 0x26e44ae8793085e 0xbcc43d42b98d0e 0x1c2617388ea8927 0x2e9c25e87cb1a9d)) (q (w 0x33408247238d0e 0x23740bf88a2820b 0x2ddc4804725890e 0x20bc4be80b30e4a) (w 0x1c9617383270f72 0xa8c1838003029d 0xdbc2fa8d890f46 0x18dc318828504fe)))))) (q (q (q (q (q (w 0x1e0c2a4875907d6 0x11444ab8e0709ca 0x41444440038816 0x3c40a18b4b027e) (w 0x14ac3e38a6b0006 0x102c0088723064e 0x2b1425184ab1202 0x17342438725167e)) (q (w 0x25f432d883b0816 0x1ee441b8811105e 0x21a001c011064e 0xc47d408784fe) (w 0xc35689008007 0x41656080108007 0x1c5c38680031581 0x1a44480414f8022))) (q (q (w 0x2120a7c70d029e 0xe3c4d842a38402 0x23fa183c69109fa 0x420a7c771029e) (w 0x53c47b454985e6 0x26442228960829f 0x25f424e86910bea 0x23ec3dc882f1432)) (q (w 0x240424ec4650d5a 0x23fc19387170e1a 0x443b8814f11ee 0xf5610083d4829f) (w 0x16fc31bc99b0d4d 0x1c9629580010a92 0x42393c6c50efd 0x1c940a74733962a)))) (q (q (q (w 0x6cc1fb414f8ee2 0x1c965c688a887ef 0x195c52b473b9252 0x1d0e1d881a50e7f) (w 0x1d1e5cb8a7b12ad 0x37543a188b50d22 0x102c221873b0962 0x1d3e17388e28e77)) (q (w 0x1d1e25884ef0e8d 0x1d561938687161e 0x1d5e348869911dd 0x1cec087874f0eaa) (w 0x4419386870e16 0xec4451473b81e2 0x1d66258840b0eab 0x1d0a3aec5b911f1))) (q (q (w 0x22f46ad474389e2 0x20d43fa875d0b9a 0x22b402c88ab0d96 0x1a543a188af001a) (w 0x12c43ac86570cb2 0x43c089810911ea 0x4419386870816 0x53c399873b01e2)) (q (w 0x1d1c480473b8ee2 0x1d66343832711ea 0x1a4434a82a31271 0x21a439447678886) (w 0x5c5cb8035106a 0xc9c343840b06da 0x23d4480836d8962 0x4416887670eb2))))) (q (q (q (q (w 0x28cc1b647298252 0x2c3c2778747172e 0x4a400883270d0e 0x1ca43a787570962) (w 0x1cec3b8814f0022 0xb8c379896c8e53 0x50a3a7c2011aca 0x1c8c10d8889036a)) (q (w 0x1a7c4518aa31366 0xe4447c47578e16 0x255c21684e7000a 0x20d432d849908a2) (w 0x23ec2e68d4d105e 0x1a1c1d887570e9e 0xb4438581290022 0x102c47a84b109ae))) (q (q (w 0x35344b28786800b 0x102c3ab8aa309e2 0x135e258870b0d0e 0x224a3abc4f11a51) (w 0x139460188ad11a6 0x1d5c3a680350896 0x270c21680b30176 0x20e432d8a190932)) (q (w 0x35341be882f106a 0x23ec2e686470e46 0x102c00284d70e9e 0x1c2c09480110d0e) (w 0x23dc47a84b105a2 0x135c3a788f8800b 0x4447a80050d2a 0x135e0d98ad2800b)))) (q (q (q (w 0x1cec39480050e65 0x2e22002c771029e 0xbcc439464799e2 0x1a1c1b687468e47) (w 0x73467c436d864e 0x1600281048e53 0xd0a130c26113d5 0x23fa39dc687018e)) (q (w 0x16e43a74005800a 0x1a9c00089988e8f 0x1400887230b7e 0x32a3a6c14f0ee2) (w 0xc9c25880f10e86 0x1084245840b0d0e 0x1d662df86a70886 0x293a3b5c1b51479))) (q (q (w 0x15cc00683c500b2 0x372c33882b10aea 0x10b400a82548eeb 0x1d8c4dc8d8306ee) (w 0x3fc35786b10a86 0x295c3f787e701f6 0x6943c383b10c86 0x26dc1a288a309e2)) (q (w 0x8cc0ed877505be 0x102c4808cd50eee 0x12c419385bf0d0e 0x53c3b880050eb2) (w 0x1d3417982d106da 0x110c210848b0022 0x1dc400285bf0d4e 0x1d1c47c4233829e)))))))) (q (q (q (q (q (q (q (w 0x1d6411986950ece 0x1dc4002814f0e9a 0x99410640058022 0x23fc0028732841b) (w 0x8ce23388f4800b 0x27aa002c14f000a 0x4f20a7c4b90956 0x1884562425589da)) (q (w 0x12c420586ad1b5e 0x26e44be87e70a62 0x12c4205842d0f86 0x211c70044ed89de) (w 0x18863ea87d71002 0x9165cb897f0489 0x174c2e687a50701 0x10b46a680c91b02))) (q (q (w 0x3fc4dc89631b06 0x13c43c387430fce 0x12c419386870816 0x1d0e1ae82e48d63) (w 0x34ea2a8c3ff0aa1 0x4123a6c771000a 0x1aa2001c8f70006 0x21fc49c84870b72)) (q (w 0x1d3400186910d2a 0xe00287711a7a 0xc3b8866510d9 0x1a5434c88e68007) (w 0xc5d5887c820b 0x441798771000a 0xdb6348836c8007 0xd840878a0b02d1)))) (q (q (q (w 0xdb4451890102d3 0x23ec47a886d0d62 0x1d3416880050022 0x23fc39985490006) (w 0x23dc2df86a88007 0xc9c24e436d9336 0x15261c88dcc893b 0x170424e8c931201)) (q (w 0x4235836d0d52 0x1dc400288f50022 0x23fc001846508ce 0xe4412c81508007) (w 0x32bc6f783071ad6 0x15542fa801917d6 0x44343820f0816 0x211c3ea88010fa2))) (q (q (w 0x1634889570fae 0x8c200cc3f30c69 0x32a20a8c295051e 0xaec00b42598516) (w 0x184c1b18a92860f 0x325433485dc86c7 0x12761a78cae86db 0x23d2309c28b139d)) (q (w 0x1dc400186b18e26 0x13bc38289008e67 0x1d3600187710e66 0x43c3acc2a311f1) (w 0x1dc400187050886 0x1dd62458d4a8ecf 0x110c210876710ee 0x143b880030e26))))) (q (q (q (q (w 0x6cc54c47678e9a 0x347c151885c8eff 0x1f54400810f1c02 0x299a3c1c7d7108e) (w 0x1d9c3c188d10b7e 0x4415a84430842 0xc3b887050e26 0x1a443a689570166)) (q (w 0xc38888fb1146 0x23ec3bf88dd0ee2 0x1dc438882bb002e 0x1f9400887330006) (w 0x1a443a689570cb6 0x1e0c3f2877e8577 0x21a401a844b0cb6 0x1a44205844302f2))) (q (q (w 0x214a3b3c8a30166 0x2cc3b388a11a3e 0x196c3f2877f01e2 0x1a4443480350896) (w 0xa8c0ca47678816 0x211c6f7876710ee 0x112c3ea87d71002 0xc1c43480350066)) (q (w 0xad4205844311f6 0xc3b887110e0a 0x44348874d0e66 0x23ea019c2bb01e2) (w 0x65600187710e22 0x60437683ed04c1 0xd3c3d983510646 0x98634881a5002e)))) (q (q (q (w 0x110c06586210eb1 0x98446e886d0d22 0xc3b88705032a 0x1ccc4d084a5095e) (w 0x1f5c42387d90ec6 0x1a1c348874d12ae 0x372a0cac0330022 0x50c34f8de5047e)) (q (w 0x110c3ac426180a6 0xaee3b880030e0a 0xa2c15887ed147d 0x1ac12a800d07e6) (w 0x32035c76b036a 0x1dac03580cd04c2 0x17d44448727036a 0x1ccc39d874d0576))) (q (q (w 0x21a035c7710022 0x1cbc219837d0bb6 0x10bc29b8bd307da 0x33143e187e5101a) (w 0x2f741918319095e 0xd3c07f80fb0c06 0x1a1c20581a5002e 0x1ccc00186c30022)) (q (w 0x228a07dc6910e9a 0x1d4c3bf406b80d6 0x21b2130c3f30516 0x23ec07d88dd00d6) (w 0xcc00187710e22 0x1c14480819501e2 0x4417387710006 0x23ea019c01105e6)))))) (q (q (q (q (q (w 0xc3b8806b9b7e 0x41798b9e81f7 0x65601987710022 0x9cc03a82af06cd) (w 0x12440ff89f905c2 0x95451e80cd001a 0x2ba402d81c1071a 0x3c4130862110aa)) (q (w 0x122c00288890bea 0x1a8c35288f70eba 0x110c21088dd1a7a 0x1a4437280330ee2) (w 0x1cec277852b01f6 0x441738011032a 0xae435586b4800b 0x152207dc9b912ba))) (q (q (w 0x1f9c2258bef17b6 0x13c434a840b0fa2 0x172c15e8cf8832b 0x3c43bb833f0dba) (w 0x257407d8427193a 0x102c05d80c9032a 0x1a542aa80110d0e 0x13c401980030d6e)) (q (w 0x149c62f40fb834a 0x128c3e083a70752 0x67444480fb18ba 0x5a445184f1034a) (w 0x1d7424589010d6e 0x1a94295809b11ee 0x2e7c6df8d3d0d46 0x110c21088dd00d6)))) (q (q (q (w 0x4434380010816 0x1401980030ee2 0x44173801105e6 0x113c0788e008007) (w 0x1a4432d8a1912fa 0x1bf41f38bd0800b 0x15ac4f440fb8d6e 0xb8a0b4c2cf0592)) (q (w 0x16bc490419584e2 0x25f46f7419d917e 0x17b437042559432 0x4ae2f2812a84e3) (w 0x2322139cb590461 0x183c32242b985e2 0xd9e31c8d868577 0x22ea1d4c1a7111d))) (q (q (w 0x17941b342b98572 0xfce1ad8e3686cf 0x19a435c8c210461 0x10be30b8a92884f) (w 0xa72252c95f19f1 0x26604c809104d2 0x9ca134c10f0285 0x9ce37085e90d8a)) (q (w 0xd0207dc0fb085d 0x8143a143418612 0x149e2fb8cd0885f 0x3672011c023078d) (w 0x11e439b43c78552 0x17961548d968bb7 0xdaa11ec68f0479 0x1a3c48f436b8b42))))) (q (q (q (q (w 0x18e623b89a48c43 0x1b9a0e7c683039d 0x19f42b446b58d1e 0xebe19983ae8ad3) (w 0x2c7236ec6811a99 0x1c1c30646e78cfa 0x186e34b861a8c1b 0xd0a1b3c63f06cd)) (q (w 0x2c03e434388ce 0x956347825480fb 0x180a31fc68d16a9 0x1a3c6f746038822) (w 0xef634183bc8dfb 0xf621fcc71507f1 0x11bc2c743d98d32 0x12962d084a48b1f))) (q (q (w 0x3312207c683081d 0xcf44f7472f8d22 0x34140038c748e67 0x1b84339843f0ade) (w 0xb3c26e82c90cda 0x2a1226ec33d01d2 0x6dc260456f8e26 0x1f61d5807c836f)) (q (w 0x163a260c4670c05 0x16e413540f581ea 0x9ce19b827284d7 0x240219bcc691201) (w 0xcdc2d8858f941e 0x272219bcb050572 0x31a45cc8a0d0bd2 0xaa43828b831436)))) (q (q (q (w 0xcdc15c89010c07 0x1cde2058c5c866f 0x1d0e17582f710d5 0xd6c620474d9176) (w 0xcde19b8b0486b7 0x2e94170811f1559 0x282461d88b7040e 0x1a0c1a18863067a)) (q (w 0x1d4e15486e510ea 0x22243acc6830685 0x1d9e644875d91ee 0x29c00647538ea6) (w 0x8c456e86b914f2 0x33845578a550ee6 0x33946d38b811642 0xbdc3a985b10aae))) (q (q (w 0x1d4e6b782a90dca 0xbdc4cd8c9111e9 0xae419b87530ee3 0x143f28d088ea7) (w 0x1d9e3b3886c8ee7 0x23ec44485a90ee5 0x338c47c886d1912 0x102c27782f70ece)) (q (w 0xcdc15c87530ee2 0x24ac3ac8892866f 0xcdc29e47539246 0x16e42c743379176) (w 0x23e42d080028eb3 0x163a035c06b11ee 0x1ae3ac806b0b7e 0x1a8c2c7c59f0005))))))) (q (q (q (q (q (q (w 0x1d9e03583368eb3 0x19a435c82530461 0x1c4c351427384e6 0x1dc617988c88d73) (w 0x17a426f83890af1 0x168447b827303b6 0xa8c39388f90456 0x36fc47d810f0ed6)) (q (w 0x1bc4fc800c84e7 0x4f451e8263019a 0xe341ca80f10afe 0x290c531844f0186) (w 0x7043d48843108a 0x1e044f586ed00b6 0xfb4312862f10aa 0x1cbc3f28ccf0efe))) (q (q (w 0xc642608c5d095e 0x5c0d2834f0646 0x23ec00182731146 0x10846df886d1112) (w 0x1b942c7840b0886 0x13bc34387710d22 0x18dc46488dd0e76 0x1d9c19b858f0ee2)) (q (w 0x299a037c8c905ce 0x1ae422184210252 0x4ec07e40c38b1e 0x3224515875d172a) (w 0x23744368da10d4e 0x283c06186371202 0x30e19b806f0b1e 0x36fc47c85a111f5)))) (q (q (q (w 0x1d7447b85fd00e6 0x80c15a80110886 0x1aa2101c58f10da 0xbb4101899b0d62) (w 0x163c03780c30ece 0x4ec1db406f866e 0x77c69e808b0d4e 0x140424e408b81fa)) (q (w 0x4ee17588e28187 0x2e7a101c23300dd 0x11ac23382030e26 0x49c436406f80de) (w 0x1be03788fc824f 0x1eba101c2f710f5 0x37ca131c5fb0bea 0x3f631680fd0bce))) (q (q (w 0x1adc1b1835b1b51 0x5640c843238e0e 0x2f417b88828323 0x327219bc0b31412) (w 0x218c34884ef0966 0x2824205833710fe 0x6c443143378166 0x107c19b835b835a)) (q (w 0x119c439433781e2 0xcdc5ca436388d6 0x1d341b180b31412 0x28a19bc06f0572) (w 0x1a44227865b0fca 0x102c2218dd51202 0x2e5408780f11912 0xae447a80a38166))))) (q (q (q (q (w 0x8cc582833700de 0xd8e10188c0866f 0x14f21c4c3351625 0x14f21cac705189e) (w 0x1a8c1ca81691732 0x1c1415c806f0166 0xd8c0b4c8bb066e 0x8146e283b086c7)) (q (w 0x283451182dd01e2 0x225c56f82310966 0x322415488b10712 0x1bc059840b1776) (w 0xcdc14384670572 0xe261b181691182 0xd8c1c48e15050d 0x2cc15c81691182))) (q (q (w 0x4ea0b4c33700de 0x5a449288bf18d2 0x180a1b1c3370572 0xd8c09d870519ce) (w 0x5a449288bf0572 0x2b6c436413b866e 0x222406388c882d3 0x4ee53f813a818f)) (q (w 0x1bc43680c11191 0xcde035813a8183 0xc13983071145 0x23d4063858f11ba) (w 0x30409d84210886 0xb9c19b86e500de 0x31e0608c991192 0x119c5cf87130465)))) (q (q (q (w 0x3060608129018e 0x4ec2c7842114d1 0x40c13186ec818f 0x1f9464e8a8d12fa) (w 0x2e468481ad0966 0x9ac0398889018a 0x2b8c47d85a111f2 0x13bc47b88dd0696)) (q (w 0x22c05180110d22 0x163c50788f500d6 0xad420584210886 0x30403780b30276) (w 0x1644436406b818e 0x304037858f0432 0x1ae09d806b0e26 0x1be43b80bd1125))) (q (q (w 0x1ac2358467024d 0x31cc0fc822480d7 0x1ce4ff833514a2 0x22e142827f0865) (w 0x23f2051ca510975 0xbb4475406b80d6 0x22742d788aa8183 0x31e6dd806a818b)) (q (w 0x1c1c6d4812b1419 0x24c42d189388207 0x4ae4e98922824f 0x28b209dc8c700d5) (w 0x40c40c82d11b42 0x12841d642198892 0x30643068d8707ce 0x49c6e38c230e0e)))))) (q (q (q (q (q (w 0x86615482190ab2 0x228463081a518b9 0xc8c33d82ef11c6 0x139403584690816) (w 0x4ec35b87071a1e 0x31c09d8219017e 0x2fa135c06b0002 0x4063813b0432)) (q (w 0xf843cd40bf80d6 0x110c0518d77187a 0x343c059813b018e 0x9ac05f86b70e0e) (w 0x21d42d18876817f 0x28617780a084d7 0x1ac0008219017e 0x282205fc13b018e))) (q (q (w 0x28a210cc863116e 0x166c58d82191b42 0x211c17d86ed0be6 0x13bc1a1844f0fae) (w 0x167c33d868d0816 0x3c403584690002 0x80416e83450892 0x21ca139c0c70552)) (q (w 0x2fc13982fb02aa 0x4ec063844900d6 0xec4259821882ab 0x42420f819705f6) (w 0x1b1461e803d001a 0x282456f80a300e6 0xb740aa80b3105a 0xaa4224820101e2)))) (q (q (q (w 0x42cf868d0816 0x1ac234813b018e 0x554079806a82ab 0x1d4c2d1889082ab) (w 0xd0c17d826b1912 0x1ac000812b0cf6 0x2f42d1855c8257 0x1be059826b00de)) (q (w 0x16c51581cb0911 0x1cc10b806f013e 0x20b45048adf0596 0x110c154812b0166) (w 0x167c34d84210d86 0x55405f813b018e 0x554050806b0002 0x2e12037c06b0002))) (q (q (w 0x294401380ef014a 0x29c429c8d71067a 0x1bc08081df152e 0x4ec063806b0842) (w 0x28639a806a80df 0x2fe47b85a311f1 0x2846d08a2b0892 0x4ec063806b0002)) (q (w 0x35dc3cd865c8143 0x3ca080c22f0c12 0xeb2050c06b0142 0x13543348b6907f2) (w 0x77c1b685dd098e 0x4ec03787150142 0x9d4034406f818e 0x10842ab80fc80d3))))) (q (q (q (q (w 0x77c03580010b3e 0x28606380a10276 0x31e47d85a711f1 0x284035806f0002) (w 0x2c1c5d788ba80d7 0x35420c89fc80df 0x3f601284408143 0x5640c48dd30121)) (q (w 0x8043a380848257 0xf5402289c0810b 0x136c1d6413b8b72 0x99c11841558996) (w 0x1b140ec8d5a8313 0x65e08f8119001a 0x4aa034c06902c1 0xb72095c0630372))) (q (q (w 0x17cc1a2859d0ce2 0x11344de895b071a 0x85e32d897d089e 0x21ec10cc5b91505) (w 0x1ac03787710772 0x99e1c183ac845f 0x2162dc80850d45 0x29b2135c411089d)) (q (w 0x2d1c22542738826 0x1fe084807e860f 0xc1e4ad83070dd9 0x1f6a017c0d1005d) (w 0x1d40484323955a 0xd0e1ff83ac866f 0xd8e115822d06c9 0x22fa1b2c5091a1d)))) (q (q (q (w 0xeb21b6c92505f2 0x29407643838bc6 0x23ec2d488f88713 0xede4ae8728872b) (w 0x11b447a43b9843e 0x636186818c87ab 0x12149c2930461 0x10fa002c9610cc2)) (q (w 0x43c5ca430d81c6 0x13c09e43e181c6 0x9ec14089ea809f 0x17dc1c7899084f7) (w 0x139c2548d8c8503 0x14cc2548bd287cf 0x37f446443f98a6e 0x222406e8d1e87ff))) (q (q (w 0x104646e810f10aa 0xdda209c67911ed 0x15541eb8351046e 0x23e448088a3068a) (w 0x27c17183e7039a 0x28ac6b38d651446 0x9440fc8889062e 0x27fc1e382a90456)) (q (w 0x278446e80a309ba 0xbbc03588f71192 0x150c4be8a1905ea 0x270c40f895d1052) (w 0x36ec209869d104e 0x1a7204fc68d08da 0x1a3404f881d0826 0x27840ab409f88da))))))))) (q (q (q (q (q (q (q (q (w 0xbbc17a809f1192 0x228a04fcdbb00d6 0x6940d681b30822 0x27e6dd809f05de) (w 0x27c27882f507fd 0x27c277890105de 0x19e434e409f90da 0x164be800482af)) (q (w 0x207204fc2fb013d 0x2fc04f4237800a 0x31cc0fc822084a3 0x77c29c833514a2) (w 0x167c6dd8251118e 0x1d42128c0f3013e 0x18f431d435180fe 0x8940398495084e))) (q (q (w 0x11401c8aad0b36 0x1124081800d023e 0x202c10082a905ba 0x11241a883c7091e) (w 0x1a6c22188c7078e 0x94404f859f0a56 0x27a039cdbb01e6 0x27a063c073018e)) (q (w 0x1a2081c0731066 0x11241178491141a 0xf8c12983a1008a 0x40c0b08d790aae) (w 0x167c0798073018e 0x1a62218dbb013e 0x23d2039c11f05c9 0x1114657406980d2)))) (q (q (q (w 0x326c5a2409f97d6 0x23244f082a9078e 0x134403588dd05ea 0x1a44368dbb0906) (w 0x25f404f406985de 0xe44226409f9432 0xbec03440c781ee 0x1a3411b869c80d3)) (q (w 0x1ce103807281ef 0x3282081c2011865 0x357c5704161890a 0x22c211bc06911fa) (w 0xd2c1a788eb07c2 0x1a447e42519286 0x6b40d9884c84a7 0xf9e237886c86a3))) (q (q (w 0x19cc5ad8d2317c5 0x38c24282cf0592 0x19cc6598d668823 0xcec36b899f0882) (w 0x232424280e30822 0x8dc5708b071622 0xf8c30b441184a6 0xa3c58f821e8827)) (q (w 0x70403181dd03ea 0x1d1c351441f80b6 0x358c17144278b72 0x9241b385ec8867) (w 0x2ad44e48be70ad6 0x116a1b3c6a31732 0x3572225c41508ea 0x1394376446988fe))))) (q (q (q (q (w 0x12261718a1d068a 0x14d2247c32f14ad 0x1c5c49e449189ea 0x16b43194495924e) (w 0x2c6c1d044a98b9a 0x1664170860708ae 0x7cc32344af8b2e 0x21ba1a9c69306a6)) (q (w 0x1b5453f44c185f6 0x6bc0cf884e898f 0x189c02e822489a3 0x136e1f1864a89ab) (w 0x137e36686530da1 0x118422f84a10a51 0x18441cb85948943 0x8044998a2a89eb))) (q (q (w 0x17940a945098892 0x142405f8d5703be 0x1adc38e41538b3e 0x1592284c6e30dc2) (w 0x210c4ae87ff0422 0x37842fa82091082 0x8462e6867d0aaa 0x14a6232869d132d)) (q (w 0x9f613e827f17f5 0x14de470806b11bd 0xb222aec3f117a9 0xad418b832b13ae) (w 0x164619280168ad7 0x8143ca82750731 0xa8c583459b8456 0x177619380168b5f)))) (q (q (q (w 0xc8436586af0c45 0x2940924321896e 0x179e2dc8d5a8bc7 0x17a631382970d89) (w 0x5322f6c01f149d 0x2ca20a6c3a7077e 0x1fc10082231b96 0x1ac0348904877f)) (q (w 0x17ee2f886488bef 0x1b5c1848a011461 0x113446682c90596 0x375429987e50cb6) (w 0x23222fec4a3155a 0x17f4506860395be 0x3394232869f05ba 0xd7c635806e8bfb))) (q (q (w 0x162c57f83130d82 0xb7404d80ab0d46 0x2ac1d5823709c6 0x33941c5843f015e) (w 0xe841d3800907c6 0x26c05680a5008a 0x8de3e2887080df 0xe342fe809b00de)) (q (w 0x2ac1ed848101e2 0x33941c5843f015e 0xe841d3800907c6 0x290405680a5008a) (w 0x3ea037c119090a 0x128c26f40ab8e0a 0x329422f40af8882 0x11e420a81170bb6)))))) (q (q (q (q (q (w 0xde42b080ae8b17 0x1586691838a815f 0xe8a0adc15b031d 0x1694108418f87b6) (w 0x17f61d586c08423 0x18362c28c770b05 0x137a308c4a718b5 0x197c5e24623862e)) (q (w 0x18be26984408c4b 0x18ca31bc50f16bd 0x16842fa86ad0452 0x13142a542298b9a) (w 0x44450b45078a0e 0x12ac365463b88fa 0x191e23b843c8957 0x10b456286250f91))) (q (q (w 0x128c4f9843e8c4b 0x165410085c88c93 0x120c317459d8b3a 0x14540de807c8b93) (w 0x14560ff821e80fb 0x10f2317c0e30591 0xb3c21ecd230ada 0x197623387568adb)) (q (w 0x158624285611b31 0x15c207ec02901f9 0x9432345718bbe 0x2bb2012c4150052) (w 0x133c2a845df872e 0x2940548170899f 0x57624f815c8aa3 0xcc619885d509bd)))) (q (q (q (w 0x1722266c4cd0875 0x121409f45c981ba 0x106406b843a8bab 0x1446288875a8c8f) (w 0x2bc233dc56f11fd 0x32dc0a2843b003e 0x17260e184d30b92 0x15e2354c70f180d)) (q (w 0x8e03680230796 0x138a1e5c10b08bd 0x310a358c3a70756 0x11cc5f846b989de) (w 0x12dc4eb843a8d83 0x1b9a366c4210946 0xd56356835512fe 0x5f2368c36b17d5))) (q (q (w 0xd2c16046e1946e 0x201435989608dc7 0x1bb63d487a70f02 0xe6238ac1110285) (w 0x166e22b859b1642 0x30d2076c00701d9 0xf142f647278712 0x7860f085730aea)) (q (w 0x17b6258867f0e6d 0x25f4376c6ed0c19 0x35141d147299432 0x48423143a39902) (w 0x105423c845a8e5f 0xf6c4b8845288b7 0xd2c624445387be 0x28644be8de68e6f))))) (q (q (q (q (w 0xb64231473b8bea 0xe9c6b642d98ce6 0x182c28f8bfc8e8f 0xac408e82e08e9b) (w 0x3860708ba88ea7 0x2f3a318c9e50c61 0x16844c8475b8e36 0x323aec68f06d6)) (q (w 0x1d9e69a8d1b014a 0x319412f82ff0651 0x3b217fc6ad0dd6 0x2d4c37e40ed8016) (w 0x19dc3644329995e 0x1bae37a82e28d93 0x1c1c4ba46fd8d4a 0x362c13a8a468ed7))) (q (q (w 0x312a3b9c6b70dfe 0x105423b8cfb0ece 0x1c1e38387728ecf 0x1ab425b8681091d) (w 0x1dde6ee843a891f 0x24c04b81c100d9 0x25744b18ac880db 0x186613a8618812f)) (q (w 0x288c06781e514c1 0x222406d886c8f03 0x29345f547839192 0x1e7c3de4791893a) (w 0xf3414583f50726 0x1d746758209006e 0x17d42d0836b0b0a 0x173435685550d1e)))) (q (q (q (w 0xc24120818887eb 0x16e46d18a608313 0x36523aec1dd0402 0xf6c2fd4795835a) (w 0xa4461e8101074e 0x2bd4666867118d6 0x2ba429441018b82 0x284c34885810afa)) (q (w 0xb4c396457d9486 0xafc009809d0602 0xe4421686670d96 0x160c20589570962) (w 0x13bc23286ad0a52 0x21044b189b90d22 0x15f43ff8a431426 0x2ba44cb40139086))) (q (q (w 0x1cb215fc5a30afe 0x27418082d3056e 0x10b433386cb06fa 0x255c25883910ace) (w 0x14a42c180130816 0x19f4356857d057e 0x26e434884ef08ca 0x284c420896312ba)) (q (w 0x155442187ff1486 0xdf40b187488027 0x10a4365809d056e 0x12c41c8842d0cce) (w 0x161c2058d0112ae 0x26e4232867d0a52 0x290c509884112c6 0x211c4e188430ffe))))))) (q (q (q (q (q (q (w 0x12c42af41638aaa 0x58c2d189970816 0x119433e86ad0026 0x258c4dc869109de) (w 0x19f430840139082 0xade0908d6482c7 0x7942b9824d058d 0x2cb413a82e4857f)) (q (w 0xc244ff42d3840a 0xc0405689508603 0x2d9c4ff40a7814e 0x29c33a830f0626) (w 0x8c2053c2a90aae 0xaa42ab8205057e 0x29417040ad814e 0xb3215fc0ad0552))) (q (q (w 0x9360f28573049a 0xafc1268b810461 0x155c05380ad0b2e 0xb145be40a78552) (w 0x81c00640ad83d2 0x155c0568b610b32 0x2402056c0a70552 0xb1412642bf96fe)) (q (w 0xc06154855703ca 0x105c13385710759 0x11417283130cea 0x8c415485930742) (w 0x2b42ab8c211992 0xe1c006430f8c0e 0xe1e0f4800c8627 0x14a610383138626)))) (q (q (q (w 0x155c053830f0b32 0x14a42cb430f815a 0x14a605680a70aae 0x79412684350ae9) (w 0x2c8437b8a0d0cea 0x166402282d305ca 0xaa42ab8313040e 0xc3c29480ad014e)) (q (w 0x29c18940ad8a52 0xe74701424d8aae 0xcd430385ee85a7 0xe141668573075a) (w 0x155c006802715ee 0xb941c3857485cb 0x81418082310d7e 0x29c15485990b2a))) (q (q (w 0x155c05682d3049a 0xd3436985ee85cb 0x106c1188675040a 0xe1416683ad0d7e) (w 0x7a42ba8573058a 0x29c1548301001a 0xe5c2ab82d3049a 0x6fa053c0ad05ca)) (q (w 0x36ea056c1590a16 0x21ea0dfc0a70b66 0x67c44041e99b76 0xb960898b74849b) (w 0x32180c12316e9 0xaa42f2830f85ca 0x2b7c4098b948627 0x33c189434d8552))))) (q (q (q (q (w 0x28ac1898781172a 0x6fc46082030bca 0x29e05385b30b62 0x6fe42d81a31151) (w 0x81e103839b1a25 0x13a189cbbb07c1 0x121c134404f821a 0xf5447e4387837a)) (q (w 0x9ce34c82728737 0x114a1cec41d0795 0x1a5414043cb8a3e 0xd9e38283668503) (w 0x5320abc5ab02ad 0x38c2b0414d878a 0xf8623385ec87ab 0x85a21ac68f0e75))) (q (q (w 0x9f46ef42178d22 0x114e33f862484fb 0x1cd446e81531191 0x29fc00082f505de) (w 0x1c3c35d836482a7 0x142e5068bb286cb 0x165a294cc3d0aa5 0x154e3348a9504ca)) (q (w 0x18a20acc1590759 0x157e2ab862d03be 0x241a2b0c22b16f5 0xb9c07c456780d6) (w 0x1f9c4dc8429002a 0x102c6808c5d193a 0x1b9a07cc4b108ce 0x45400645718d5a)))) (q (q (q (w 0x381c18e814e8aeb 0x258c4088bf30dce 0x8f44208845050a 0x23741a4873706a6) (w 0xe340f78ca30c76 0x2a8c1b586d11712 0x23cc58485bf11ee 0x1c4c47f86ad0022)) (q (w 0x352c47c85f50d1e 0x23ec3328901090e 0x121c4788d2b0e2e 0x305c39b837e8023) (w 0x9fc142803712fa 0x1fec11486d1105e 0x1345db88f717e6 0x17d400880e30b92))) (q (q (w 0x83c6a588f90d1e 0x1ab438b88fb090e 0x1994480871311fe 0x465d58a7f1192) (w 0x1442026c50f1a65 0x6f45a58143007a 0x53e088863b08fa 0x24221a9c40318b1)) (q (w 0x8c2288c06b00d2 0x15f633882af1c5e 0x14e416e81f90665 0x1a444c457f8552) (w 0x6d40c845819116 0x80425741918a3a 0x160e17b887c895f 0x1bfa2c3c65314dd)))))) (q (q (q (q (q (w 0x2cda28ec6bb0a3a 0x36922c9c0e10ce6 0x38607180e1003a 0xaa406f80cf16c1) (w 0x16660dd804e8b2b 0xb2c18b81cd1969 0x370a2d9c5cd0592 0x8e436445ed8d56)) (q (w 0x8e64b1895d0bb2 0x1b022f7c77d1791 0x7c42c245fb8362 0x2e0450d45858bf2) (w 0xa4e14c82928bf3 0x29ba14cca9f09bd 0x18461a781a509ee 0x18961d383ab09c1))) (q (q (w 0x1d5a314cdb51bb5 0x35e2316c4f11352 0x33fa213c42708ae 0xecc363463b896e) (w 0x1021d9c4b50a62 0x11d4283404187ca 0x199e259890e8a0f 0x2f7a2b3c0690acd)) (q (w 0x13fc4b046ab8a3e 0x1aee08a8c5689ff 0x164a35fc7e31191 0x3302099c1370266) (w 0x12c421645939bf2 0x39c06a800c885b 0x39e3568a3481ab 0x1e2a360c4ef07c1)))) (q (q (q (w 0xcb418f825f006a 0x327405d80c914de 0x2a3435686b91afa 0x1a1c27786c10d22) (w 0x355212fc4b10816 0x340c378431f8a32 0x142e287850a865b 0x222a1e4c3c90be1)) (q (w 0xb8a2f8c88d02a6 0x2422363c03b0072 0x2552364c91702a6 0x3f400646d389ee) (w 0x4945ca46478c8e 0x12dc44546f78832 0x144448b472d8962 0x17de2fb89128a23))) (q (q (w 0x2c9a2b3c5671229 0x16c42af4737896a 0xae605382b88abf 0x16c4610857d095d) (w 0x4ec04244af8aae 0x4ec213859a8277 0x155c10086631af2 0x12bc33144278b62)) (q (w 0xe161c283ac895f 0x244a15cc2b911b9 0x12bc213457d80d6 0x4ea15cc8dd0572) (w 0x4ee33889c108ae 0x8043a786f305ba 0x109e2dc86a30d4e 0x80416e813b05c5))))) (q (q (q (q (w 0x232209dc5b90d4e 0x2c245fc875d1582 0x2c844e086711aca 0x16e4213813b04ea) (w 0x8be11783d0895f 0x9c22cdc71b1192 0x28c1638437047e 0x28e245871b0b36)) (q (w 0x228c480840b0495 0x8fc362899b11e6 0x119434d88f1058e 0x1c4c47f84810a56) (w 0x19c425781890146 0xe9c59089c10cd2 0x4ec21382750c32 0x16e415c86a30d4e))) (q (q (w 0x342a882be847f 0x7b42f38039011a 0x6245638323155a 0x23fc35385450276) (w 0x2362dc86a30e26 0xbcc43f8ac310c5 0x3400d8175118a 0x47c08c818b032e)) (q (w 0x3594232840b011a 0x151409d81890ce2 0x232419386a70a7e 0x16e4351871311fe) (w 0x16e4353848111e2 0x8fc046c8c907a2 0x1a9c35181890146 0x19c43348619074e)))) (q (q (q (w 0x4ec13a8b211382 0x12bc2dc82b9084e 0x7b418484ba8147 0x4640528aad0462) (w 0x8841128039001a 0x359410080a30c4e 0x9d459089c10ce2 0x16e415c84270276)) (q (w 0xc8c0108b0a8147 0x4dc0898225001a 0xefc03f810f026a 0x27043388d650146) (w 0x18645908c6f07d2 0x1a9c100842704ea 0xc8a051c13b0b72 0x2d8411280210122))) (q (q (w 0x1fc0878135026e 0x1c6a0bac201077e 0x1a8c046c08d045e 0x2944ff88c90b72) (w 0x62e09d8189024a 0x6c56f808d1191 0x4640cb86c516c2 0xf940ba86a30316)) (q (w 0x11422b83a107b6 0x2362dc86a70276 0x24040c5c40b1719 0x65e45188f111e6) (w 0x1ccc0b788ff1ba2 0x2562328c8b012a 0x15140e487330e35 0x2ab40f682c9012a)))))))) (q (q (q (q (q (q (w 0x13540068119014a 0x5d404686270442 0x19bc09d86a30402 0xf941ed83a701e2) (w 0x16e435384570742 0x18b4451408d808a 0x10fc251872311e6 0x341c5807f0916)) (q (w 0xe342dc86a708ca 0xefa03fc3a1074e 0x232204acac703b2 0x340528adf00fe) (w 0x1e146988361012a 0x19a433780f1011a 0x25b422c804508ae 0x28c50385970732))) (q (q (w 0xae410086a70276 0x259a03fc8dd0b72 0x29fa046c6af09ce 0x33c187409580fe) (w 0x22ea051c2a901be 0x1fc583416f80fe 0x45c051834c82eb 0x5d446440a390da)) (q (w 0x5bc17b88dd0146 0x5be2c888888147 0x36bc4ab803504c5 0x119c277869115d2) (w 0x1ac20888f0806b 0x32dc084894a8393 0x12140e085d5028a 0x18a457741d981ba)))) (q (q (q (w 0x191a0f6c8bb0822 0x18bc6af86290dae 0x21c46ee82e51662 0x7b4154869b05ee) (w 0x43c0cb41ed9176 0x23fc06f834d01e2 0x23c40e482330b26 0x7b447982a905ca)) (q (w 0x13b20cbc8bb15de 0x65c46441c98cfe 0x7340598452832f 0x7b61548ab50592) (w 0x1c0c2f9827b0951 0x255c70384e509ce 0x159417e865908a2 0x1f8c0e6823101e2))) (q (q (w 0x298456f834d028e 0x2a3c21480b306f6 0x196c24c87f51022 0x137c4178835106e) (w 0x17340f683170666 0x119c20582a90b5a 0x2e8c47b84b10cfe 0x1c0a0f6c8ff0552)) (q (w 0xb743588dd90b1a 0x2c440a387e301fa 0x38c5928313090a 0x23c46358aef1662) (w 0x31a40f682a91746 0x23240cb88f31176 0x1fc15c80a302ea 0x1fe47d809511ba))))) (q (q (q (q (w 0x19f44ae896314bd 0xbdc43940a38b9a 0x1fc04a88f481c7 0x2560ae817080ff) (w 0x1c920a3cdab0e45 0x2c44478810f0816 0x1a9c232872301e2 0x16d40a380851226)) (q (w 0x36dc4948dbf11fe 0x1fc4718d1d117e 0x27fc0528b60810b 0xaa431e8189140e) (w 0x11320a3c4490206 0x14041c688431486 0x1ce448985290f8e 0xe400680a5023a))) (q (q (w 0x3c44548147044a 0x40c3ae844919ba 0x187424a82a90402 0x24a435384651ade) (w 0x5d62da86a31b6e 0xae4660813101c5 0x22fc2da86a70552 0x238c04288c902ea)) (q (w 0x37c071419780fe 0x244c4c188a883db 0x23c423f8de9097a 0x1ce417b88731b6a) (w 0x36dc49486a7111e 0x16d435184950cfa 0x5d445f8d6f0c3a 0x23c2117c2a9062e)))) (q (q (q (w 0x4945c68db50816 0x2d4461f88a91226 0x7b41178333040a 0x65c004800715ba) (w 0x1a9c23282a901e2 0x36dc49482b91242 0x18742da86a3092a 0x23240ba88bf1ade)) (q (w 0x65e03f88e3010a 0x7b400680cf01c5 0x65c154834d16ea 0x2144648175117e) (w 0x241a042c07f11c6 0x1fa0bac67f0cfa 0x402042c0851516 0x332c03f41018c12))) (q (q (w 0x33045a88ac6832f 0xaa40748c6b069a 0x14ac2da8a6683db 0x32102c07f010a) (w 0x3334169863d0c4e 0x65c042807f0b6a 0x2c22117c8dd0ea6 0x23cc11fc07f0b6a)) (q (w 0x816210820484c7 0xaa43ae83010019 0x9c646e82010ea6 0x8be15b8671045d) (w 0x23242ee82f310ca 0x2374042820104e2 0x816131820515c2 0x1fc2da8af511e1)))))) (q (q (q (q (q (w 0x1ce211bc237040a 0x3406b806f0a52 0x23c40a382250072 0x40c22482710d4e) (w 0x16d446482a90eba 0x1fc0cb8711010a 0x32037c8dd0402 0x46408f813b0bd2)) (q (w 0x1c2c2da82a3114e 0x2374100807f032e 0x2bd411788a48277 0x80403785dd0276) (w 0x2374042807f0b6a 0x36d4478406f840a 0x1fc102806f046e 0x247411f858280df))) (q (q (w 0x4ee03f81970e22 0x4ec46182710ee1 0x1bc48e823f10fa 0x1be03f81970e22) (w 0x1fc0cb871111fd 0x21b408785ae8277 0x110c0cb870b11ba 0x1774451807f00de)) (q (w 0x51e17980850276 0x35ec63581d70201 0x14ac15c848b03da 0xaa40cb8711010a) (w 0x1fc2da88dd0d4e 0xd3430880ca8203 0x4044c980db0962 0x23dc33e87951112)))) (q (q (q (w 0x21427784430572 0x4ec356806f0d22 0x232446e86a708ca 0x1be03f85b5028e) (w 0x2402042ca771115 0x65c03f870b00de 0x10b203fc2e700df 0x23fc33f840b08ce)) (q (w 0x139c13540cb80d6 0x105423b84388203 0x51e3a5813e8277 0x16e42ab81e10abd) (w 0x26c38588fa832f 0x10a400a80348137 0x196c4be849904e6 0x86200ac82f106a))) (q (q (w 0x2c4443640358d36 0x12c433f801483c3 0x13bc23381c90816 0x1a6c4cd8d4a802b) (w 0x89c15581508393 0x41c00681dd0596 0x16c0dd8d1f009e 0x2b945328854809f)) (q (w 0x2a3c05988a3009e 0x20d441c84991386 0x137a027c4b10cfe 0x26c0cb804f1546) (w 0x108412289011b6e 0x102c1ec867f0d86 0x232401a84b100de 0x7246a5846500fe))))) (q (w 0x27bc153404f8b72 0x228c5db81b512a6 0x13c18b832b0f06 0x1bc1ec807f1192) (w 0x12c43618d4b08ca 0x280c01a840b0392 0x27cd4b0d36 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,761165517536550997),(2,8377088290750082539626954920493143),(8,136904298405940),(9,7768700182563646550120300613918744),(10,943348697942427512466863464503),(11,572010483016966175),(12,111225344864159682556985361),(17,70126146921143557438939268),(18,1121514519010779269),(23,117108257235078),(25,9482387619404246081621),(26,1121523312150347800),(32,15436669071),(36,1148557009912299708),(38,9408852906269715611783),(39,9187518973140280516632),(52,139102516093015),(53,16979255381),(54,4219246330294658315468693994274948),(55,16711999542),(57,8523251546600273862791),(59,4422080338314117699579800034803847),(62,8301967165713808564359),(64,544748932320315260028465684628),(65,113260906135695),(66,7822234720708013490204),(67,13577375657532561621039),(69,224857711657009),(70,2535588435190149223543669781094432),(74,4482878044082744748514611005898892),(75,126035128867289459990233148),(76,594274089346039146732810502280),(79,1022576860013924958494261960766),(80,1139529467276009619),(81,126035128889807458127020068),(83,127008962437301),(85,77078356174462170967818414),(86,68010157743385838343037070),(87,7707850503865366739109016880250917),(88,968373436022988947),(90,77380661434362018496241847),(91,1491096),(95,126459139006569),(96,136351656640537),(97,14093884491596093382687),(98,8412471989218493407262),(99,103366958029716727928135687),(101,1531277205459083284),(106,117108525670534),(112,7969952806079227306117),(113,123155503644713),(115,314474553264303625318252920892),(118,810733705035423879),(121,1491065),(122,35666890761360860283920409),(123,30408666569216166880081870227243728983),(124,20771581045703950444945635384527945756),(125,77380661434356521609183406),(126,990910679572848773),(128,103367511445551387431854102),(129,1040435979809628329),(130,126456051982423),(141,968373436358566035),(147,9371981942711529709673),(149,557121078272726585324201902213),(150,136905372737705),(153,7859128211055597133957),(157,1121517267924459716),(163,65287897933450025815294084),(166,628946386297930151885222052014),(167,1013428127484076185),(169,123703179010133),(170,139103053717710),(171,13872496543863264813144),(172,927853684095951003),(173,4503234730088753546258102210412686),(174,995397782834733202),(176,1139547611097374873),(177,14020088505353087230043),(180,85772108210197),(183,702631367368155167),(186,125358553669749),(191,8302007711304795758740),(196,12819341489),(197,38388006855147505353744406),(198,57430950143215849929097358),(199,126457864577158),(200,77077101530108245583274134),(202,1076464776828543126),(206,8412724196295184293984),(219,6383334645262242160775),(223,1008893187614048289),(226,1843241),(228,1121523312150446104),(231,107598235323386772274356229),(236,9187437916043837907089),(240,136904768659480),(244,136350717378584),(250,815247201072816281),(257,136349643374633),(259,9408879933364500881543),(260,314474553079800153585719427120),(262,1035927981732978822),(264,314474553264290111771061764137),(267,8377207149920770869187810119311382),(276,38388006967746293205008432),(281,123151275712597),(284,8458079279276121550873565743300653),(286,38388006967746293205024816),(290,314474553190431071833931874359),(291,125355601207437),(293,38388006855147505152417817),(294,711654505246326809),(296,76775940089955749232312383),(297,139104865656919),(298,124826276857169123925016614),(299,111225344864161882049978405),(300,13577312604388730871825),(302,13577312602188096593959),(303,314474552489414261887409233952),(304,34156213156237184156237841),(307,1031444175731146949),(308,7969817686545936883848),(315,326710787595978910934708934924408722735250),(318,33853243727977340482306097),(320,108203030288100962368938063),(321,1121515609998917656),(323,16644489257),(326,119311306784792),(329,132503634845841),(332,1535796199658586172),(338,1022576255735541137062188507191),(349,77380144848956864553672879),(351,9371657643955873046613),(352,38387564200851427920691238),(353,7822243731756700311687),(354,8560320698774942154901),(364,8191322751510859112615),(370,1040432131183157383),(383,7748194943148202306484079763750973),(385,19042574141505591390339090),(386,53803065722096053100396568),(387,520008285837809994842003416201910221987902),(390,8117526774614708363417),(393,959367338091864217),(399,1148538315999994006),(400,63140865388220205712173265938026971165),(404,7748766888976957276835357435682910),(406,65289927318511757412171910),(408,14020088508101261893661),(409,103915996954781),(411,62870046294216368882516103),(416,860291444757594268),(417,1085491219885859022),(420,12215107647),(422,100617461874836),(424,85771571437601),(425,72846082454832482526281868),(426,314474553079768622890031177759),(429,85772108308513),(433,105015575683230),(434,1148550411634614491),(435,1148557009911996597),(437,13245334270803194994789),(438,136354475606112),(447,17531416839961858464342022),(449,1139543212782469326),(450,1031444175261311109),(451,9187491959239500570760),(452,6641530511650326749316),(458,131956831232041),(460,8781695141205171814550),(461,136354474958935),(462,972895730300821651),(465,77077507502626044578029774),(466,224306412503116),(468,1008892084880678937),(471,9408654724793481027741),(472,292183169117072673797705031702),(473,7708187196958725059795520710180941),(475,126036604642849102045700197),(476,69289579402852891287114965495422181477),(477,703177750449056501326776868884),(478,7221379649562506723196548432937037),(483,959367338091946117),(484,1135037413527888044),(485,9445881502405955821775),(490,75264044945690459179786372),(491,59490092511740755843565005894603890720),(492,29319845722928921511911455),(496,37782510954693660795731988),(499,83569393999959),(503,9371954918371362455710),(505,140200551743647),(506,2576175538829538377218829278953548),(507,101553901355195060925857825),(508,1010265461698397453190225461277),(511,1148502021243306014),(514,8191327264458147291289),(519,6896269356938044451899889581867012),(521,1080995317645107374),(527,6678482549341814923397),(533,12544200349672429617172),(534,841837009926003066741801500692),(535,8523220018653901873302),(536,63140865368410444705342629295335899156),(537,8486430124843791212694),(538,124826276857169123924820030),(542,8597155632980245651604),(548,1040432131384615062),(549,1013431976379195590),(553,20771378191898561837429411250211946516),(557,999917329072046233),(564,1148557009912258713),(580,945851479941213921694813511790),(583,314474552489441284032781615133),(584,106389051208812818512216095),(585,136349643374645),(588,3449173),(589,126035018123768025208995866),(590,14093884491596093440031),(592,628941247772833425907936116886),(594,287236245327382478658266857508),(597,114852565098911131306205244),(608,116558434082900),(609,116556621946973),(611,136905372737689),(612,123709890871453),(614,8080646798916378140820),(615,77380144799408472895103136),(616,86871082541081),(619,34156139369260889183813649),(620,824246153117745284),(621,77380144848943670346965168),(622,139102516584605),(623,1711436585126035516),(629,106389051208818866430148639),(634,9408884439714182652111),(636,9150287705672744869909),(639,7748766872050815147554488925798470),(641,38084705520614419095715870),(642,38084668604606074516504606),(643,9445746396066402181280),(644,76473708756679523212951740),(645,77380661380305078736838828),(646,77380144799408473029337248),(648,1139537163924217958),(649,9445881516150522241214),(650,6752301057431852613767),(654,1153061707037786271),(659,34156250045217882449068076),(667,1139528367697477686),(668,1031427681043259561),(670,1490985),(673,3547457),(675,9408924968811891458255),(676,31133160660864922755940356),(678,77380144799411770892746909),(679,9445746397715736297553),(680,6936696433976968110220),(681,77078282337941882249027756),(686,111225344864159682825822285),(688,138551150108828),(689,139104932864215),(691,1139536064412590180),(692,107599010140684363212816420),(693,6678523079537558454333),(694,70427898945374173921714324),(695,139104932864213),(696,14020097521898996146268),(698,968358042658816132),(702,1139533865389129813),(703,8449464570305637064861),(704,5755942663877466685468),(706,886400735609443500039457857577),(707,2576158208877692809053328533602336),(708,59487456041162078251922754660907933734),(709,8486470664936548933766),(711,1049431627816165461),(712,572010482547023901),(714,896316943308628117),(716,716156463324733575),(718,614090803816416130059610931383),(729,3671556889649805476351709518012508),(739,1117020816129425449),(740,8302007727797335957652),(749,999917329071923353),(750,572025878662783007),(751,8523409190731657134287),(753,7895918115861831000198),(754,1031424932129742981),(758,9445881505702342811771),(759,3320792278522472734724),(760,8301998720048258031644),(763,1139533865389334624),(764,8818579599613347905704),(765,12987070831176964505625),(766,1144052860663226554),(769,97868145918004),(774,7261909810680282510471119617310798),(776,38387896309796549945917471),(777,314470925933343354736590716945),(781,108203030288100962167349295),(784,14093884498193834369086),(785,1711471770639106140),(786,1135030266232471759),(791,959370086871089305),(792,13245271212161739063376),(795,1148541614467752086),(796,9187514498681872752846),(797,106390084249003342497554457),(799,299616552193190518949981863958),(801,309514329740854972839673200669),(803,8117540287061851152518),(804,7859258839086304116829),(813,3383639),(814,12986944727638753320991),(817,136904567357609),(818,140204444491929),(819,9298113844446847803421),(829,136904298897532),(837,9187491944945446731924),(848,1121528813937500376),(852,77077913376038260135559344),(853,140202699579596),(856,1135030266232430748),(858,14093884496543895789647),(860,2576175539736011340464121482543136),(861,8523368657784918974599),(863,1148555904158957620),(864,38388006895679902000087060),(866,105015642783903),(867,104465886683271),(868,8486515701484524347494),(870,534854480019500388186961190964),(871,824256598411124871),(872,4686036006804967432262),(873,115457101809206639527968799),(874,1121528813467279513),(878,1711436585126035509),(880,389298647768720209674456344162082752798742),(881,38387564200851427920633894),(883,14020088513050473963612),(885,9482774994399517786262),(886,34897343597548894954614540680345015112627827359820),(887,9150553435095270621214),(888,972895731307806868),(891,42207329829252494747046837053539123334),(894,77078208483402793685926038),(899,1148557009375445212),(900,136351656640565),(906,7969961801734012739720),(912,213856219611140),(915,4624924244112600478662396315099268),(916,4605276766547374637957531496255848283852357708),(917,213858904293420),(918,954848891298914397),(919,8191322758108935544991),(920,27203708975702417130758148),(921,139100368904339),(922,1245305),(923,314474553005990655443782287404),(924,9298019300196190748820),(926,3252489),(927,2535595865248236584062326535585824),(928,2400525),(929,12215058473),(930,3350799),(931,1144037465621373086),(933,716156463525970052),(934,1148557009375387855),(936,824242854582960260),(937,118209782268051),(938,391224719304941528278498951190),(940,9445854454961144520789),(941,76776087826070365852590293),(943,3547421),(944,933445177517486532621052477519),(945,3547423),(947,1121518367771648213),(948,103915929854108),(949,1148557009375371469),(950,3350823),(952,1474585),(953,1153061709319749852),(954,75264155675696698441932952),(955,66498779337617298539855896),(956,222109872152620),(957,990910129817165977),(959,12987016787982040104977),(961,81917106159640),(962,9408965508355497320620),(963,106390084249006641569767455),(964,8117526774614708363397),(967,2941239),(968,38387564200851427920756767),(969,126035018231867610875183154),(970,37783433390982036238041117),(971,103367843446410118131081241),(974,100617260679231),(979,3252551),(981,3318087),(982,3318097),(984,38388006967746293205008422),(987,8412530547011919970441),(995,1720444885033213983),(997,3514709),(1003,3514711),(1006,968374537145335961),(1008,881448370989392170525762625604),(1013,136904768168020),(1017,8449469073905264353437),(1018,3449189),(1023,3449191),(1026,1783495277937418316),(1027,2576175540340474259280834415018016),(1028,972865490711109768),(1029,972894629648474259),(1032,3481969),(1033,1148518522240204950),(1035,125358553636981),(1040,38388007003775639376035900),(1041,139650191056927),(1042,77076068480927015890034836),(1046,824258248953725061),(1049,131956697145449),(1054,3137905),(1055,4482704705576210023342435077455894),(1115,6678405983748827086872),(1125,140204444491991),(1130,1153060604975915181),(1187,103366958043227526810714191),(1188,1008923978503233625),(1191,99517413433477),(1192,104465887043734),(1193,846776247090651269),(1194,14093884498194169839678),(1195,103367511432038939215175702),(1196,6383316631413488566420),(1198,3416421),(1201,3416445),(1204,309521885785522518650746675232),(1207,519972560685230351204675234091710829395999),(1209,544759509646406076895413289100),(1211,1148536116774953113),(1213,99516071190662),(1214,3383679),(1215,3137917),(1216,14056991008397483294782),(1217,38388006981251043833643039),(1218,56826191963905616159858828),(1219,87421443301508),(1221,2535603292889062664220725840937040),(1222,1148557009912430812),(1226,119307280253012),(1227,119305065365528),(1229,119305065463832),(1230,14130750960895399886936),(1232,2393611563733162676467502080507924),(1233,309519165702405850142901403680),(1237,2576168112700718175857000131002400),(1241,1148518521434792086),(1242,140204444623064),(1243,1148518522240098454),(1244,3416405),(1246,945889557857576023181557948438),(1247,2393564522011669832017055712854048),(1249,3514721),(1251,14130642861308592652320),(1254,1720444884831944759),(1255,314470925933343354736590848032),(1259,689132662241525788),(1260,5866771764703841648776),(1261,999917878961823879),(1263,117108257234996),(1265,102763306749625409193877524),(1267,9150274193224595308596),(1270,824256599686299783),(1271,103366241001619),(1272,117110606307475),(1273,117110136283270),(1276,59848580340445931772117127),(1280,105015844151461),(1281,119307280253014),(1286,140200551833772),(1287,140204713124072),(1292,3383655),(1293,8486358058452854882472),(1297,1148518522441531542),(1298,118207768879236),(1299,703187724824897537175839735820),(1301,100615582834820),(1303,7969952790685863182469),(1312,86871619936289),(1313,3449175),(1314,3137879),(1317,14020592917858611003484),(1320,139100905971886),(1321,77682818922115706425475220),(1323,2535603292888472296343975930331168),(1324,2535603292888472287334577115463712),(1328,100617461989524),(1331,9187523506980572004504),(1333,725163659088871452),(1335,2576168112700238546999185020272672),(1336,12215058553),(1339,99516339626118),(1343,1843368),(1344,1139511323186667653),(1346,140754200305877),(1347,2535588435190149223542019976560672),(1348,314474552895283167754157989920),(1352,9445818464106941382829),(1358,15348632374980956061728),(1360,7708157486397560741648699153154068),(1361,131956697178221),(1363,855784546192687254),(1365,127005875298344),(1366,139650795937950),(1368,1490969),(1369,12544457057050414456900),(1370,103366375415972),(1372,972869339471618183),(1373,1031424932129906845),(1375,1376281),(1376,1245237),(1377,314474552157359355011298205716),(1381,3121509),(1382,14020088509750529646652),(1383,126035128795223068785541180),(1386,99515734925349),(1387,1157565308677881968),(1388,1157562001888608368),(1390,103366375415941),(1394,79172421296209),(1397,1245239),(1399,1245225),(1401,968374535333134468),(1402,136904768676053),(1403,108312969494662),(1404,1711436586065690677),(1405,9408965508355497320607),(1406,62870636653085369849487502),(1407,1126024165952250003),(1409,1376311),(1412,136904768675993),(1414,38388006850642804537008153),(1416,136904768659609),(1418,1490997),(1419,138550679928885),(1420,7969709596305985249416),(1423,53199193175658590463164552),(1425,7969961814378463568008),(1431,11806425148020893155345),(1432,959367338091905177),(1433,138553766912117),(1435,7969808689242353901701),(1438,65288746569249658001080455),(1440,703177750965524787600768081940),(1441,69520245214845787398537369),(1453,7969952822025031950489),(1454,38388007003775639510253630),(1456,896316943107244164),(1458,103366240837765),(1461,1035945576267300947),(1462,12581242475301330321500),(1463,124807187701924),(1464,124806717800596),(1465,968391031027835033),(1466,1040432131183132807),(1468,1144019321397559454),(1470,1031423832416747653),(1472,131403921899695),(1474,100617462079638),(1475,9335183005420965167254),(1476,108203214782563847118823462),(1477,76775202085084813036077206),(1478,38388006855147505152417814),(1479,963870386419851397),(1480,314470925933343354736590790688),(1481,1080961229026295973),(1482,1144014922813980820),(1483,14020097521899197399100),(1485,6494006103054195196039),(1488,954848893111279751),(1489,1148544910854865071),(1490,104465887043719),(1494,7969817686545936883860),(1496,1135007172124975158),(1498,1135033560404377661),(1499,16912711741),(1500,1148518522240098457),(1501,1148518522441425049),(1502,14093884496544566927422),(1504,42540427933789595742189732397735125202),(1507,103366241173637),(1509,564567155771003225575670390932),(1511,140754200223957),(1518,21103847432788343848839105142306635796),(1520,1026918033095172228),(1522,8117540287063797440669),(1524,8117540287063797440645),(1525,13208440776058035019846),(1529,14020097521898996146236),(1530,1032479775865302696979031826468),(1531,1711436585662906427),(1532,118209782145156),(1533,4132476041012858945552),(1535,1148557008301383839),(1540,107598678076773038438522948),(1541,631425591586668718407550746814),(1544,67704494910301063121977368),(1545,9408924972660920205478),(1546,972895727079120967),(1547,1720444884563640379),(1550,179776191578188),(1554,14020376746176210174044),(1555,8191327264458147291268),(1557,314470019275912684102266372134),(1558,8781690634858913194150),(1559,309519165813126866775161995317),(1562,8412688192243149996164),(1563,1026939476591943827),(1564,9372080983420290474079),(1570,484581366593525060521805575663115454234660),(1571,314471832406347149468475039769),(1573,1121517267924459668),(1574,1148536114761842847),(1576,106390084249006641368006681),(1577,17181909081),(1578,138000857333908),(1582,2352999702804366491168061698342932),(1583,77380661420845722727334094),(1585,8523395679932774531204),(1586,14093884498194169970782),(1587,66498484090639526938181777),(1589,959366238379032733),(1590,1148554810352271576),(1592,102763306749625409193877529),(1597,108203214755541699263078479),(1598,7674638256168252850309),(1602,140754200223897),(1604,1139511323186667673),(1608,139104932864216),(1609,140204444491992),(1611,100617462005910),(1613,7969817696441138839687),(1614,2393564522011669832017055712542742),(1615,7969808679346279424133),(1616,139104932995288),(1619,69521204589670402033369222),(1621,1035946675980648595),(1622,972864940955279495),(1623,14093884491596093440062),(1624,14093884491596093464607),(1627,972865490711117959),(1628,170160791926406762045179126039182974386198),(1631,972895731106242695),(1635,990912328840544404),(1641,140754200436965),(1642,140204444623077),(1643,52896666541324006669254792),(1645,824246153117843588),(1646,100615985488004),(1647,972895731307823254),(1649,139104932995301),(1652,14130714927699797540944),(1653,314473646385435442613838397520),(1654,9445881505702342967468),(1655,1035925232349929606),(1657,1031423832416821381),(1658,7969961830873688367239),(1660,107598678099293235598630948),(1661,990910679573217413),(1664,106390084249006641502658592),(1665,887312492832915590),(1667,12544222866020157857817),(1671,9445881521099398504670),(1672,14020097521899197399069),(1674,9445881514501254660255),(1676,972895731106570390),(1679,6235715653377287422097),(1681,972894631594926228),(1682,9408879927867479834831),(1683,9408960992110882447510),(1686,1720444885033271351),(1688,140204444549345),(1689,999917878962176135),(1691,972895728220299359),(1692,77077839584536372819968158),(1694,140754200338601),(1695,9335025395928627650713),(1699,1121528813467664553),(1701,136904701575337),(1704,69521425955105635693084806),(1705,106389641527145573938094097),(1708,100616455241875),(1710,140204713124056),(1711,140754200207513),(1712,140204444623080),(1713,126457663250599),(1715,959366238378950809),(1716,972885831676248197),(1721,1121528813736091801),(1726,2576175540340953888138649257287712),(1727,86871083065377),(1734,106389936675054052161806368),(1736,9408852905718818726041),(1737,596759038729728526199278665860),(1741,289955472827329395325251849783807281266776),(1743,968374537145360519),(1745,8560104494653659848837),(1746,116010624778388),(1756,13245334269153927553118),(1759,139104932995241),(1760,1126026365982359730),(1762,136354877857879),(1767,7969961813278951940243),(1769,123709689569425),(1770,1144031963700273247),(1771,131947905556497),(1772,8265145769249180598430),(1773,76776087826070365852573849),(1774,977398225181523992),(1776,14093884498193834369118),(1782,108203399286036679835312166),(1785,116561924366473),(1789,59243416400319521383055493),(1797,1783494178157273166),(1799,631424986090556572836222460054),(1806,855784545655709831),(1807,54709649410832983379918876),(1814,9408924972108949561510),(1818,107598678076773038438522916)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753261 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13c47f806b1405 0x13e01a869b1a96 0x13bc122837501f1 0x1fe258867f0d32) (w 0xd4210852b0ee9 0x21b201ac04f0392 0xd42dc804f9612 0x26e2be8904806b)) (q (w 0x232207cc57518c5 0x42c6314151865a 0x542b840f981f2 0x105c26640158962) (w 0x25c05780a2832f 0x232204bc9630b9a 0x1ab430840a38592 0x32b464f8146815f))) (q (q (w 0x2b5426f41478376 0x12c42e6896317ea 0x7b638287728393 0xd603780351605) (w 0xd2102c32b1619 0x369201ac06f05da 0x1be5f480eb01fa 0x5640b98063080d)) (q (w 0x5ce23988f082b3 0x23ca10ccdd710bd 0x2fca117c8f108ee 0x314c001423792c6) (w 0x232c54288f311e2 0x8fe698859f0e1a 0x91669e853b0cc5 0x3784131c97f17e5)))) (q (q (q (w 0x210411b88f684d7 0x23e44808de1048a 0x23fc272823f006a 0x19f471a423791f6) (w 0x2a8c2cf81cd12ba 0x1a9c55a884111ee 0x240446e8de1048a 0x139411f803511f2)) (q (w 0x8dc19388c9062e 0x23c211bc8fb11fe 0x120429d88f30eb2 0x8de11b846508f6) (w 0xb9c008424585da 0x8de11b824510da 0x158c478806b11e5 0x4b411b82458ade))) (q (q (w 0x1dc43f9857e846f 0x222447b82ed11ba 0x92c10285a11146 0x102c01a88f90006) (w 0x4b447d890111e2 0x23c403588ff04e3 0x11ec240899b11e6 0x8fc295869b08ca)) (q (w 0x23fc235827084e7 0x9c611f88f100d6 0x18cc3d582350ef1 0x2044306862119f2) (w 0x20dc63d897d0fea 0x15c44c5882f106a 0x17d41b585550d1e 0x8d635685a10b9a))))) (q (q (q (q (w 0xf4c30687a71c15 0x168411a84b907ea 0x23fc1b586d10bea 0x14ac38b871311f6) (w 0x23e42aa86830d1e 0x24043528275806a 0x23c41388273047e 0x23cc13a8c8484e3)) (q (w 0x12f4535854a84eb 0x33ac4c585010946 0x9ee35685f50a56 0x70e0e181bd057d) (w 0x9aa13dc54f04f5 0xcc3688327088a 0x2a8c13a81c304f6 0x91447d88ff0b42))) (q (q (w 0x9c443680110daa 0x23e411b855b0d06 0x9cc11f8901006a 0x9cc331403391e2) (w 0xce01988f70387 0xe442082790771 0xd141708621047a 0x3433e8ba503fe)) (q (w 0xf1c15488f71546 0x202c17688dd0cc6 0x8fc480803511f2 0x23fc1398d4711f6) (w 0x8de3b880330ade 0xa144be8c1706fd 0x8a401b882f04fe 0xc9c3688af90f62)))) (q (q (q (w 0x2a8c35685f505ce 0x70c33d88fb11ee 0x8dc43680110daa 0x23e4480868f0066) (w 0xce11f820f006a 0x70e2aa85a1185d 0x262c41783f10e51 0x17d42e685a10dce)) (q (w 0x8de35685550d1e 0x12d429686310dd9 0x1a3c6f086b5046e 0x173435685a10aaa) (w 0x74425242378bea 0x15c211fc2850ba2 0x8de33e823712fe 0x2322122c6611355))) (q (q (w 0x2f1c46442718c92 0x9d62928e0e84e7 0x95e2e882570ac9 0x2322074c0e91191) (w 0x36c464427b8b66 0x9fe4a888c881b7 0xa8e1f885d3150d 0xe8a057c68f015d)) (q (w 0x2322153c3ab0a32 0x2b7446442ad855a 0x1f3441d8aa0856f 0x1d7c0b342b98cfe) (w 0x232215fc4bd0572 0x78c46442c98672 0x75e0eb88c883c7 0x2322159c2b50565)))))) (q (q (q (q (q (w 0xb2c46442c7858e 0xb4e4a788c88597 0x2322166c2cd1191 0x261446442cf859e) (w 0xc3e4a988c88603 0x2322072c0e51191 0x33c46440d381a6 0x35e06b88c8819f)) (q (w 0x232206fc0df1191 0x77446440eb81d6 0xaa615488c883bb 0x2322155c2ab1191) (w 0x77c4644323866a 0x7960f288c883bf 0x2322196c33d1191 0x2ad446443358676))) (q (q (w 0xcee52988c88673 0x232219eca811191 0x298446443338666 0xe365b288c886eb) (w 0x23221d0cbbb1191 0x2dcc46443a396b6 0xefe46a88c88773 0x23221e8c7391191)) (q (w 0x2e5446443e594a2 0xfd651188c887d3 0x2322203cb851191 0x2df44644411966e) (w 0x109e5b788c8882f 0x2322214cb711191 0x20b4464411b8236 0x10fe3db88c8886f)))) (q (q (q (w 0x2322222cc371191 0x27cc464444d98d6 0x11665d288c888af 0x2322239cb8b1191) (w 0x2aec46444959796 0x12be68188c88953 0x2322058c0b11191 0x25ec46444b999e6)) (q (w 0x13366d188c88977 0x232226acd9b1191 0x1dec46444e79ace 0x14966e788c889db) (w 0x2322294cc9f1191 0x1e2446443c7878e 0x14ee2f288c88a5b 0x232229fc2b50ed1))) (q (q (w 0x32244644545970e 0x155e64b88c88a9f 0x23222afc8b71191 0xebc46444498892) (w 0x15d64f788c8875f 0x232229cc5391191 0x209446440818102 0x15fe70f88c88afb)) (q (w 0x23220fac1f51191 0x1ccc46444dd89ba 0xd0615a83408b07 0x2322081c1031191) (w 0x944464441f883e 0x15ae2b588c884a3 0xe221b3c3671191 0x18bc4644389856a))))) (q (q (q (q (w 0xf561ea88c88b1b 0x23222b6c56d1191 0x27c4464430d861a 0x165e15a87268b27) (w 0x23221a6c34d1191 0x29dc46443138626 0x3b615a80ec8b37 0x2322053c0a71191)) (q (w 0x369446442b598aa 0x16562ca88c88b5b 0x2322070c0e11191 0x4cc46445af9662) (w 0x21604288c88267 0x23222d8c6471191 0x51c46445b38dee 0x7260e488c8828f))) (q (q (w 0x2322037c06f1191 0x86c10545b597ca 0x16e60a182e11572 0x1756344899d18c9) (w 0x1796034806b1149 0x28a2f3c03314fd 0x15f408145e98ce6 0x11ac2058c708be7)) (q (w 0x172624185c88c13 0x952306c6571bd9 0x12d4151425589de 0x302456584308547) (w 0x19fc36544318cfa 0x19843ca46198656 0x1ab44b746278caa 0x6e60dc854c8c53)))) (q (q (q (w 0x225a2a6c06b11fd 0x2540bb45f18be2 0x5de1318620812b 0x27b2131c4191869) (w 0xaa406f84bb1456 0x18be515834c8c5b 0x8da316c62d086e 0x93c01542378962)) (q (w 0x502015c1e70aee 0x7942bc41e793be 0xecc17f424f8bc2 0x1b5c15d83e485ff) (w 0x196c4be89bc8577 0x2d22bbc4ef0bea 0x144a05ac6b70dea 0x271c24e45138e1e))) (q (q (w 0xde01b837e893b 0xf9411881e50671 0x12f430c41e5880e 0x1fe03f854c8c33) (w 0x246a318cab30599 0x3f4317463d85de 0x1b7a07ec5af13be 0x3ee35b80fb0a7e)) (q (w 0xb7229fcdb917d5 0x1f1a317c2a90afa 0x21ca323cbf312fe 0x18345de464994fe) (w 0x19562fa8a1912fa 0x22ea32bc01b0de1 0x1abc25545398a72 0x196625189828957))))))) (q (q (q (q (q (q (w 0x199e39686671131 0x238c46f815311c1 0x246c0c5890c8cdf 0x62e232847d0906) (w 0x317234ccdbf1175 0x33a43744245848a 0x3408c85e28d5f 0x22ea35ac45904fe)) (q (w 0x77c45d4227844e 0x33c15682ca83bf 0x86657282188da3 0x222236ac8211201) (w 0x218236fc8f10966 0x45c20346e78a52 0x1bb63c782d68dd3 0x117a18ac2ab0629))) (q (q (w 0x4540a0803d0bd2 0x1bc633680a28bd3 0x2331c6631175 0x14c45d46f78b4e) (w 0x1c4e15482e480a7 0x11fc01a810b1955 0x1b6e5e086da8e47 0x137a2e4c0dd0b91)) (q (w 0x22ea392c32f096e 0x132c1d642238446 0x1c9e0eb83388997 0x6a625b81a914b1) (w 0xcca394c035122d 0x1cce15482dd03f2 0x1ce643b83a11159 0x340318055011d)))) (q (q (q (w 0xb74089810904de 0xccc50687331686 0x36c0518603069a 0xb441d0857f109e) (w 0x335a39dc6e50552 0x341d78063003a 0x157c08c83750c06 0xaa422c827f05ba)) (q (w 0x2904425835b06c2 0x6b40d281b30e76 0xc2fc473b8332 0x34c468a84650b3e) (w 0x54c43d870d1926 0x286a001c3610552 0x1d2615482730ac2 0x21bc1e3c3c714fd))) (q (q (w 0x464438800d0006 0x1cec4398121023e 0x1922001c36104fe 0x154404a46498e76) (w 0x25611682c900ce 0x8c400680a90629 0x7e404a830f0de2 0x15f4317827f0e66)) (q (w 0x1452054c8630abe 0xb74506829503ae 0x192405481ff00a2 0x21940cd81a31096) (w 0xe0cc82a90006 0x2a6440841f0019 0xb2608480cf0699 0x22c218ac62d0005))))) (q (q (q (q (w 0x107e45388a502a6 0x2ae46c88483090e 0x101c2ab820b008e 0x445845158742) (w 0x120c24385a5114a 0x3429d85291156 0x45c0898109114e 0x22a439c884f0a2a)) (q (w 0x1cec0cc81ab0336 0xc5445d80030742 0xe8453f88a88a2b 0x18be373800c8c5b) (w 0x28ac294813310ad 0x32099c9d7028a 0x4cc0a988590a52 0x44c08b8c930c5e))) (q (q (w 0xc5453f41338212 0xb7458f8a1a8c5f 0x25402a8a0d1686 0x216c00680db00c6) (w 0x44c084862f111e 0x18b40d183a10552 0x1cec00183150a2a 0x121c2f8462d8332)) (q (w 0x36c4ef888f1b22 0xec0238ab9027a 0x18b420385570416 0x1cec00183150a2a) (w 0xd8413f40038332 0x69c0cf8881008f 0x34c00643158006 0xfd42be81ff05a6)))) (q (q (q (w 0xc5453f827f05c2 0x11c45443158552 0xc0cf81b1062a 0x1e421f808e808f) (w 0xaa4677820b0972 0x337403180e5023e 0xc561b082a905ba 0xd8418a8733061d)) (q (w 0x223c42d88a919ba 0x7e439383ae861f 0xd84154873305ba 0x6e428e83ac862b) (w 0x6e628b870f0a26 0x218442f86f710ad 0x4ac296885d10b2 0x64c21f8af702d6))) (q (q (w 0x1c3433582b50de2 0x12e468a8afb04de 0x6e416e85f91436 0x46418a800d01ca) (w 0x145c1b08121023e 0x69c023830f0552 0xc0d781b1033e 0xc0cf88a30332)) (q (w 0x34c42c7874882d7 0x223444585f108d6 0x47c08c800d078e 0x22041b08bff0242) (w 0x69c023830f02d6 0xc0d781b1033e 0x40c53f40038332 0x10da023c00306c2)))))) (q (q (q (q (q (w 0x38b42db8b61099a 0x152a0b5c2010552 0x81c37c86f30992 0x2d84213859d091a) (w 0x3942cd80db03ae 0x15f45068333089a 0x29fc0818ba302d6 0x29c01a81990552)) (q (w 0x91c167416b8006 0xaa45d183330aa2 0x5ac05285f3014e 0x2192052c0030332) (w 0x218a0b5c1a70336 0x4ca0c9c16b049a 0x66c0d185f10906 0x64c00180350332))) (q (q (w 0x14a2099c047014a 0x54c42788a50906 0x22c4453800d0356 0x4cc0c981990afe) (w 0x2940c982e50212 0xd437282a905a2 0x262052c0470006 0x1c3c24a838d0a82)) (q (w 0xaa45d18ced0666 0x25403185f3014e 0x342af884b012b 0xc0cc819f0346) (w 0x5ac091811d0a1e 0x11c05281170326 0x134407280948133 0x64c04c8865001a)))) (q (q (q (w 0x45c287811d0246 0xc0cc8047014a 0x22a40cf8872808f 0x45c09080959482) (w 0xd840818abe8133 0x7a40018047012a 0xd404a83610206 0x572052c0470006)) (q (w 0x37640b88c0b06b2 0x1bc424a8625048e 0x17cc199844d03ea 0x4242a780db1746) (w 0x66415480a50742 0x26400180a7006a 0x6944404099808e 0x66c44740a5835a))) (q (q (w 0xe84081c0a51822 0x11c37282d10252 0xea443941338132 0x264099815d86b6) (w 0x26dc0c94047808e 0x29fa04cc0470552 0x4ce00180470892 0xc0400681e30599)) (q (w 0x157c0d9884b00ce 0xebc0cc815f10e6 0x10bc17b8333012a 0x4cc04a836100e6) (w 0x112445d82a90132 0x3042039c003008e 0x2bf46bf885b0346 0x127c04184e10782))))) (q (q (q (q (w 0x20450089590c4a 0x153c06d844d03ea 0x66415482d10206 0xe8409484490dca) (w 0x8b413f8557080e 0xc023807307ea 0xc023844914fe 0x17c40cd841e8007)) (q (w 0x11e241848708fa 0x340d58055109d 0x15442640739102 0x1cc0cd81a3001a) (w 0x4fc65b81450212 0xb0c59e40738332 0x11c03989df0976 0x215a023c1990552))) (q (q (w 0x1ce42c886102a6 0x11c08782a90d9d 0x20e1958ac28103 0x27e453f40998816) (w 0x17c40d5807300ea 0x20409e838713be 0x1f45ba814f073e 0x11c08781990552)) (q (w 0x1cc68f8a7e80fb 0x121c23e85f10356 0x1f425d817f0906 0xd32023c047021e) (w 0x11c087807d81b6 0x1cc0d188a28103 0x120c345808100b6 0x11c06d813f08fa)))) (q (q (q (w 0x32039ca7f0332 0x42409b82a90822 0x1ce0cc80730226 0x23cc081c15311e1) (w 0x514241813d022e 0x11c06d819900e6 0x22c40c589428267 0x51407884870266)) (q (w 0x23fc0408073027a 0x664023854f01b6 0x102c48240478006 0x153c47f8485171a) (w 0x69444789251252 0x119402380030336 0x23cc08780f11146 0x35fc0df4073822e))) (q (q (w 0x6745ae88fe8103 0x10dc2fb8501069e 0xc0d289291226 0x119429d80df022e) (w 0x34040852900e6 0x11c08781130212 0x2bdc26a41338332 0x18fc45284090b5e)) (q (w 0x2a447f80c50002 0x6b46ea85e50cf2 0x22d445488a71156 0x14a423280730266) (w 0x424006853b0102 0x3c408b810f0226 0x11c00181990552 0x216c0d5888e80e7)))))))) (q (q (q (q (q (q (q (w 0x7420381f506a2 0x66406f813d00aa 0xfa202ac073008e 0x23fa040c0730006) (w 0x241404d89130132 0x367c23f836c8137 0x3465684650136 0x20405989df019e)) (q (w 0x1f444781ab10b6 0xc15488a91252 0x15602a8073008e 0xfa40d681290f05) (w 0x156001807300aa 0x69444780db07d1 0x11c03980550336 0x4ac0b840478006))) (q (q (w 0xcda02ac063071a 0x11c39a40738076 0x212c0d8885a80fb 0x6bc0d988728103) (w 0xce45008b9a8137 0x34c1998067001a 0x101c362835701ca 0xaa413f83e905c2)) (q (w 0x20404a80030332 0xb72054c0470136 0x1b14199801d19ae 0x180c05182cb00c6) (w 0x2040548cdd01ca 0x66415480950136 0x13240ac401d808e 0x31f41a983fb0802)))) (q (q (q (w 0x3403c80e500c6 0xb7408c811f04ca 0x152031c2a906ba 0x18c1998cdd01ca) (w 0x22c40cf887a80ab 0xcc53f801c80c7 0x11c0cc805500c6 0x29fa019c01d00fa)) (q (w 0x4642af800d086e 0x212c0d18865023e 0xcc00e815f008e 0x18e0d7885480ab) (w 0x29fa019c03300aa 0xfa4170855f03fe 0xc154806300ab 0xcc00e815f008e))) (q (q (w 0xc154805480c7 0xcc00e815f008e 0x19c36288a280ab 0xfc0ff8b93011e) (w 0x3940cc800d0076 0x19e199833901a6 0x82c239824700e5 0x100c38b812d19a6)) (q (w 0x101c199833900ce 0xd413f83e905c2 0x7400181990552 0x1540cf80630066) (w 0xb4c2ba800c8007 0x9fc1ae86c50666 0x2bf45f082c680cf 0x1b1419984a9036e))))) (q (q (q (q (w 0x2b46e9827f06ba 0x22c4033800700ea 0x18c02a819f0006 0xaa403e801d0066) (w 0x69c43d40038332 0x57403e85e7112e 0x23ea001c0470006 0x14da00ec8f9046a)) (q (w 0x29c2019c8e100d2 0x1c4464240478252 0x18e0b9886c80ab 0x1532033c4570109) (w 0x26c04040738c12 0x1e601a863880eb 0x2aa03ec5a10501 0x15342c04081806a))) (q (q (w 0x23e360854c810b 0x153204dc67f0955 0x1a3c10840a99a02 0x2b61f0854c8157) (w 0x10b2062c5a90b09 0x1c3c28540e58cfe 0x5600a854c8213 0x1752095c2050a99)) (q (w 0xd4605412d8cee 0x4de01a82508267 0x8e20a7c3270ad5 0x1a1411f41598cf2) (w 0x5ae12f854c82bb 0x13fa046c4a70119 0x1b6415d41718d1e 0x3de2d380f682ff)))) (q (q (q (w 0x9ea0c5c4150b65 0x170445d41938cfa 0x67614a88ba8337 0x22ea0cfc2971175) (w 0x16fc45d41a383ae 0x6ae2de88ba834f 0x22ea0d7c5b71175 0xa4445d41b38536)) (q (w 0x6e614788ba836f 0x22ea02dc05b1175 0x15c45d405980b2 0x14602888ba80af) (w 0x22ea0dfc1dd1175 0x7e445d41d78436 0x78e0fd88ba83bb 0x22ea0f4c1fd1175))) (q (q (w 0x87445d41db83b6 0x7ee0ff88ba83f3 0x22ea0fec2211175 0x89445d41ff843e) (w 0x816107820a8403 0xa720f5c20f03d5 0x83c2e24207841e 0x83e34786288417)) (q (w 0x1a8a108c4a709d5 0xaa42c6421b8336 0x66c24386a0843b 0x8860cd86a6843f) (w 0x32112c19b15e9 0x6dc118423983f6 0x200c0b8423f833e 0x12c436e4171908e)))))) (q (q (q (q (q (w 0x9361f68490848f 0x9462e985cd0701 0x14c0eb8d590019 0xc403841d780b2) (w 0x1c60fd82dc8063 0x97e40487510285 0x9be43e806910dd 0xb841a28671060d)) (q (w 0x2aac10b80f105c6 0x3210bc97d0cb6 0x23c212fc25f00a6 0x13141d6406980d2) (w 0x337c68c843284f7 0x2aac3ee4281882a 0x117c6b186fc851f 0xa4601a8117080a))) (q (q (w 0x276c10242959a32 0xb7c0d3835f0dea 0x45c3528b0905c2 0x69c5844297806a) (w 0xa0608b82808537 0x19cc20c8c9b0019 0x158410282dc853b 0x79e17a81e68577)) (q (w 0x72a161c1bf0b5d 0xb360a0813f00b6 0x89a169c059145d 0x329c66f41b38366) (w 0x13940f7858885cb 0x28644be83290912 0x305421a43018bea 0xb3a183c97d195e)))) (q (q (q (w 0x2e22187c0df037e 0xa7421e43158dda 0xa7635389df0b5e 0xca65b08cf50019) (w 0x96075802506e9 0x337a172c41505c9 0x7c32b403d807a 0xf601c803c803f)) (q (w 0xb2a19bc2ef1249 0xd4622282ad03be 0x1d4c16f826d0409 0xa72136c2b1023a) (w 0x69c58843538a76 0x89c106822286db 0xb8c0ee8230841b 0xe064098a0d055e))) (q (q (w 0x8e21c3c19f044d 0xe364db89b30562 0x113a1cfc1df06e9 0xe621d4c45107a6) (w 0xe660d786051556 0x1640fc86d10019 0x283422c41f980a6 0xebe0df81a3001a)) (q (w 0x7f21e0c19b1ac1 0x6ca1e3c2dd0312 0x7442b241b380ae 0x136a0e8c6810bb2) (w 0xf2c32643d387b6 0x171c11f43cb8c16 0x193a1edc6450c96 0xf860d585e1033e))))) (q (q (q (q (w 0xfd60d581df0af1 0xfee287804d1aa1 0x18143548a910aa5 0x17600d805c8803) (w 0x112c38083e307f5 0x1016287841508ea 0x115c21d8d2304f5 0x141c26783ac84f7)) (q (w 0x3220cc4750a1a 0x89a20fc05300b2 0x50a121c2430492 0x68c19c41d783ae) (w 0xaa4208825e8493 0x155c06f823884bf 0xb2a11cc2c9069a 0x48c2ab4411837e))) (q (q (w 0xcd4124412383f6 0x237408b82388493 0x10b600088f2866b 0x1bea045c08b0749) (w 0x45c13f43a5856a 0xbd419a88f2885f 0x4bc12f43358002 0xe7c11c82c90262)) (q (w 0xcd405f88dd05ea 0xc435412f85de 0x4bc39a41318362 0x8e617788de825f) (w 0x62097c12f11e1 0x7bc0ff40198516 0xa2e23888f484bf 0x1f8219ac1a3070d)))) (q (q (q (w 0x19c4318438786f6 0x10ce2bc857306f2 0x26e44b18acd01c9 0xbbc33740e58962) (w 0x10de0c481fe886b 0x107c0a142db85b6 0x100427a8342887b 0x1c3c2878d0f0cd2)) (q (w 0x41c20f434386ca 0xaa41474107828a 0x4bc39a88dd051f 0xaac163436585ea) (w 0xd9617783648803 0xd9421fc54d11e5 0x29c419842c8893 0xd9417a812f01e6))) (q (q (w 0xe840788754885b 0x1a3420588dd0732 0x4bc17a84b111e6 0x1142f18602889f) (w 0xb746098a0d06c2 0x23741548aab0732 0x4bc0d782f5089e 0x112421683650516)) (q (w 0x23ca022c8f505de 0x23c4022815306ca 0xd7c0ca8784808b 0x104c16c412f8456) (w 0x4bc17182df0e06 0x319a16cc66d032b 0xbe402243658382 0x4cc69c86fa808b))))))) (q (q (q (q (q (q (w 0xb12099c66d0556 0x17a40a842c5884e 0x11e427689df0dae 0x1a6c38f82f50733) (w 0xba446e4413808a 0xf8c57b83a485d3 0x1aac1d6845b1a66 0x13b44ef83c306a2)) (q (w 0xa9c20982e90772 0x1cd40228479082a 0xfcc0ce8afc85d3 0x1bfc37d807b07be) (w 0x15c006407b98be 0x11e4140405180a2 0x45c01e81e6833b 0x1cd4022858b08f2))) (q (q (w 0x132c383403d85d2 0x5120f3c76b0e9a 0x544006816d003e 0x34cc1a883c309c6) (w 0xee427689df054e 0xbd4436841508f2 0xbec022803d03ce 0x2fe415484108503)) (q (w 0xbd422b80f305d3 0xf431b8475009a 0xb7a01ec045082a 0x55467d42d985b2) (w 0x105423c80f91a4a 0x4cc0df84e6874b 0x1c7c4bb847901f2 0xf434d886d074a)))) (q (q (q (w 0x3e617d804505ea 0x155c00680eb05d1 0x4ce55581230ea6 0x11d402685df04f5) (w 0xbd409980f9082a 0x51201ec045007a 0x65c02c81b30396 0xd441d6800d15ee)) (q (w 0xee44ef8d251a46 0x6bc20a84790d76 0xa0401e82f50e6a 0x25dc39a40f9808a) (w 0xf2207cc0f9008a 0xf2c1e981ab06c6 0x60c37d86bd047e 0xfec202860b0a8e))) (q (q (w 0x11d431b81e7082a 0x4ce38784190896 0x24a0cbc1af0685 0x71c2cb806500ae) (w 0xd842ed823f07c2 0x18dc0998359141a 0x10438784050832 0x134c225804d031e)) (q (w 0x10540cb83fb0a8e 0x115c35f404188ea 0x151c37d84d30082 0x1340cb83fb0c16) (w 0xf407c870f08ea 0xf617c8045082a 0xb8a020c0dd06c9 0x13608b819d1556))))) (q (q (q (q (w 0x105423c89df1a45 0xeb417a873500cb 0x11401e851f0a32 0x24e5a085ee807b) (w 0x1aaa07cc12110c9 0x20428481950bd6 0x8ac35b82e31556 0x11541c0833f0702)) (q (w 0x45c07c4081816a 0x6d420f8268816b 0x357207cc47f0e46 0x23f448081ed0102) (w 0xda040c52b0946 0xc64406821904ba 0xc040e08c2b0f22 0x155427b834f002e))) (q (q (w 0x1a3c2fa81d702ba 0x23e458488f71146 0x11fc14d811701f2 0xbcc47e886d006a) (w 0xde47d82d10102 0x1c8c20f81b50e29 0xde01b8b148103 0xde01b869911f9)) (q (w 0x23f42cf8b091581 0x1dac3554037806e 0xbcc6ee40f98e0e 0x61c59141338886) (w 0x13617388eb009a 0x107c0268c270e11 0x1644458841501a2 0x13667d843b0926)))) (q (q (q (w 0x3e44a184150266 0x67415940f9912e 0x142437a86750616 0x1aec1e286db0ab2) (w 0x346400683ad04ce 0x2894068831f08ba 0x10e421d8cfb0d6e 0x250c0998493082a)) (q (w 0x243207cc0f90a56 0x225c07c804d0266 0x225c259890d082a 0xe0a026c0370946) (w 0x1d344c681ed0a32 0x3ec2f5834081f3 0x7b402487050d56 0x1b7a024c035131a))) (q (q (w 0x3e402440fb806e 0xe2407682e48093 0x61c0ce8b1481db 0xe2c08a87470286) (w 0xa6c068841f001a 0x312c67d804901da 0x10543b3813b08ee 0xdc026803501f6)) (q (w 0x1dda01bc52b0946 0x225c221887b01ba 0x12dc179890d082a 0x128c01b89410962) (w 0x2fe43758bce8093 0xbcc43f886b009b 0x32fc06e8cfb0ece 0x105423b8c4b01aa)))))) (q (q (q (q (q (w 0x1774179886481a3 0x312c06e82e701a2 0x344291875a81a3 0xb92068c7670a56) (w 0x221c5fc804d03f6 0x220400b82e71136 0x224200bc477006a 0x146c44d826704d6)) (q (w 0x225400b85230a42 0x4ec01a80d11126 0x139423b841519f6 0x128c25b83270ece) (w 0x1bd40ce8b16802f 0xbcc43e8bcf0e36 0x14ac2518767002e 0xdc02484c3006a))) (q (q (w 0x1360d386a2802f 0x5e01b801711fd 0x2444179828318d9 0x5c0cd8443044a) (w 0x202068c4b10092 0x2294179886f0506 0x3442ee82250cce 0x5c02480370886)) (q (w 0x1b1455340818962 0xbcc584887c81a3 0x12400b80810336 0x96200bc2f1006e) (w 0x82c5884037901e 0x19cc14a4049806a 0x20623f8117052e 0x2e01a800b04d9)))) (q (q (q (w 0x23f400b85e711e9 0x1a3c2fa86ae802f 0x24dc258890881ab 0x3e60a5873081db) (w 0x6207dc3011019 0x1a3c2fa8301101a 0x148c1b082d88267 0x1a3c07d86348277)) (q (w 0x1a5c18a40fb8bea 0x69427b849c82bb 0x4fc066841e831f 0x68412240cd8286) (w 0x5bc451419589ee 0x65e331887482df 0xa420cec66311ed 0x105423f81171a4e))) (q (q (w 0x6ec0e0816e8343 0x45c591813310aa 0x324447a82e711ba 0x110c480823511fe) (w 0x1a14391841f08fe 0x23ec14d88f70b42 0x2c52099c03511f2 0x3e40b2416f8342)) (q (w 0x228c444824d144e 0x4ec0cc81c10166 0x237408b8b230282 0x5bc478837b05ce) (w 0x33e412c81d310aa 0x1fd440889c303a2 0x20dc41c88f50ebe 0x1b742f3883b106a))))) (q (q (q (q (w 0x23fc55183270386 0x16842aa81331aba 0x23e447d88f70d0a 0xd400b829b083e) (w 0x2b0447e872308fe 0x82c353401785e2 0x3e623f80350102 0x89c2bc814d1be5)) (q (w 0x8ac0cf85e103b6 0xbc423f82208267 0x5e47e80171582 0x5c433087d7128d) (w 0x4ee277838f0a7e 0x1ab41c784fd0a7d 0x1e5c5228de0829b 0x5be235840b0a02))) (q (q (w 0x26fa0b8c73f1971 0x67e0d684b70c4e 0x1c8412387a104a1 0x32407f8963159e) (w 0x2b40b887e70176 0x119c34381a50f0e 0x2ee2a683270962 0x326444848f1201)) (q (w 0x32448084ef11e5 0x23ca064c01711fe 0x95440640ff87ce 0x167c171801903de) (w 0xd2c46e8b11021e 0x6ec42a8613068a 0xc942c884ef1146 0x23ec48088f10bea)))) (q (q (q (w 0x22240cc806b11f2 0x5c56088f311ea 0x23c20d0c8fd006a 0x32411981a59abe) (w 0x23d40d080c98e36 0x5c0cc8ac111e6 0xd145c841a191fa 0x9a401781d70d8e)) (q (w 0x23745888bad021e 0x13bc2c888a305ce 0x23ec480899511e2 0x6b4192806b11f2) (w 0xd400b88f31112 0x22240d680c911fa 0x68456088f311ea 0x2b02017c8fd002e))) (q (q (w 0xbc382806b034a 0x32647e801711e6 0x68608782d30719 0xac4381812f04ed) (w 0xd84087866d055e 0x139427888a31772 0x314331412f806a 0x286439283211546)) (q (w 0x1f9432f838f12c6 0x295c0cf89950fce 0x23e434a86430a66 0x1a0400b88f3006a) (w 0x6b447d84b7065e 0xfc404940c591fa 0x33e429a82bd03a6 0x28643fa89c300fa))))))))) (q (q (q (q (q (q (q (q (w 0x20bc41a88390ebe 0x2a8c0e187251076 0x68433188a311ee 0xcbc340803511f2) (w 0x11940d688fb096e 0x5c479812f018a 0x23c41788ac111fa 0x2b0409780c50466)) (q (w 0x23fc44482e711ba 0xbc47e801711e6 0x32ba017c8f50192 0x25f42bb825505aa) (w 0x15342b788f08127 0x179c47e40c591fe 0x23e2017c02f0193 0x20f4061419f806a))) (q (q (w 0x167c45188550032 0x2c440da81c10bea 0x107c6ae81451202 0x265c43680a101ba) (w 0xbc479819f0a9a 0x5c17988f511fa 0x6d408380cc8143 0xbc405088fe819b)) (q (w 0x6862a688f08143 0x23ec050801711e6 0x28433d88f08143 0x23f400b88f30a9a) (w 0x696179828c8143 0x21b445180dd0199 0x21543f38d52819b 0x23742d081d9012e)))) (q (q (q (w 0x33406e82e7033a 0xd419388f910da 0x284479802f11fa 0x69400b82f311ea) (w 0x25c01b8854819b 0x23742d085cd03b2 0x23e41738327033a 0x69406683e701ba)) (q (w 0x23cc01788fd006a 0xbc400b88f50142 0x1724436403791f6 0xde01b802f05e6) (w 0x65a066c19f11f9 0xe1401540dd8916 0x64413a805901b2 0xe3433686710702))) (q (q (w 0x6d45dc810f06c2 0x1c6c09780bb1146 0x69c17388dd0d46 0x23f447888f710da) (w 0x28401b86c3005e 0x5c17988f311ea 0x16646fd874a8057 0x2cc0e688a3027a)) (q (w 0x7040658cf90cba 0x12643fa89c300b6 0x20d441c837910aa 0x12c412381c309ae) (w 0x1684478886d08ce 0xbc066802b0b9a 0x23d405080370d02 0xbc400b82f311e6))))) (q (q (q (q (w 0x47c26c838c8057 0xac47d402f871a 0x11bc47a402b8192 0x16e131800c806f) (w 0xac0cd82f303c1 0x28617888f111fa 0x14c205dc7170435 0xdc44c040c987ee)) (q (w 0x1ab4277816b172e 0x153419384b10d0e 0x23d400b88f30142 0x240400b88f30d2a) (w 0x23f401583c1019a 0x23f456084c705e2 0x119c3f540a18056 0x66c560821f11ea))) (q (q (w 0x5c479802b11fa 0x5e17a82f10142 0xb72015c511126d 0xcc47640a183ba) (w 0x1a603488f28067 0xf6479803d1201 0x9ba066c0451221 0x12fc1dd40d98a9a)) (q (w 0xe5c1ce800c825f 0x45c1f4416b8d76 0x5c1cc8c848323 0x67633188fc832f) (w 0x69600b848506a5 0x115a0e0c1c511e9 0x14e41cf83c703f6 0x5c0d381df0552)))) (q (q (q (w 0x71e177887a8387 0x23f20e8c4270ae5 0x16bc43641d385de 0x75e00b81df11ba) (w 0x64600b89df0321 0x75e0e982f903ad 0x7f411181890d8d 0xbec0eb41d983f6)) (q (w 0x134c2da41d791fa 0x70c0eb41db802e 0x46422c800c8387 0x5c1548361136e) (w 0x75c1b6886c8233 0x2bba0f3c53d1562 0x75c0f381c3034a 0x70e0e988dc834b))) (q (q (w 0x75e00680590419 0x8c20f3ca7110f5 0xefc0f183e50802 0x5c02982270446) (w 0x88c0f483e483c7 0x340eb8059061e 0x78e00b86d103c6 0xd2c03f81ad100d)) (q (w 0x1534258846709de 0x90412181d080ff 0x74600b81df044e 0x26e44b18a4b0865) (w 0x89a0f6c0170cfe 0x69447841fd8c82 0x70c66a89008433 0xd4082821900fe)))))) (q (q (q (q (q (w 0x70c2dd8b0911e6 0x86e47d886d11ba 0x86a10fc2c5059d 0x87a10dc8dd05da) (w 0x21b210fc017034a 0xbac2a688f30536 0x242112c1c30432 0x2cc09c80e5153a)) (q (w 0xa7c01182ab0596 0x99401f81f50462 0x14c11381d10446 0xd436881d7000e) (w 0x12c433f821b0c3a 0x11940e181a703be 0x198c18b886d002e 0x70c0ef81a7043e))) (q (q (w 0x86411282eb002e 0x77c0d3821e8047 0x6340524091802e 0xfc02181f50462) (w 0x744111818904ca 0x1b440eb8053044e 0xd40ef81a70122 0xbac00b81c30332)) (q (w 0x14411340438046 0xccc24581b90236 0x77c0d380910d4e 0x1d41758017034a) (w 0x8c021809506b6 0xbb446e81c30a56 0xbbc486402391ba 0x14600b82c68087)))) (q (q (q (w 0x9fa03ac0170595 0x5c0514091802e 0x28e00b82ce812b 0x33a052c01701d1) (w 0x5c06b40cf802e 0x37e00b80de81af 0xab2074c01701d5 0x5c0ea40eb802e)) (q (w 0x62600b82a88237 0xcb20c6c0170645 0x5c4f341d1802e 0x75e00b833883ab) (w 0xcf20fac0170675 0x5c199421b802e 0x89600b8374843f 0xe82113c017056d))) (q (q (w 0x5c1d1422b802e 0x8fe00b83b8846b 0xf42120c0170c05 0x5c1f24243802e) (w 0x91e00b8406848b 0x10a2128c017082d 0x5c35f4255802e 0x98e00b844484bb)) (q (w 0x1132132c0170605 0x5c22c4267802e 0x9b600b827284d3 0x12ba137c0170951) (w 0x5c0584273802e 0x9d600b84b88163 0x149213bc01709d9 0x5c29d427b802e))))) (q (q (q (q (w 0xa0600b854484ff 0xffa146c0170a9d 0x5c2ab4291802e 0xa5e00b83e8852b) (w 0x15d214dc0170abd 0x5c2c1429f802e 0x4de00b81368553 0x1372155c01706cd)) (q (w 0x5c2c642ad802e 0xac600b83d4855f 0xc32159c0170ad9 0x5c36642b7802e) (w 0x9c600b8270857b 0x1e0a162c0170b25 0x5c1a642c7802e 0xb3e00b83128597))) (q (q (w 0x29a169c01708ad 0x5c00840a7802e 0x64e00b81928023 0x16b215ac0170569) (w 0x5c2ca42d5802e 0x38600b80e085b3 0x542173c0170b5d 0x5c0334151802e)) (q (w 0xba600b85b080cf 0x16d20c5c0170315 0x5c0e442f1802e 0x34e00b80d28393) (w 0x51a179c0170975 0x5c06d4147802e 0xbd600b89de81b7 0x166a037c01700dd)))) (q (q (q (w 0x5c0bf4301802e 0x93e00b824e82ff 0x77a0f2c01703c9 0x5c35a41df802e) (w 0xc2e00b85e88607 0x6fa186c0170e25 0x5c00141bf802e 0x3f600b80fc8007)) (q (w 0xa720d1c0170345 0x5c374429d802e 0xc5600b86d08627 0x14e20fcc01703f1) (w 0x5c1cf4319802e 0x87600b821c863f 0xb22187c017061d 0x5c12442c9802e))) (q (q (w 0xc8600b83348493 0xfd2191c017075d 0x5c0914325802e 0x9600b80248247) (w 0x4c2161c0170585 0x5c1cc4131802e 0x19600b8064864f 0x10ba147c017051d)) (q (w 0xbbc49d4017802e 0x13638b804c865b 0x1ab44b18c2503d9 0x11ec33141ed8cfe) (w 0x8e01188f4865f 0xcce0d2848b0cc5 0x46436801111f9 0x12b4206814b0935))))))) (q (q (q (q (q (q (w 0x246a0a5c6b309f6 0xbb400843358e52 0x8e01181d30d36 0x7fa066c0cd1219) (w 0x11443f41b98372 0x8c46e433990f6 0xcee0d581d88047 0x694485886f05e6)) (q (w 0x8c18f831903be 0xf1c0d58878867b 0xcf42a688f30fba 0x62447f824503ba) (w 0xcfe011831903be 0x6ac12281dd078d 0x694485890f0683 0x8c18c81df0312))) (q (q (w 0x24ec1a089408687 0x8c18c81df0312 0x18443298c468683 0x4844518c39069e) (w 0x1a3c11883090122 0x24dc44c81330cce 0x91410f893d124e 0xf1c56b8ad903ba)) (q (w 0x198c0d386a308ca 0x69417d8341065e 0xc640ef80a70312 0x10fc1a1833f0046) (w 0xc54006433f8686 0xc5601181df04fe 0xd06011812310da 0x23c0ec83150671)))) (q (q (q (w 0x54c00088f50b3e 0xc640ef81a50d36 0x23cc011831f0166 0x24ec19d83148673) (w 0x8c18c81df10f6 0x21e402680dc8677 0xcec0d381d9062a 0x156c19e83410672)) (q (w 0xc18c81df034a 0x48406840dd8046 0x1cb405788a501a3 0x241423281331222) (w 0x2434197866319aa 0x29c0d2890905f6 0x764033815f0ac2 0xc6418f81df0356))) (q (q (w 0x24219dc6c30046 0x189c1a28c9d01e2 0x244439684ef100e 0x13466a8465120a) (w 0x1a5417d890d0cc6 0x19c0af833b1206 0x242c48481ab03b2 0xc7c0ef80a7034a)) (q (w 0xcfc01180030632 0xbec06e406781ba 0x57c232819c82bf 0x22c41f080d0833b) (w 0x1b0c37280af0e32 0x77c0d583c703ba 0x29c49a81890632 0xdda068c9250046))))) (q (q (q (q (w 0x14140bd814904fa 0xf3c1da849701a2 0x18ec628816507d6 0xae43cc87e70ebe) (w 0x225c25880e5057e 0xc7c0598317124a 0x19c33f80dd0006 0x674221815f067e)) (q (w 0x6ac1e381dd043e 0x8c18c818903be 0x6c0fe832481a3 0x24408e80ef004e) (w 0x335409982310612 0x77410f80d10d46 0x6240d281ab078e 0xc7c18c81df014e))) (q (q (w 0x23ec01180dd0252 0x83c02f886081a3 0x2fe445881b3069e 0xbf418482df0242) (w 0xde4097824f0462 0x21043af84990856 0x7b415f82b9106a 0xc7c0598317172e)) (q (w 0x29c49a867f0006 0x77410f8897097a 0x6240ef81ab078e 0x17202fc0230632) (w 0x4241f083210806 0x6ac02f89430e1e 0x674068832f1276 0xcfc011831f0246)))) (q (q (q (w 0x57c03380dd0252 0x9c2e5832480bb 0x22c441c802f09be 0x32c07a89430f96) (w 0x2494205808f0962 0xc5c053891b1b8a 0xc18f80b30632 0x4a419940278046)) (q (w 0x19c0af805d004e 0x24ea013c33f01ba 0x37409480270666 0x246a013c05d02be) (w 0xbe232846b0cc6 0x62413a80d30019 0x23f202fc023063e 0x20c44a40d182be))) (q (q (w 0x246449f83010816 0x69c0268d3103b2 0x174013802f01a2 0xcfc06e806702be) (w 0xc7c059831903be 0xc5426040278046 0xbe0d280230246 0xbc486822f0cc5)) (q (w 0xb6a017c443034a 0x91c16e8bf90036 0xbec47e401b83ba 0x23fa02ec341009b) (w 0x77c1e381dd048a 0x1740d383190312 0x22c1bb40678046 0x594108814902f6)))))) (q (q (q (q (q (w 0x31441f688891146 0x1e643f3875f0bf6 0x12c407282a30572 0x198430c40d18cfe) (w 0x34e4dc896313c6 0x19c43680d111e9 0x774122871b189a 0x69c3518465078e)) (q (w 0x624017805d0cc6 0x2cc18c831703be 0xc013861d063e 0x8c091805f062a) (w 0xd3c37782de805f 0xcbc02e4067868a 0x86421f802f805e 0xc17d833880bb))) (q (q (w 0x34610c802f0046 0x20e445885ed0d95 0x1f2c4a184e509e2 0x32c04780ad0962) (w 0x1c7c068891b124a 0xc7c0598319062e 0xbc01180030c3a 0x17433f80270d86)) (q (w 0x10dc03840ad8432 0x62418a805303f6 0x376011831903be 0x87c180835d00e1) (w 0x4ac0b785f11162 0xc6418f8189034a 0x2b402e8219004e 0x246c01180a7126a)))) (q (q (q (w 0x34406e887b005e 0xc04506807081cb 0x8c18f818904de 0x1c606880e51286) (w 0x26841d481790a05 0x102c05980f10bc6 0xddc315860c81df 0xb7c170834503de)) (q (w 0xcc42e9852701de 0x26c5fb86cb09be 0x1e643e887fd1072 0x1cc25e80d30f96) (w 0x39403885f11742 0x1a5406e887b08d6 0x14ac06889351236 0x29c0c481a5015a))) (q (q (w 0xc7c0598319062e 0x9c01780230006 0x9e10c805d0cfe 0x76418a802f0665) (w 0x9c18c81df034e 0x26443f40718046 0xc7c05988f30536 0x119402e8219005e)) (q (w 0xc640ec83150cc6 0x69c0388d3103be 0x222202ec023004e 0x17447989010256) (w 0x76402f80711a62 0xbc10c8027034e 0x9e011831903be 0x9a00dc1890035))))) (q (q (q (q (w 0xbe4486402f85f2 0x9445fc82ca80bb 0x23f202fc0230312 0x714013402f805e) (w 0x81c1ee807680e3 0xec0e583a70756 0xa542508aad08c2 0xc4c16c800d0b72)) (q (w 0xa3423f8077802e 0x17c13f8b091456 0x6241558ce310f2 0x9c011800b014e) (w 0x1a9c2dd88fa8133 0x12c4057409b88ca 0x35cc43f887710e6 0xbc10c80a719aa))) (q (q (w 0x1c6c64240ad8046 0x2b443c80d18102 0x26c0bc809911fe 0x79204dc02f0046) (w 0x8c048809906ae 0x2e8413786c48133 0x2b601181a510ca 0x2640568d7301a1)) (q (w 0xb2c14a8247040a 0x29c04d80b50122 0xbdc011802f004e 0x1da038c071004e) (w 0x18c13f8a2b051a 0x69423288f50d4e 0x9c00580a70312 0x1de01182ab00be)))) (q (q (q (w 0xbc01182ab1201 0x26e163805e8133 0x12cc5ee86510b0d 0x86400184f70136) (w 0xd3c011805f0166 0x81c3a3806c8137 0xfc01d81cb07d6 0x16e407d8aad08c2)) (q (w 0xc4c16c800d052a 0x28ac146847f002e 0x248c439827f1612 0xaac03b80990136) (w 0x17c144800b0312 0x9c038861d072a 0x5e4011802f014e 0x1c6c642886c80db))) (q (q (w 0x1b401780710c3a 0x1b4040886c80db 0x9c17b8023005e 0x276c0c388a280db) (w 0x2b401d847f0286 0x24414a8247040a 0x29c013805f016a 0xbdc0368023005e)) (q (w 0xbe01381c5004e 0x5c201dc0a911e1 0x254165831701e2 0x19fc2588c5d0166) (w 0x23c42a6840b08ce 0x6240d288f509e2 0x8c01788f30006 0x25202fc027038a)))))))) (q (q (q (q (q (q (q (w 0x23ca036c0b3062e 0x1b452b402f805e 0x624277808f0962 0x1b62a686ad0046) (w 0x36c038c083112d 0x13e403840778166 0x19fc233806c80e3 0x9d415d406d8a9a)) (q (w 0x7040134081844e 0xc017821900da 0xa4445a406d8046 0x8c02f82d110ca) (w 0x8ac480405f80da 0x20204cc06d0046 0xc1408c8361023e 0x29c0c482d110fe))) (q (q (w 0x8640358023004e 0x26402f806d005e 0x8e01382f700be 0x105461a800705c9) (w 0xf6a003c02305ea 0x1b640e5860f07fa 0x514122818d0dae 0x105461a80e1061e)) (q (w 0x8c13b815505ea 0x5141fe81ca804f 0x171c0a880e102fe 0x9c0038115186a) (w 0x105417a827702aa 0x1a4c47540078046 0x5b40a240278d12 0x105461a80e1061e)))) (q (q (q (w 0x8c13b847905ea 0x2ccc5d88b96805f 0x344202fc02305de 0x17c49688970cfa) (w 0x208c369405f8046 0xbbc458406d8dca 0x20bc4be806d1142 0x9dc251802700be)) (q (w 0x9c143802e804f 0xa4c0e5402791fe 0x1b640a283dd0c96 0x544070845b031a) (w 0x5ac3038397064e 0x34fc0aa80070d76 0xbd413b8479004e 0x23a2003c1e7082a))) (q (q (w 0x1e4798007065a 0x1c013c33711c5 0x17e11c890c800f 0x11c0604007800e) (w 0x30d2003c007008f 0x8fc23c81111ad2 0x1b6011841505ea 0x20611c82ef10d6)) (q (w 0x204486806d10f5 0x1e003804711e6 0x23c437281910e69 0x3a40df80748103) (w 0x3406b82ca8133 0x26e091809917f2 0x24340c8887b05ee 0x1b9400381890102))))) (q (q (q (q (w 0x62404d400791e6 0x7a430a8c2c8103 0x95412281550b86 0x2bdc13988ff03c6) (w 0x13dc08a810b06aa 0xbc03688b1059a 0x23ac372861d0e3a 0x128c11f82f5125a)) (q (w 0xbac011887b04ee 0x23ac17688eb1bba 0x1e02f800701e6 0x9c003863d11c1) (w 0x80c17c8080800f 0x1c04086e50322 0x48c1798296804f 0x1cd4372811705f2))) (q (q (w 0x23cc0038027121a 0x45c06d82ca800f 0x68c11840278e6a 0x33c05880a30622) (w 0x1b5202fc30f001a 0xc5c12288ff0cce 0xc4c14780bf00be 0x48c0138735002e)) (q (w 0x9e01184210dca 0x2ab409c841b02b5 0x1184231803f045a 0xb640eb800d03d6) (w 0xb24165824501be 0x8c00b8313052a 0xa2c17c8026807f 0x32003c1c3000e)))) (q (q (q (w 0x23d2013c2a90436 0x6240334007800e 0x23cc00388fc80cf 0x340df80a2800f) (w 0x28e16282d30137 0xa5a04dc3010135 0x341a053c0b301e2 0x19f41bd85d716da)) (q (w 0x66c02740ad896e 0x2bca027c00705da 0xc041128297037e 0x13c46e40b18246) (w 0x25205fc6e50162 0xd1418b82690602 0x6243568a6f14ae 0x34636280908183))) (q (q (w 0x75c11381a319ba 0x7741ae82dc81a7 0x23ca06bc0d3043e 0x17f46b140bf817e) (w 0x19d404882950612 0x102409080d30e5e 0x2bc04184e51156 0x24ac05e81890f2a)) (q (w 0x1b9448388e51122 0x1ab433380350ab2 0x2222041c02302ea 0x8c0ba80af8f2a) (w 0xd140448376817b 0x2b40488bfb0a86 0x4840d482bf0572 0x23745db81691112)))))) (q (q (q (q (q (w 0x13cc11781311146 0x20c05e84f709d2 0x1ab4232866710da 0x13c47f802302ea) (w 0x187457a8b090d4e 0x13e05f80070336 0x22617081fb05a5 0x21e2027c04f11e5)) (q (w 0xa0c43a8877046e 0x23fc1768023006a 0x321435288dd0123 0x2b647986e50162) (w 0x5d4436801d0105 0x18c333803511fe 0x321435280230122 0x1c6c47980ad179e))) (q (q (w 0x23d400386e5009e 0x23cc0cb80b6803b 0x744798081000e 0x11fc06d830a809f) (w 0x20601188f680c7 0xaa404d806315d5 0x1c00e88f303a2 0x23cc37280b111ba)) (q (w 0x20e0888b1880c7 0x21041c9814b1839 0x13dc1268cb10f22 0x6442a80831146) (w 0x1f943f8880d070e 0x15540168115060e 0x6b434185f50b42 0x72c0f781b88107)))) (q (q (q (w 0x3c408882a102ba 0x5140a08075048a 0x3406f81bf061e 0x2042d0834b0106) (w 0x13c36f88f10bea 0x1c8c23f80631112 0x744798b0903f2 0x1b145bc4083800e)) (q (w 0x92400b831300be 0x21b404188dd0246 0x23cc34c86e511f6 0xd447c8007003a) (w 0x4840684083800e 0x228c17688dd0492 0x1a0c34785f5032a 0x23c436f88f902d2))) (q (q (w 0x1a6447d81730252 0x13c0408083006a 0x18c003801d11e6 0x1ac403c401d91ea) (w 0x29461a404f8ece 0x18e011841508ee 0xacc0b681450e85 0x18c012801f15ea)) (q (w 0x105400e80a505e2 0xfba00fc00708ee 0x18e03682770d62 0x11dc0c480250651) (w 0x13c0318743004b 0x11dc131801d0dca 0x82a027c023000e 0x7c0278af51942))))) (q (q (q (q (w 0x1c23b801d006a 0xbac00e401f8046 0x18e55681ea809f 0x1b606f818703ae) (w 0x237403cc117052d 0x20e37280db05d6 0xd144aa8d370409 0x5c189897d052a)) (q (w 0x1b2c46e882f022e 0x12c40418bb705d6 0x11fc02a88ff0d5a 0xbdc347868310da) (w 0x23dc47c88fb11e2 0x7c003801d006a 0x2e84102401f8046 0x2d414a8297048e))) (q (q (w 0x7e00f88f480ab 0xd4041c20b1611 0x2b601180918c3a 0x73c00c873d0095) (w 0x1fc44068805042a 0x173c32a82c10ede 0xa541a284a503de 0x2fe40168269039a)) (q (w 0x74410d802700a2 0x21bc11b868311fe 0x17d40c4800b004a 0x21ac14485550b4a) (w 0x13c056887510ee 0x7c00e8007006a 0x9e00e82f70046 0x1c00e8091003d)))) (q (q (q (w 0x52c622404b8046 0x84c18d81f112ba 0x273c1608841079a 0xd3c6588791031e) (w 0x155414485a909ee 0x21bc02a84b30d06 0x218c098800b004a 0x1b94025887510d6)) (q (w 0x7c1758027006a 0x2e0118007003a 0xfc122806d0b71 0x5c18980790e36) (w 0x2c246428189022e 0x2c43b88e708fe 0x7401a86e505d6 0x9c00f861d000e))) (q (q (w 0x2e00e82f70046 0x7c00e80ad01c5 0x1e47980070016 0x2e01182ef1259) (w 0x15340218253000d 0x1a200ec00711fe 0x28aa00fc4430a9a 0xbcc1708075037e)) (q (w 0x23fa012c30d1556 0x91c122401f803e 0x23ac161821d1456 0x153400f887b121a) (w 0x7e0e9800711fe 0x1cdc3d680c91b19 0x5644e183b30ef2 0x209c1a385ff12c6))))))) (q (q (w 0x1a745ae812d103e 0x13bc34885a30aaa 0x20433b846d0d5a 0xb0c164800c804f) (w 0x8c49588e5061a 0x99c5158246807f 0x12e46e81890586 0x624555824305b9)) (w 0xbd402588871126 0x19dc27787950d86 0x25c6ad08da 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(1,1499169),(2,8377088290750082539626954920493143),(3,15033426006),(5,16643817527),(8,15100477464),(9,7768700182563646550120300613918744),(10,38387564191842029173121079),(11,118210252169369),(12,13577312605488242499601),(13,64986736497801130434273320),(14,1117015861414035511),(15,9150593936703778783256),(17,229),(18,1040432131183157288),(19,38388007003780038160818263),(21,1035945570361876582),(23,968391028410359848),(24,9961593105865477586959),(25,963870384137904182),(26,2040039),(27,123151275712537),(29,12987462644345149775904),(30,8456708182),(31,7859002082225061019688),(32,66498779315121293119135889),(33,136353669611575),(34,17114497145),(35,16644489241),(36,9187559537976546631721),(37,35393798910917297196559760227354198056),(38,2031641),(41,84121834545192),(43,79723788017704),(44,84121834528808),(45,8412688192238989131908),(46,136353669611561),(47,64986810307294872915197992),(49,76775202121104813290717225),(50,118211795853465),(51,9150553435093660008511),(53,16979255381),(55,120960776315013),(56,5030423864941738485151247735890002),(57,1531271707766267929),(58,11946721428),(59,5030416436394808408158626460115026),(61,348491517940603312433144698252208163135528),(62,13208377720165559361615),(63,4686004472810408943671),(64,100),(65,75264487744119319760674857),(66,702629719711604764),(67,13577375657532561621039),(68,7859137231998680211496),(69,4169369527510876241969),(70,309520072655047512089650978848),(71,4685909891720541372436),(73,68623971428221830451074983304605917239),(74,12617924756),(75,8458299659200478544801664596746300),(76,117109934825512),(77,846763051407425576),(79,1022576860013924958494261960766),(80,855784546461147176),(81,117110605922344),(82,14295474325),(83,139650257838101),(84,12986944728738264948768),(85,38388006967746293205286953),(87,47152719200491897925386328),(88,1144032515134300200),(93,136905372737576),(94,64078824386743373780467800),(96,249112781261719774570371198921146372915232),(97,14093884491596093382687),(98,136904298168407),(99,103366958029716727928135687),(101,1531277205459083284),(102,136353669955668),(103,10268876947),(106,314473646385435442613838282814),(107,824256599015268392),(108,684615321202122776),(109,10537345173),(111,10268876933),(112,972894627769163909),(115,314474553264303625318252920892),(116,14295408773),(117,1466515),(118,9298194957618987671645),(121,1491065),(123,3711995430812520371103193564381271),(124,77078208559963437595303977),(126,990910679572996249),(127,117657945514073),(128,103367511445551387431854102),(129,123709286195287),(130,126456051982423),(131,65287897933450026016735272),(141,1315075283132653572),(145,118209782013992),(147,9371981942711529709673),(152,83569393713185),(155,9371986438066631802943),(157,2576145825548512433959865410052175),(163,972864940955304081),(166,38388006967746293205229647),(167,801724854700769341),(169,123703179010133),(171,13872496543863264813144),(176,1139547611097374873),(177,14020088505353087230043),(183,314474553079777626240525262873),(186,125358553669749),(187,38388006967746293205024828),(196,1499315),(197,628937923042217903361168146566),(201,53802659772108899043024988),(205,136905372803112),(207,2039910),(208,14228095063),(209,11611185192),(215,132506789404712),(219,132503030849576),(223,11074052136),(225,2031798),(226,1843241),(227,136349642842136),(228,1032486727631527872911997935701),(233,2031671),(234,1116976830227611732),(235,12617965732),(237,1013428677710069917),(238,100617059360808),(240,136904768659480),(245,1026915284114505769),(250,9482765981703577305236),(252,128103373414440),(253,100616522227752),(255,792724804889280552),(256,1044931881714384936),(260,314474553079800153585719427120),(261,1080992019110461481),(262,70126183859667699789512744),(267,8377207149919331982617664127950888),(271,12685000861),(272,136905372663848),(273,1044926384022028328),(274,12282265748),(276,38388006967746293205008432),(281,123151275712597),(282,972894631594852505),(286,38388006967746293205024816),(288,11946795156),(289,1135012121404473492),(290,16980091054),(291,12282355862),(292,139100503253032),(293,38388006855147505152417817),(297,139104865656919),(299,7464808182514804135206361469042733),(300,13577312604388730871825),(302,140204578144404),(303,792723703497818151),(304,34156213156237184156237841),(305,125358822826131),(306,2324532975707915386898),(307,117109935161501),(308,12752183431),(309,38388006967746293205286972),(310,12617924741),(312,959382182505267293),(315,120960709206169),(317,972895727750684819),(320,1139548706716352662),(326,139100503122073),(328,140198000640030),(330,12282282134),(331,139650258878612),(332,1535796199658586172),(334,9187451443337139265668),(335,12617752723),(338,1022576255735541137062188507191),(339,1148544363515281623),(341,140204713124023),(342,16980287645),(343,117110606282905),(344,9187505486534479650948),(346,16845668500),(347,990909030104334489),(350,65289853518005418479853661),(352,38387564200851427920691238),(353,959367336212602920),(355,9999450136),(357,12282151060),(359,117110270582937),(361,14295408774),(362,14161313940),(365,57733181580107307199561768),(371,117110270623897),(372,990910679572848774),(377,10268876934),(378,14295441557),(383,285881050824717964453704521786352037248803854539669565),(385,7896062248092404195460),(391,103364361756712),(393,118209782341785),(401,1148518521367576616),(410,117655798071382),(420,12215107647),(437,13245334270803194994789),(447,17531416839961858464342022),(461,136354474958935),(472,292183169117072673797705031702),(475,126036604642849102045700197),(478,7221379649562506723196548432937037),(480,140204444622888),(491,59490092511740755843565005894603890720),(492,29319845722928921511911455),(508,1010265461698397453190225461277),(519,6896269356938044451899889581867012),(536,20771378191899166632398626289141383188),(538,963886880704634976),(542,7969714099905612628008),(543,14362312789),(553,20771378191898561837429411250211946516),(564,1148557009912258713),(588,3449173),(619,34156139369260889183813649),(623,1711436585126035516),(671,38387896287281850947977286),(673,3547457),(676,31133160660864922755940356),(678,8322211925),(686,111225344864159682825822285),(688,138551150108828),(689,139104932864215),(691,1139536064412590180),(692,107599010140684363212816420),(696,14020097521898996146268),(740,123709353599129),(754,1139497575264215070),(776,38387896309796549945917471),(781,108203030288100962167349295),(784,14093884498193834369086),(785,1711471770639106140),(803,38388006967745192753856543),(812,66797837569716715063312415),(818,140204444491929),(819,1135023664799686749),(844,139104932995112),(856,1135030266232430748),(860,2576175539736011340464121482543136),(866,105015642783903),(868,8486515701484524347494),(880,389298647768720209674456344162082752798742),(881,38387564200851427920633894),(913,136903627317395),(917,213858904293420),(922,1245305),(928,2400525),(930,3350799),(937,118209782268051),(943,3547421),(944,933445177517486532621052477519),(945,3547423),(950,3350823),(959,12987016787982040104977),(968,38387564200851427920756767),(969,126035018231867610875183154),(970,37783433390982036238041117),(974,100617260679231),(997,3514709),(1018,3449189),(1023,3449191),(1027,2576175540340474259280834415018016),(1032,3481969),(1035,125358553636981),(1055,4482704705576210023342435077455894),(1125,140204444491991),(1188,1008923978503233625),(1195,103367511432038939215175702),(1198,3416421),(1201,3416445),(1204,309521885785522518650746675232),(1209,544759509646406076895413289100),(1214,3383679),(1217,38388006981251043833643039),(1219,87421443301508),(1227,119305065365528),(1233,309519165702405850142901403680),(1242,140204444623064),(1249,3514721),(1254,1720444884831944759),(1260,5866771764703841648776),(1286,140200551833772),(1287,140204713124072),(1292,3383655),(1299,703187724824897537175839735820),(1301,100615582834820),(1313,3449175),(1331,9187523506980572004504),(1348,314474552895283167754157989920),(1361,131956697178221),(1365,127005875298344),(1368,1490969),(1381,3121509),(1394,79172421296209),(1399,1245225),(1403,108312969494662),(1407,1126024165952250003),(1412,136904768675993),(1416,136904768659609),(1431,11806425148020893155345),(1461,1035945576267300947),(1468,1144019321397559454),(1472,131403921899695),(1476,108203214782563847118823462),(1479,963870386419851397),(1480,314470925933343354736590790688),(1496,1135007172124975158),(1498,1135033560404377661),(1499,16912711741),(1500,1148518522240098457),(1525,13208440776058035019846),(1529,14020097521898996146236),(1532,118209782145156),(1540,107598678076773038438522948),(1562,8412688192243149996164),(1582,2352999702804366491168061698342932),(1602,140754200223897),(1613,7969817696441138839687),(1614,2393564522011669832017055712542742),(1623,14093884491596093440062),(1635,990912328840544404),(1645,824246153117843588),(1660,107598678099293235598630948),(1686,1720444885033271351),(1710,140204713124056),(1711,140754200207513),(1726,2576175540340953888138649257287712),(1737,596759038729728526199278665860),(1760,1126026365982359730),(1773,76776087826070365852573849),(1774,977398225181523992),(1806,855784545655709831)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753261 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x3b440383690d71 0x11b436184ef0d22 0x1f9401d404f8cee 0x1a44001804f042e) (w 0x12c46e846d09de 0xb2a013c02710da 0xb0c01dca2b05ea 0x176413287928097)) (q (w 0x327404e87e70c02 0x2a46be8a89100e 0x102c2588467011e 0x1a442aa804b121a) (w 0x19f443d86ad09de 0x8c4758003125a 0x6fc02c82228097 0x2aac0d782e11456))) (q (q (w 0x23ac0c4804b126a 0x7c013893b10f6 0xb8a00fc1d3000e 0x3872013c1dd06ba) (w 0x914051404b83f6 0x7a027c1dd03f6 0x1a6447d401f809a 0xa72028c01f11fe)) (q (w 0xc40c040558586 0x4c43b40318e8a 0x34b4110848510ea 0x8c01a800709de) (w 0x4c6ed88788027 0x144361801f0dca 0x1fc478401385da 0x4c034c0070d22)))) (q (q (q (w 0x1b60cd81e08027 0x62c13885cb1b25 0xd141ae803901ce 0x7745c082dd0402) (w 0xc5c35c88dd052e 0x2641338095036e 0x29409486910dca 0x8c27780810cfa)) (q (w 0x1e40c488dc80f3 0x2ba03cc1b10336 0x13bc03c80810cfa 0x1b401b806d0d5a) (w 0x14400f88fb000e 0x30405e401f8026 0x13bc34888dd0006 0x119c25881750d5a))) (q (q (w 0x3272036c02311e2 0x102c258808f014e 0x1e627786910dca 0x4c00f806d000d) (w 0x3c441f401380a2 0x110411a81410812 0x1c12988fe803f 0x4c2a6805d00a3)) (q (w 0xe6c003405d800e 0xb3c09a8972811f 0x128c2208cc70596 0x1ae400480290042) (w 0xb9c120814f03d6 0xbac47581890006 0x19f40ea8795112e 0x23c17c892d10f6))))) (q (q (q (q (w 0x1084356800709de 0xbdc02e80130046 0x43c16540098026 0x1dc30888eb1162) (w 0x102c258846700fe 0x1a4417c890d10f6 0x2417b86ad000e 0x21b2004c01300ba)) (q (w 0x2447f88fb02c2 0x7ac36b806e8043 0x6241128241012a 0x82014c0230d4a) (w 0x228a010c01305ee 0x53c16782e90cb2 0x23740c482e71936 0x23dc17a867d05d6))) (q (q (w 0x1084221846501fe 0x38400f405d8046 0xb9c64d829d15ee 0x98c46e81890006) (w 0x21b4011848505ea 0x13bc348805d05d6 0x840048013000e 0x23c2004c01305ee)) (q (w 0xc03c401388ce 0x4c478807f11ba 0x2400386910342 0x4e06c887a8013) (w 0x30d200fc03311d5 0x159c49740218ce6 0xaa02ec023125a 0x290c0634077842e)))) (q (q (q (w 0xb0465781f71086 0x110c07b807680f3 0x55c40e82f90d22 0x144486846d102e) (w 0x153400e801f00ba 0x1c27786910886 0xaf200ec0230012 0x258c0a785710ce6)) (q (w 0x34b41a5884101ce 0x1084277869108ca 0xe2a00fc5cd0cfa 0x128c43082b70082) (w 0x15c43bf830f0ce6 0x258c4e18317029e 0x210442380e7112e 0xbbc696834b0f2a))) (q (q (w 0x2c33e85cd003e 0x1ab42778691038e 0x1c17680230842 0x3da00fc01d0012) (w 0xfc472846d0cee 0x8c277892d10ea 0x2fcc0b182fe807f 0x1d844b1897d1386)) (q (w 0x16ac40f881d104e 0x1ab4277869102ae 0xb2a020c5cd0cfa 0x75447582c31456) (w 0xfc1cd804110f6 0x108400e8009000e 0xbec496403f803e 0x1e7407340518046)))))) (q (q (q (q (q (w 0x2940ee8095062e 0x1e540c4889704ce 0x19f42e6804111d6 0x7c01f803700a2) (w 0x2400384ef0d22 0xbac00fc01d0d5a 0x8c17c892c807f 0x4dc0a780e680a3)) (q (w 0x21ec47589350312 0x10203bc4210dca 0x2ac2e6807708da 0x13bc34880510cfa) (w 0x1c00f803f05ee 0x2a00fc01d0012 0x2432005c043002a 0x5622184671292))) (q (q (w 0x243447580031511 0x35f430f8a88807f 0x241c47280030002 0x2c2778691125a) (w 0x10401f40438046 0x2c00a80430b9a 0x1c277801d003e 0x7d4352400b8012)) (q (w 0x33e460481cd06f2 0xbd4232809f0fe2 0x110c07f803511f2 0x51c37088a2802b) (w 0xa145728889003b 0x18cc2ae84470a5e 0x17d429f80d500fa 0x23e4043846509de)))) (q (q (q (w 0x3fc156803505ea 0x21143b187ff1022 0x194c4e688491086 0xd2c2778443002a) (w 0x111c00e8854802b 0x1d8c3ff807d17d6 0x203442488430032 0x1b8c04f8caf03e6)) (q (w 0xd2c23284ef0bea 0xbd444488f9035a 0x174407f82ad006a 0x168422180150b9e) (w 0x240058081033e 0xc200ac8ff000e 0x5041fc88a301e2 0x21540fc81ad028e))) (q (q (w 0xab417a8b111112 0x21243f2876310da 0x4ec049826103e6 0x17d43718caf132e) (w 0x1a6c00384ef0b42 0x67c1a580090842 0x5400588ff0102 0x237200ac2eb05da)) (q (w 0x1a6c436899700aa 0x12443a40198842 0xa446e401d8046 0x47c031401f85ea) (w 0x7bc18b82e103ae 0xc0c1a282c11722 0x62401480e905a6 0x7c43588770262))))) (q (q (q (q (w 0xd427784430dca 0x8c30e8019003a 0x108434d88ff132e 0x1d8c12d81808033) (w 0x228c3b6884900f2 0x3c41fc82c1195e 0xb843f283450d8a 0x13c124800505ba)) (q (w 0xab446e88890312 0x67c27780810b42 0x6447f81b1006e 0x1c004800b002a) (w 0x1417b8018800b 0x2c0048007002a 0x566af886c800b 0x534104831d0115))) (q (q (w 0x1734277826b0b42 0x6c44b4808d11f2 0x13bc040867d0b9a 0xdc00a86ad006a) (w 0x1874361871b002a 0x2400580050dca 0x6840034005800e 0x140344009800a)) (q (w 0x24002800700da 0x22414b400591ea 0x41c09f40078312 0x128c4c188aa8013) (w 0x44413d843c8017 0x370200ac47d037a 0x4743a982811556 0x924136800d083a)))) (q (q (q (w 0x6601181890246 0x7600280f30021 0x5c1898b7900bd 0x7443680178246) (w 0x13400281c50dca 0x71400a8734803f 0x23cc00f88fd000a 0x7e00281c50176)) (q (w 0x23ea014c0110009 0xbd4004401f803e 0xbca004c1bd0906 0x91436280950096) (w 0x9c0c488ff0492 0x11ac1254027821e 0x2ec023801c8063 0xb2a01bc005038a))) (q (q (w 0xbd4241805b0226 0x7140c4809910da 0xdc002804d0046 0x14081801e807f) (w 0x10601f80050022 0x1c412580d71161 0x24342a6840b08d6 0xfc020812905f6)) (q (w 0x62400281c5003e 0x140e280bb006e 0x5400b401f91f6 0x714372886d003a) (w 0x5da00ac8f3000a 0x5e00f823d06e6 0x2fe40df801b00e9 0x62400c8245048e))))))) (q (q (q (q (q (q (w 0x23fc0e28563008e 0x6600a88f3000a 0xc5c195809b112d 0x218402b81fe8037) (w 0x150c1bb8b2f04f2 0x6fc00d8bf31076 0x2aac14a875317f2 0xc0918017126a)) (q (w 0x7c0238067125a 0x8c17d8005038a 0x761b782288037 0x2394473801706d2) (w 0x2ed201bc023003e 0x7c1b98369047a 0x7400b403f8d86 0xfc47c801d803e))) (q (q (w 0xd401b80b10102 0x140e286e50036 0xda400e401b85da 0x245419a8017802e) (w 0x5417d80190036 0x1d9408d40158046 0x6fc16d40198e56 0x96c0a4837e8037)) (q (w 0x20440c0817d04ae 0xe44223876312ba 0x212442088450582 0x30c1a780f70f22) (w 0x71401385e50a02 0x23fc009828d010a 0x17d42d58679000a 0x1a6c02e8555003e)))) (q (q (q (w 0x110c17780330006 0x1cd2009c2fb002a 0xcc0c481c5004a 0x110c009802b05de) (w 0x191a009c015000a 0x242e488a11762 0x7c295843511ca 0x4c36180150886)) (q (w 0x1cd41778005038a 0x2c07e401d8046 0x241c2418009029e 0x4c33b801502a6) (w 0x62439a8005038a 0xb72005c023003a 0x90c32388ad1556 0xbd400485c9029e))) (q (q (w 0x1b0c00a8153003e 0x62439a8005038a 0x4c0058017003a 0xc3c18b86468013) (w 0xb840878a2b114a 0x5c00486c91556 0x1cd400e81890016 0x540a98443003e)) (q (w 0x2600281c50026 0x2e5da86471159 0xc5c2b48acb17e5 0x1a9c04a81cd0b3e) (w 0x110433982d506f2 0x7c26980a503b6 0x23f2009c0050902 0x2401440178012))))) (q (q (q (q (w 0x75a00ecab10013 0x9618b8841076e 0x5c00a80c50009 0x7c5db8176804f) (w 0x4c00580270d86 0x49413483450102 0x26400382631456 0x7c00286e50902)) (q (w 0xd40c480150886 0x9c361801d002e 0x5bc455400b8046 0x5400f89071256) (w 0x8c0138017006a 0x188401281768027 0x2e240f782dd068a 0x1a442fa85a106d6))) (q (q (w 0x173400e8189002a 0x22b200fc027003e 0x7c4848b6b0062 0x2c0ba80090026) (w 0x5c01a80150886 0x336a004c023004e 0x120404c800704c6 0x5c0c480050dca)) (q (w 0x1e0118009003a 0x9c0ba801f11ed 0xd447c8023000e 0x1600281c5002e) (w 0x8c157830f0041 0x289c11d8018800f 0x262118425054a 0xbc13b82a709c5)))) (q (q (q (w 0xf2005cddd00ca 0x97457f4013800a 0xec4364015801a 0x200bc1890132) (w 0x5c0668045024e 0x8c0e1857b0026 0xd7c0504001800a 0xb4c00a40138312)) (q (w 0x617d8000802b 0x28340d182db03ad 0x7ec17082dd0072 0x62404c8267002a) (w 0x447e40158026 0x24e400b80448003 0x6c1874017800a 0xb744368a2b00b2))) (q (q (w 0x62400b8aab05c2 0x23f40e1800105f6 0x5e06d89d88003 0x50200cc0051201) (w 0x23c400dc2f5090a 0x2c479401d8002 0x3574332869b006a 0x1ac430b400b890a)) (q (w 0x9742b0806f0e06 0x1f4152808a803f 0x12d425387f106ee 0x64c2b287990ffa) (w 0x23ec5518349012e 0x8c33e855511ba 0x19cc20482d5039a 0x121417a8b8f0562)))))) (q (q (q (q (q (w 0x8c01a81050886 0x60c0c2801e8043 0x7e17a81b5130e 0x2c442cf80210101) (w 0x7c47a8199062e 0xd433284851aba 0x51447f800b11f2 0xbd424280071aba)) (q (w 0x400c83c1006a 0x2e00e88f1000f 0x1e00080070035 0x159400483d7081d) (w 0x12643fa89c30c36 0x20d441c875f1432 0x137c1be883b105e 0x23d434b84bd0862))) (q (q (w 0xb1c5db88fb1546 0xb4584859f11ba 0x155439180df001a 0x23fc05980db0102) (w 0xf0433288f308d2 0x5d401180010032 0x23cc23488ff0332 0x23e401180010032)) (q (w 0x11fc391843d0282 0x1c000803511e6 0x12640654007803a 0x4f426f80b3106a) (w 0x215400b81bb176e 0xf642d084d71146 0x23e446e88fb1546 0x1534258806b0816)))) (q (q (q (w 0x23d411980810046 0xf0401a801d000e 0x1e00080190cca 0x1e3413c825f05ad) (w 0x72434b84b11346 0x237447d88f50692 0xa8401a88f711f2 0x664011800100ea)) (q (w 0xc3c0df8145062e 0x167c47f800d01be 0x11fc39181150222 0x19941e08b0908d2) (w 0x1c07880010032 0x2e42a440098016 0x1ec06583bd1112 0x20d427284990fea))) (q (q (w 0x137c4ab810108a2 0x83415a869f0fa2 0x6ec0a381c9062e 0x3c06f830f037e) (w 0x135c4c3810d10aa 0x2a8c45185550b42 0xec447b88f911f6 0x41425886650466)) (q (w 0x41e080f1006a 0x23d421f80230816 0x1c005800911e6 0x1e00080190cca) (w 0x23dc47c819311f5 0x23c425880098046 0x3ac06788f511fe 0x7e40068b11141e))))) (q (q (q (q (w 0x1994003805900a6 0x400c83c1006a 0x23ea003cab110da 0x2e00080190782) (w 0x87c0eb829f0645 0x23c2006c0070026 0xd42ac8019002a 0x3e0118001000e)) (q (w 0x73441c862303ad 0x2cc06584530f96 0x102c0c485a10326 0xa6403940138b9a) (w 0x46c3a08060802b 0x59c67c82590476 0xdf43af87f51022 0x20ec41a883706f6))) (q (q (w 0x168405984df0862 0x2a8c4448bb70cfe 0x23fc47b88f90012 0x64155800d0cce) (w 0x2c30e800f0842 0xc0c48001006a 0x23ca004c023000e 0x2edc46584bd002a)) (q (w 0x23d40088aa31112 0x23fc00683c1001e 0x1a6c00380190556 0x601180090002) (w 0x2003c9b511f5 0x265c003400985d6 0xbe400040078d36 0x1c006c8fd0017)))) (q (q (q (w 0xbdc00040078032 0x12447e4007800e 0x2c000802310da 0xbdc47880070c3a) (w 0x2e21080078002 0x343858c8515dd 0x21aa007c0010032 0xd417b82eb0106)) (q (w 0x8c000800f001a 0x2bbc07c80008023 0x64006800f0022 0x2cc165400f8002) (w 0x13c41d88c5d01e2 0x237414880030023 0x1a5425886a50916 0x23cc47a84670816))) (q (q (w 0x1c2c007843f02ea 0x1c004800d0032 0xd447c80230016 0x444554015801a) (w 0x24c40c480031772 0x102c233817511ca 0x3c21f84b111e6 0x2c0028023000e)) (q (w 0x23ec00988dc8007 0x1a5425880090006 0x10fc47988f508ce 0x299c0038015001e) (w 0xd400a820b001e 0x8c0058001001a 0x714006803511f2 0x2)))))))) (w 0x0 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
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
  intro h28 h32 h36 h64 h100 h122 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have good : Claims4 f s2753261 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3789,(R u1 Z3 1),(R u1 Z3 1)⟩,Z971,Z2052,Z2824⟩,⟨⟨(R Z349 u69 69),Z3940,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1195,Z2261,(R u57 Z2953 57)⟩,⟨⟨Z531,(R (R Z4113 u36 36) u100 100),Z531,Z531⟩,(R u21 Z1452 21),Z2401,(R Z3262 u123 123)⟩,⟨Z749,(R (R Z1735 u33 33) u36 36),Z2613,Z3557⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3860,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1037 u92 92),Z2117,Z2862⟩,⟨⟨(R u1 Z417 1),Z3965,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1235,(R u101 Z2313 101),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z557,Z4133,Z557,Z557⟩,Z1510,Z2426,Z3317⟩,⟨Z784,(R (R Z1813 u97 97) u100 100),Z2648,Z3632⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3882,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1104 85),(R Z2169 u122 122),Z2900⟩,⟨⟨Z475,Z4031,Z475,Z475⟩,Z1313,Z2353,(R Z3155 u117 117)⟩,⟨⟨(R Z615 u92 92),Z4165,(R Z615 u92 92),(R Z615 u92 92)⟩,(R Z1547 u96 96),Z2475,Z3375⟩,⟨Z814,(R u101 Z1933 101),Z2691,Z3694⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3915,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1145 21),(R Z2221 u123 123),(R u57 Z2924 57)⟩,⟨⟨Z500,Z4055,Z500,Z500⟩,(R (R Z1391 u92 92) u123 123),Z2376,(R Z3209 u122 122)⟩,⟨Z678,Z1598,Z2560,Z3460⟩,⟨Z925,(R u101 Z1995 101),Z2792,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3820,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z983 u81 81),Z2064,Z2839⟩,⟨⟨Z369,(R (R Z3949 u36 36) u100 100),Z369,Z369⟩,(R u32 Z1200 32),(R Z2270 u100 100),(R u57 Z3000 57)⟩,⟨⟨Z541,Z4117,Z541,Z541⟩,(R u85 Z1475 85),Z2411,Z3293⟩,⟨Z761,(R (R Z1760 u97 97) u100 100),Z2619,Z3569⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3864,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2138,Z2869⟩,⟨⟨(R u65 Z443 65),Z3972,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u121 Z1265 121),Z2333,(R (R Z3104 u92 92) u122 122)⟩,⟨⟨Z565,Z4140,Z565,Z565⟩,(R u32 Z1515 32),Z2432,Z3322⟩,⟨Z790,(R u101 Z1891 101),Z2654,Z3644⟩⟩,⟨⟨⟨Z139,Z3886,Z139,Z139⟩,(R u85 Z1109 85),Z2188,Z2908⟩,⟨⟨Z479,(R (R Z4038 u36 36) u100 100),Z479,Z479⟩,(R (R Z1337 u92 92) u122 122),Z2359,(R Z3180 u64 64)⟩,⟨Z621,(R u32 Z1559 32),Z2483,Z3412⟩,⟨(R Z826 u96 96),(R u101 Z1939 101),(R Z2699 u100 100),Z3712⟩⟩,⟨⟨⟨Z288,Z3923,Z288,Z288⟩,(R u85 Z1158 85),Z2226,(R u121 Z2939 121)⟩,⟨⟨Z504,Z4061,Z504,Z504⟩,(R u28 Z1398 28),Z2385,(R Z3233 u64 64)⟩,⟨Z705,(R u32 (R u28 Z1607 28) 32),Z2567,Z3500⟩,⟨Z929,(R u101 Z2000 101),Z2797,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3829,(R u1 Z39 1),(R u1 Z39 1)⟩,Z990,(R u57 Z2076 57),Z2849⟩,⟨⟨Z401,Z3953,Z401,Z401⟩,Z1215,(R u37 Z2278 37),(R u57 Z3011 57)⟩,⟨⟨Z545,Z4123,Z545,Z545⟩,(R u85 Z1487 85),Z2415,Z3301⟩,⟨Z773,Z1785,Z2636,Z3591⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3874,(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2142,(R Z2880 u64 64)⟩,⟨⟨Z455,Z3978,Z455,Z455⟩,(R u121 Z1277 121),Z2341,(R u57 Z3112 57)⟩,⟨⟨Z595,Z4147,Z595,Z595⟩,Z1520,(R Z2456 u64 64),Z3328⟩,⟨(R u32 Z796 32),(R u37 Z1907 37),Z2675,Z3661⟩⟩,⟨⟨⟨Z173,Z3901,Z173,Z173⟩,Z1129,Z2194,(R u57 Z2914 57)⟩,⟨⟨Z489,Z4042,Z489,Z489⟩,Z1341,Z2367,(R Z3184 u64 64)⟩,⟨(R Z643 u5 5),Z1569,Z2487,Z3427⟩,⟨Z901,(R u37 Z1961 37),Z2766,Z3718⟩⟩,⟨⟨⟨(R Z323 u5 5),Z3930,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1168 85),Z2235,(R u121 Z2943 121)⟩,⟨⟨Z512,(R (R Z4103 u36 36) u100 100),Z512,Z512⟩,(R u32 (R u28 Z1405 28) 32),Z2389,Z3241⟩,⟨Z718,(R u32 (R u28 Z1612 28) 32),(R Z2588 u122 122),Z3517⟩,⟨Z943,Z2025,(R Z2804 u117 117),Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3837,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1019,(R u121 Z2100 121),(R Z2856 u117 117)⟩,⟨⟨Z405,Z3959,Z405,Z405⟩,Z1224,(R u37 Z2296 37),(R u57 Z3015 57)⟩,⟨⟨Z550,Z4129,Z550,Z550⟩,(R u32 Z1501 32),Z2420,(R Z3313 u96 96)⟩,⟨Z777,Z1809,(R Z2644 u123 123),Z3615⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3878,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1081 21),(R Z2164 u122 122),Z2886⟩,⟨⟨Z466,Z4018,Z466,Z466⟩,Z1296,Z2346,(R u121 Z3138 121)⟩,⟨⟨Z604,Z4153,Z604,Z604⟩,Z1543,(R Z2461 u64 64),Z3341⟩,⟨Z807,(R u37 Z1911 37),Z2682,Z3668⟩⟩,⟨⟨⟨Z181,Z3908,Z181,Z181⟩,(R u21 Z1140 21),Z2214,(R u57 Z2920 57)⟩,⟨⟨Z496,Z4048,Z496,Z496⟩,Z1381,Z2371,Z3204⟩,⟨Z648,Z1592,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3446⟩,⟨Z921,(R u37 Z1974 37),Z2771,Z3724⟩⟩,⟨⟨⟨Z334,Z3936,Z334,Z334⟩,Z1182,Z2253,(R u57 Z2948 57)⟩,⟨⟨Z522,(R (R Z4107 u36 36) u100 100),Z522,Z522⟩,(R u32 (R u28 Z1412 28) 32),Z2394,Z3257⟩,⟨Z724,Z1712,(R Z2593 u122 122),Z3524⟩,⟨Z967,Z2045,Z2813,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3791,(R u1 Z9 1),(R u1 Z9 1)⟩,Z972,Z2057,(R Z2829 u53 53)⟩,⟨⟨(R Z352 u69 69),Z3943,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u32 Z1196 32),Z2262,(R u57 Z2954 57)⟩,⟨⟨Z532,Z4114,Z532,Z532⟩,(R u21 Z1458 21),Z2406,(R Z3263 u123 123)⟩,⟨Z756,Z1755,Z2615,Z3560⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3861,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1039 u92 92),Z2119,Z2863⟩,⟨⟨(R u1 Z420 1),(R (R Z3969 u36 36) u100 100),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u57 Z1242 57),Z2329,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨Z558,Z4134,Z558,Z558⟩,(R u32 Z1511 32),Z2427,Z3318⟩,⟨(R u32 Z785 32),(R (R Z1814 u97 97) u100 100),Z2649,Z3635⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3883,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1106 85),Z2170,Z2902⟩,⟨⟨Z476,Z4032,Z476,Z476⟩,Z1319,Z2354,Z3158⟩,⟨⟨(R Z616 u92 92),Z4166,(R Z616 u92 92),(R Z616 u92 92)⟩,(R Z1550 u96 96),Z2477,Z3385⟩,⟨Z816,(R u101 Z1936 101),(R Z2694 u100 100),Z3707⟩⟩,⟨⟨⟨Z284,Z3918,Z284,Z284⟩,Z1154,(R Z2222 u123 123),(R u57 Z2925 57)⟩,⟨⟨Z501,Z4056,Z501,Z501⟩,(R (R Z1392 u92 92) u123 123),Z2379,(R Z3210 u122 122)⟩,⟨Z683,Z1599,Z2562,Z3467⟩,⟨Z926,(R u101 Z1996 101),Z2793,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3823,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z985 u81 81),(R u57 Z2067 57),Z2840⟩,⟨⟨Z378,Z3950,Z378,Z378⟩,(R u32 Z1202 32),(R Z2271 u100 100),(R u57 Z3001 57)⟩,⟨⟨Z542,Z4120,Z542,Z542⟩,(R u85 Z1478 85),Z2412,Z3295⟩,⟨Z762,(R (R Z1761 u97 97) u100 100),Z2623,Z3570⟩⟩,⟨⟨⟨Z87,Z3866,Z87,Z87⟩,(R u85 Z1060 85),Z2139,Z2872⟩,⟨⟨(R u65 Z446 65),Z3973,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u121 Z1268 121),Z2335,Z3105⟩,⟨⟨Z566,Z4141,Z566,Z566⟩,(R u32 Z1516 32),Z2435,Z3323⟩,⟨(R u32 Z791 32),(R u101 Z1895 101),Z2658,Z3645⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3895,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u85 Z1110 85),Z2191,Z2909⟩,⟨⟨Z480,Z4039,Z480,Z480⟩,(R (R Z1338 u92 92) u122 122),Z2361,(R Z3181 u64 64)⟩,⟨Z622,(R u32 Z1560 32),Z2484,Z3420⟩,⟨(R Z827 u96 96),(R u101 Z1941 101),Z2753,Z3713⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3924,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1159 85),Z2227,(R u121 Z2940 121)⟩,⟨⟨Z505,Z4062,Z505,Z505⟩,(R u32 (R u28 Z1399 28) 32),Z2386,(R Z3234 u64 64)⟩,⟨Z707,(R u32 Z1608 32),Z2580,Z3501⟩,⟨(R Z932 u81 81),Z2011,Z2799,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3830,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u28 Z991 28),(R u57 Z2080 57),Z2850⟩,⟨⟨Z402,Z3954,Z402,Z402⟩,Z1218,(R u37 Z2285 37),(R u57 Z3012 57)⟩,⟨⟨Z546,Z4124,Z546,Z546⟩,(R u85 Z1488 85),Z2416,Z3302⟩,⟨Z774,(R (R Z1787 u33 33) u36 36),Z2639,Z3596⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3875,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1076,Z2143,(R Z2881 u64 64)⟩,⟨⟨Z459,Z3979,Z459,Z459⟩,(R Z1282 u81 81),Z2342,(R u57 Z3117 57)⟩,⟨⟨Z596,Z4150,Z596,Z596⟩,Z1532,(R Z2458 u64 64),Z3331⟩,⟨(R u32 Z797 32),(R u37 Z1908 37),Z2677,Z3663⟩⟩,⟨⟨⟨Z175,Z3902,Z175,Z175⟩,(R u21 Z1130 21),Z2195,(R u57 Z2915 57)⟩,⟨⟨Z491,Z4043,Z491,Z491⟩,Z1355,Z2368,Z3193⟩,⟨(R Z644 u5 5),Z1571,Z2488,Z3430⟩,⟨Z903,(R u37 Z1969 37),Z2767,Z3719⟩⟩,⟨⟨⟨(R Z326 u5 5),Z3931,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1169 85),Z2236,(R u121 Z2944 121)⟩,⟨⟨Z516,(R (R Z4104 u36 36) u100 100),Z516,Z516⟩,(R u32 (R u28 Z1406 28) 32),Z2390,Z3246⟩,⟨Z719,(R u32 (R u28 Z1617 28) 32),(R Z2589 u122 122),Z3519⟩,⟨Z954,Z2031,Z2806,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3854,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1025,(R u121 Z2102 121),(R Z2858 u117 117)⟩,⟨⟨Z406,Z3960,Z406,Z406⟩,Z1227,Z2299,Z3052⟩,⟨⟨Z551,Z4130,Z551,Z551⟩,(R u32 Z1503 32),Z2421,(R Z3314 u96 96)⟩,⟨(R u32 Z780 32),Z1810,(R Z2645 u123 123),Z3618⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3879,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1082 21),(R Z2166 u122 122),Z2889⟩,⟨⟨Z469,(R (R Z4022 u36 36) u100 100),Z469,Z469⟩,(R u28 Z1300 28),Z2347,(R u121 Z3143 121)⟩,⟨⟨Z606,Z4162,Z606,Z606⟩,Z1544,Z2467,Z3352⟩,⟨Z808,(R u37 Z1912 37),Z2684,Z3670⟩⟩,⟨⟨⟨Z184,Z3909,Z184,Z184⟩,(R u21 Z1141 21),(R Z2217 u123 123),(R u57 Z2921 57)⟩,⟨⟨Z497,Z4049,Z497,Z497⟩,Z1384,Z2372,(R Z3205 u122 122)⟩,⟨(R Z669 u69 69),Z1595,Z2541,Z3447⟩,⟨Z922,(R u101 Z1985 101),(R Z2778 u53 53),Z3735⟩⟩,⟨⟨⟨Z335,Z3937,Z335,Z335⟩,Z1189,Z2255,(R u57 Z2949 57)⟩,⟨⟨Z525,(R (R Z4110 u36 36) u100 100),Z525,Z525⟩,(R u32 (R u28 Z1413 28) 32),Z2398,(R Z3258 u123 123)⟩,⟨Z740,Z1729,Z2594,Z3525⟩,⟨Z968,Z2046,Z2814,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3792,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z980,(R Z2058 u100 100),Z2837⟩,⟨⟨Z360,Z3944,Z360,Z360⟩,(R u32 Z1197 32),Z2265,(R u57 Z2955 57)⟩,⟨⟨Z533,Z4115,Z533,Z533⟩,(R u21 Z1467 21),Z2408,Z3291⟩,⟨Z757,Z1757,Z2616,Z3564⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3862,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1040 u92 92),Z2132,Z2865⟩,⟨⟨(R u65 Z434 65),Z3970,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u57 Z1248 57),Z2330,(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨Z560,Z4138,Z560,Z560⟩,(R u32 Z1512 32),Z2428,Z3319⟩,⟨(R u32 Z787 32),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2651,Z3641⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3884,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1107 85),Z2175,Z2906⟩,⟨⟨Z477,Z4033,Z477,Z477⟩,Z1331,Z2356,Z3178⟩,⟨⟨(R Z617 u92 92),Z4167,(R Z617 u92 92),(R Z617 u92 92)⟩,Z1553,Z2480,Z3390⟩,⟨Z821,(R u101 Z1937 101),(R Z2696 u100 100),Z3708⟩⟩,⟨⟨⟨Z285,Z3919,Z285,Z285⟩,(R u85 Z1156 85),Z2223,(R u57 Z2926 57)⟩,⟨⟨Z502,Z4057,Z502,Z502⟩,(R Z1393 u123 123),Z2382,Z3211⟩,⟨Z694,(R Z1600 u96 96),Z2563,Z3488⟩,⟨Z927,(R u101 Z1997 101),Z2794,Z3758⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3826,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R Z988 u81 81),(R u57 Z2070 57),Z2841⟩,⟨⟨Z391,Z3951,Z391,Z391⟩,Z1205,(R Z2273 u100 100),(R u57 Z3002 57)⟩,⟨⟨Z543,Z4121,Z543,Z543⟩,(R u85 Z1481 85),Z2413,Z3296⟩,⟨Z771,Z1765,Z2627,Z3574⟩⟩,⟨⟨⟨Z88,Z3868,Z88,Z88⟩,(R u85 Z1062 85),Z2140,Z2875⟩,⟨⟨(R u65 Z447 65),Z3974,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u121 Z1271 121),Z2336,(R u57 Z3106 57)⟩,⟨⟨Z587,Z4145,Z587,Z587⟩,Z1518,Z2437,Z3325⟩,⟨(R u32 Z793 32),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2660,Z3649⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3896,(R Z165 u36 36),(R Z165 u36 36)⟩,(R u85 Z1111 85),Z2192,Z2910⟩,⟨⟨Z486,Z4040,Z486,Z486⟩,(R Z1339 u122 122),Z2362,(R Z3182 u64 64)⟩,⟨Z630,(R u32 Z1562 32),Z2485,Z3424⟩,⟨Z883,(R u37 Z1959 37),Z2764,Z3715⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z3928 u36 36) u100 100),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1166 85),Z2229,(R u121 Z2941 121)⟩,⟨⟨Z506,Z4063,Z506,Z506⟩,(R u32 (R u28 Z1400 28) 32),Z2387,(R Z3235 u64 64)⟩,⟨Z713,(R u32 Z1609 32),Z2583,Z3506⟩,⟨(R Z934 u81 81),Z2019,(R Z2802 u117 117),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3833,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1012,(R u121 Z2093 121),Z2851⟩,⟨⟨Z403,Z3957,Z403,Z403⟩,Z1220,(R u37 Z2290 37),(R u57 Z3013 57)⟩,⟨⟨Z547,Z4125,Z547,Z547⟩,Z1496,Z2417,Z3304⟩,⟨Z775,(R (R Z1788 u33 33) u36 36),(R Z2641 u123 123),Z3613⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3876,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1077 21),Z2152,(R Z2884 u64 64)⟩,⟨⟨Z463,Z3980,Z463,Z463⟩,Z1288,Z2343,(R u57 Z3118 57)⟩,⟨⟨Z598,Z4151,Z598,Z598⟩,Z1533,(R Z2459 u64 64),Z3333⟩,⟨Z804,(R u37 Z1909 37),Z2678,Z3665⟩⟩,⟨⟨⟨Z178,(R (R Z3906 u36 36) u100 100),Z178,Z178⟩,(R u21 Z1132 21),Z2203,(R u57 Z2917 57)⟩,⟨⟨Z492,Z4046,Z492,Z492⟩,Z1358,Z2369,Z3199⟩,⟨Z645,Z1572,(R u57 Z2490 57),Z3439⟩,⟨(R Z904 u17 17),(R u37 Z1970 37),Z2768,Z3721⟩⟩,⟨⟨⟨Z331,Z3932,Z331,Z331⟩,(R u85 Z1170 85),Z2250,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z519,(R (R Z4105 u36 36) u100 100),Z519,Z519⟩,(R u32 (R u28 Z1407 28) 32),Z2391,Z3247⟩,⟨Z720,(R u32 (R u28 Z1618 28) 32),(R Z2591 u122 122),Z3521⟩,⟨Z956,(R Z2033 u36 36),Z2811,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3858,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1031,(R u121 Z2106 121),Z2859⟩,⟨⟨(R u1 Z408 1),Z3963,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1230 u96 96),(R u101 Z2304 101),(R Z3073 u64 64)⟩,⟨⟨Z554,Z4131,Z554,Z554⟩,(R u32 Z1504 32),Z2424,(R Z3315 u96 96)⟩,⟨Z781,Z1811,(R Z2646 u123 123),Z3619⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3880,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1085 21),(R Z2167 u122 122),Z2894⟩,⟨⟨Z472,Z4024,Z472,Z472⟩,(R u28 Z1302 28),Z2348,(R u121 Z3144 121)⟩,⟨⟨(R Z612 u92 92),Z4163,(R Z612 u92 92),(R Z612 u92 92)⟩,Z1545,Z2471,Z3353⟩,⟨Z810,(R u37 Z1913 37),Z2686,Z3689⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3911,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u21 Z1142 21),(R Z2219 u123 123),(R u57 Z2922 57)⟩,⟨⟨Z498,(R (R Z4053 u36 36) u100 100),Z498,Z498⟩,(R (R Z1389 u92 92) u123 123),Z2374,(R Z3206 u122 122)⟩,⟨(R Z670 u69 69),Z1596,Z2547,Z3449⟩,⟨Z923,(R u101 Z1986 101),Z2790,Z3742⟩⟩,⟨⟨⟨Z344,Z3938,Z344,Z344⟩,(R u32 Z1190 32),Z2256,(R u57 Z2951 57)⟩,⟨⟨Z528,(R (R Z4111 u36 36) u100 100),Z528,Z528⟩,Z1447,Z2399,(R Z3259 u123 123)⟩,⟨Z747,Z1732,Z2601,Z3540⟩,⟨Z969,Z2047,Z2815,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3816,(R u65 Z19 65),(R u65 Z19 65)⟩,Z982,(R Z2060 u100 100),Z2838⟩,⟨⟨Z363,Z3945,Z363,Z363⟩,(R u32 Z1199 32),Z2268,(R u57 Z2956 57)⟩,⟨⟨Z539,Z4116,Z539,Z539⟩,Z1470,Z2409,Z3292⟩,⟨Z760,Z1758,Z2618,Z3568⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3863,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1041 u92 92),Z2135,Z2866⟩,⟨⟨(R u65 Z441 65),Z3971,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1256 u17 17),Z2332,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨Z564,Z4139,Z564,Z564⟩,(R u32 Z1513 32),Z2430,Z3321⟩,⟨(R u32 Z789 32),(R u101 Z1889 101),Z2652,Z3642⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3885,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1108 85),Z2179,Z2907⟩,⟨⟨Z478,Z4034,Z478,Z478⟩,(R (R Z1336 u92 92) u122 122),Z2358,(R Z3179 u64 64)⟩,⟨Z619,(R u32 Z1557 32),Z2482,Z3399⟩,⟨(R Z824 u96 96),(R u101 Z1938 101),(R Z2697 u100 100),Z3710⟩⟩,⟨⟨⟨Z287,Z3922,Z287,Z287⟩,(R u85 Z1157 85),Z2224,(R u57 Z2929 57)⟩,⟨⟨Z503,Z4058,Z503,Z503⟩,(R u32 (R u28 Z1395 28) 32),Z2383,(R Z3232 u64 64)⟩,⟨Z697,(R Z1603 u96 96),Z2565,Z3491⟩,⟨Z928,(R u101 Z1998 101),Z2796,Z3759⟩⟩⟩,⟨⟨⟨⟨Z35,Z3827,Z35,Z35⟩,Z989,(R u57 Z2074 57),Z2842⟩,⟨⟨Z400,Z3952,Z400,Z400⟩,Z1214,(R Z2274 u100 100),(R u57 Z3010 57)⟩,⟨⟨Z544,Z4122,Z544,Z544⟩,(R u85 Z1482 85),Z2414,Z3298⟩,⟨Z772,Z1782,Z2630,Z3579⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3873,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1066 85),Z2141,Z2878⟩,⟨⟨(R u65 Z450 65),Z3977,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u121 Z1274 121),Z2340,(R u57 Z3111 57)⟩,⟨⟨Z592,Z4146,Z592,Z592⟩,Z1519,Z2453,Z3327⟩,⟨(R u32 Z794 32),(R u37 Z1906 37),Z2662,Z3651⟩⟩,⟨⟨⟨Z172,Z3897,Z172,Z172⟩,(R u85 Z1112 85),Z2193,Z2911⟩,⟨⟨Z488,Z4041,Z488,Z488⟩,(R (R Z1340 u92 92) u122 122),Z2366,Z3183⟩,⟨(R Z640 u5 5),(R u32 Z1563 32),Z2486,Z3425⟩,⟨Z899,(R u37 Z1960 37),Z2765,Z3716⟩⟩,⟨⟨⟨Z300,Z3929,Z300,Z300⟩,(R u85 Z1167 85),Z2230,(R u121 Z2942 121)⟩,⟨⟨Z507,Z4064,Z507,Z507⟩,(R u32 (R u28 Z1401 28) 32),Z2388,(R Z3236 u64 64)⟩,⟨Z717,(R u32 (R u28 Z1611 28) 32),Z2586,Z3508⟩,⟨Z936,Z2020,(R Z2803 u117 117),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3835,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1018,(R u121 Z2096 121),(R Z2855 u117 117)⟩,⟨⟨Z404,Z3958,Z404,Z404⟩,Z1221,(R u37 Z2291 37),(R u57 Z3014 57)⟩,⟨⟨Z548,Z4126,Z548,Z548⟩,Z1500,Z2418,Z3307⟩,⟨Z776,Z1808,(R Z2642 u123 123),Z3614⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3877,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1080 21),Z2156,(R Z2885 u64 64)⟩,⟨⟨Z465,Z4017,Z465,Z465⟩,Z1294,Z2345,(R u121 Z3132 121)⟩,⟨⟨Z600,Z4152,Z600,Z600⟩,Z1536,(R Z2460 u64 64),Z3339⟩,⟨Z805,(R u37 Z1910 37),Z2680,Z3666⟩⟩,⟨⟨⟨Z179,Z3907,Z179,Z179⟩,(R u21 Z1133 21),Z2205,(R u57 Z2919 57)⟩,⟨⟨Z495,Z4047,Z495,Z495⟩,Z1367,Z2370,Z3200⟩,⟨Z647,Z1591,(R u121 Z2516 121),Z3445⟩,⟨Z920,(R u37 Z1972 37),Z2770,Z3722⟩⟩,⟨⟨⟨Z333,Z3933,Z333,Z333⟩,(R u85 Z1171 85),Z2252,(R u57 Z2947 57)⟩,⟨⟨Z521,(R (R Z4106 u36 36) u100 100),Z521,Z521⟩,(R u32 (R u28 Z1411 28) 32),Z2392,Z3252⟩,⟨Z723,(R (R u32 Z1630 32) u64 64),(R Z2592 u122 122),Z3522⟩,⟨(R Z957 u17 17),(R Z2034 u36 36),Z2812,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3859,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1036 u92 92),(R Z2112 u97 97),Z2860⟩,⟨⟨(R u1 Z414 1),Z3964,(R u1 Z414 1),(R u1 Z414 1)⟩,(R Z1232 u96 96),(R u101 Z2311 101),Z3095⟩,⟨⟨Z555,Z4132,Z555,Z555⟩,Z1507,Z2425,(R Z3316 u96 96)⟩,⟨(R u32 Z783 32),(R (R Z1812 u97 97) u100 100),Z2647,Z3620⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3881,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1103 85),(R Z2168 u122 122),Z2896⟩,⟨⟨Z474,Z4025,Z474,Z474⟩,Z1305,Z2349,(R u121 Z3150 121)⟩,⟨⟨(R Z614 u92 92),Z4164,(R Z614 u92 92),(R Z614 u92 92)⟩,Z1546,Z2473,Z3372⟩,⟨Z812,(R u101 Z1932 101),Z2688,Z3690⟩⟩,⟨⟨⟨Z261,Z3914,Z261,Z261⟩,(R u21 Z1144 21),(R Z2220 u123 123),(R u57 Z2923 57)⟩,⟨⟨Z499,Z4054,Z499,Z499⟩,(R (R Z1390 u92 92) u123 123),Z2375,(R Z3207 u122 122)⟩,⟨Z671,Z1597,Z2553,Z3458⟩,⟨Z924,(R u101 Z1987 101),Z2791,Z3746⟩⟩,⟨⟨⟨Z346,Z3939,Z346,Z346⟩,(R u32 Z1191 32),Z2259,(R u57 Z2952 57)⟩,⟨⟨Z530,(R (R Z4112 u36 36) u100 100),Z530,Z530⟩,(R u21 Z1449 21),Z2400,(R Z3260 u123 123)⟩,⟨Z748,(R (R Z1734 u33 33) u36 36),Z2604,Z3546⟩,⟨Z970,Z2051,Z2823,Z3787⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
