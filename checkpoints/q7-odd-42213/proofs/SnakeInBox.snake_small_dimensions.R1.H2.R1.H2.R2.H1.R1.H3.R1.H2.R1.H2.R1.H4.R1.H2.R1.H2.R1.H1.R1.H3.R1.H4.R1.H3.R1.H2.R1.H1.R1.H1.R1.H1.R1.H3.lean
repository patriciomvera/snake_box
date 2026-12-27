import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2753257 : Store4 := (node (node (node (node (node (lf 57349) (lf 3020201997) (lf 1728595) (lf 136905708339384)) (node (lf 1543675923) (lf 846777897163571364) (lf 15101288661) (lf 3424553)) (node (lf 118209782145159) (lf 139100905971869) (lf 9076870067985174806694) (lf 3440993)) (node (lf 55528894308389) (lf 99135754527523827993837576) (lf 1974385) (lf 138548935098396))) (node (node (lf 11074183301) (lf 7449600047) (lf 12544182333624451366932) (lf 8389599345)) (node (lf 46731190509573) (lf 101717107859607) (lf 1135030266031079580) (lf 3522869)) (node (lf 828750302635278484) (lf 1441185969645944864) (lf 62129453998121) (lf 3195245)) (node (lf 1368103) (lf 1695949) (lf 974931) (lf 109963377180726))) (node (node (lf 22541666164743) (lf 62125695639569) (lf 999917328870719638) (lf 3326211)) (node (lf 99516339626117) (lf 833265998702641304) (lf 12986944728738332016672) (lf 3293509)) (node (lf 34636696870935) (lf 125907571875973) (lf 128108474212521) (lf 3506553)) (node (lf 1035927981531652230) (lf 7449747535) (lf 1859763) (lf 136352864600136))) (node (node (lf 110511187435657) (lf 12282388627) (lf 53332287332377) (lf 3490073)) (node (lf 84022336846697872777953286) (lf 4094124085) (lf 1062977070778040484) (lf 3375445)) (node (lf 2214797329) (lf 118211393167559) (lf 139104127590605) (lf 116558433779736)) (node (lf 8560081976655523119240) (lf 62127843385361) (lf 8121147447) (lf 136354475212896)))) (node (node (node (lf 1204357) (lf 12685025453) (lf 6107619411) (lf 8389615675)) (node (lf 14161240211) (lf 846777897163456660) (lf 14698586269) (lf 3162411)) (node (lf 10330320810210796666888) (lf 4228341791) (lf 57731273498697) (lf 3342691)) (node (lf 10773348927599370608644) (lf 128107132035271) (lf 7584211025) (lf 100066832859176))) (node (node (lf 1543577607) (lf 16040468655) (lf 12544308436063486509076) (lf 1024113)) (node (lf 86321931657363) (lf 9076626847213796245654) (lf 53332690001951) (lf 3506487)) (node (lf 17044376608787) (lf 55531042054213) (lf 128108608659657) (lf 3244399)) (node (lf 56628540153895) (lf 5436448837) (lf 811091) (lf 125356540198966))) (node (node (lf 22541666230281) (lf 132503030833297) (lf 53332287348821) (lf 3514795)) (node (lf 7822230220957683957892) (lf 4094124083) (lf 6913040483) (lf 3260743)) (node (lf 88521357582479) (lf 954875284611965060) (lf 136904835670185) (lf 3342715)) (node (lf 10920940892388331929636) (lf 14027448519) (lf 8121131109) (lf 131955623329876))) (node (node (lf 24740957921293) (lf 29140480991253) (lf 66526963769417) (lf 3522845)) (node (lf 87421443301511) (lf 4094074909) (lf 1892455) (lf 3539285)) (node (lf 88521357631633) (lf 118210990497927) (lf 1135037413527748780) (lf 126454038577176)) (node (lf 385069) (lf 132506252353743) (lf 16712130791) (lf 131956697071716)))) (node (node (node (lf 1409359877) (lf 15906349229) (lf 14698586323) (lf 16980598971)) (node (lf 46731190509587) (lf 34638307581975) (lf 15101239453) (lf 3326251)) (node (lf 10330573015638421438472) (lf 105015911309471) (lf 66527500755017) (lf 3506533)) (node (lf 125906229469349) (lf 8560226109437932765320) (lf 1085498367919587504) (lf 100067638165556))) (node (node (lf 4765048839) (lf 16040583343) (lf 48934106488855) (lf 991329)) (node (lf 117108525670547) (lf 136901614297269) (lf 123710025195735) (lf 3350935)) (node (lf 87421711769747) (lf 55531042021381) (lf 132506789404841) (lf 3482023)) (node (lf 10847144912193109417990) (lf 14027432133) (lf 2056439) (lf 138550679928886))) (node (node (lf 79791760533807327459983364) (lf 3959857203) (lf 53332287348809) (lf 3244301)) (node (lf 30238650343447) (lf 12819341499) (lf 57731139018789) (lf 3490121)) (node (lf 1318945) (lf 47834058006599) (lf 62129722662957) (lf 85771570872336)) (node (lf 97318121824421) (lf 16040714439) (lf 8389566549) (lf 125358687682646))) (node (node (lf 112710479126669) (lf 11363716796102272647188) (lf 1794139) (lf 3195173)) (node (lf 118207768879239) (lf 68723570810925) (lf 108203214782563847118569510) (lf 3490135)) (node (lf 123705863938201) (lf 127007486173319) (lf 1648379043718676558) (lf 1245208)) (node (lf 1433773) (lf 132505178579145) (lf 16577781943) (lf 138553901154406)))) (node (node (node (lf 4630814725) (lf 7449485359) (lf 14698569875) (lf 14020088513050675347516)) (node (lf 29138736029701) (lf 11437512780695877238806) (lf 16980287693) (lf 3391797)) (node (lf 101715094462601) (lf 516145) (lf 62129454227497) (lf 3457383)) (node (lf 810742502202318980) (lf 647245) (lf 1085497268139327664) (lf 126455917625396))) (node (node (lf 11208417415) (lf 3288703017) (lf 103367511432038939215151126) (lf 3195139)) (node (lf 117108525703317) (lf 101716973658265) (lf 123710025097375) (lf 3522881)) (node (lf 33537051025429) (lf 125907840344261) (lf 132506789388489) (lf 3375481)) (node (lf 127005875364007) (lf 15906480325) (lf 2056419) (lf 123158724870216))) (node (node (lf 110512261111943) (lf 12282405043) (lf 48934106505241) (lf 3375385)) (node (lf 47832447000599) (lf 12550824091) (lf 107598678076773038304034852) (lf 3244363)) (node (lf 18143888220177) (lf 56630687948871) (lf 132507057823949) (lf 85772107743256)) (node (lf 128104447385737) (lf 1712209) (lf 7852433461) (lf 1753174))) (node (node (lf 783713206245908614) (lf 99517816152213) (lf 1827035) (lf 3211559)) (node (lf 118209782145171) (lf 139100906021045) (lf 9076870068535266394278) (lf 3211615)) (node (lf 1351717) (lf 1035945575865442438) (lf 132507191861423) (lf 123155772080156)) (node (lf 3288703013) (lf 132506252353737) (lf 136905775456441) (lf 1966192))))) (node (node (node (node (lf 155655) (lf 7315234853) (lf 5839167571) (lf 16712007864)) (node (lf 10134659219) (lf 846777897163571348) (lf 16980386011) (lf 3457321)) (node (lf 6715326495144419672198) (lf 139100905906333) (lf 1908841) (lf 3473761)) (node (lf 55528088969221) (lf 99135754527527676485877768) (lf 7584211053) (lf 1277980))) (node (node (lf 13221666949) (lf 91277957943850287122137102) (lf 12544308436063486623764) (lf 8389599329)) (node (lf 46732801187861) (lf 105015642742935) (lf 1826911) (lf 3359031)) (node (lf 828746454143238280) (lf 1613893) (lf 66527500509225) (lf 3244397)) (node (lf 30239724216359) (lf 1794255) (lf 974899) (lf 116560447045686))) (node (node (lf 40134925950983) (lf 132503030849705) (lf 1108007568553951382) (lf 3350935)) (node (lf 117110136348821) (lf 1116994424628740264) (lf 15101321377) (lf 3342661)) (node (lf 34636696838159) (lf 125908377247941) (lf 136905372803273) (lf 3539321)) (node (lf 1384489) (lf 6375989319) (lf 1728691) (lf 138551887888456))) (node (node (lf 110512261177481) (lf 837769598330101906) (lf 66526426865737) (lf 3522841)) (node (lf 87421443301523) (lf 4094124061) (lf 1044961022799544484) (lf 3391829)) (node (lf 53328528744465) (lf 127007486189767) (lf 139104127590573) (lf 117657945423896)) (node (lf 8560118005452542083208) (lf 101553901283135817486237712) (lf 7986798679) (lf 138553498501216)))) (node (node (node (lf 1204359) (lf 15906250925) (lf 5839151123) (lf 8255135803)) (node (lf 7748434236364146507923) (lf 1499191) (lf 16980336797) (lf 3244331)) (node (lf 10330573015638421454868) (lf 4228309039) (lf 57731273498665) (lf 3375461)) (node (lf 99517413531813) (lf 114912455614601) (lf 7584194641) (lf 123156577386536))) (node (node (lf 4764803079) (lf 12819226791) (lf 14295802005) (lf 1024097)) (node (lf 99516071190675) (lf 9076653868811560468630) (lf 52232909938719) (lf 3522871)) (node (lf 32437673631771) (lf 46734143692805) (lf 128108608659625) (lf 3285391)) (node (lf 56627600613383) (lf 7315529805) (lf 811059) (lf 126456051843126))) (node (node (lf 40133852274697) (lf 132503030800529) (lf 48934106603593) (lf 3547567)) (node (lf 1237015) (lf 4094124059) (lf 194620404039779) (lf 3342663)) (node (lf 8191210140627843104918) (lf 1026932878649892996) (lf 8855486620552901755048) (lf 3391869)) (node (lf 10920940888539839889416) (lf 14966989007) (lf 8121131093) (lf 138552693194836))) (node (node (lf 9887797121270329483268) (lf 11363464594523139899412) (lf 53332287234073) (lf 3490079)) (node (lf 100615985504407) (lf 8389107765) (lf 108203214782563847118798918) (lf 3359063)) (node (lf 123705863954589) (lf 127007083520135) (lf 1957999) (lf 131951596797976)) (node (lf 483373) (lf 123709085573265) (lf 16712130775) (lf 138553766936676)))) (node (node (node (lf 4630585349) (lf 1433647) (lf 14295916691) (lf 16846119099)) (node (lf 46732801122323) (lf 11437260579116744491030) (lf 16980385997) (lf 3391789)) (node (lf 88520954929301) (lf 105015642808479) (lf 66527500754985) (lf 3539301)) (node (lf 125905424130181) (lf 1044945627757707400) (lf 8892402629997261095088) (lf 109963242962996))) (node (node (lf 10134560903) (lf 1450033) (lf 52232641372183) (lf 925793)) (node (lf 117110136283283) (lf 101717107875993) (lf 123710025195679) (lf 3375425)) (node (lf 102815008776339) (lf 11953868503918762827780) (lf 136904835915977) (lf 3359091)) (node (lf 96218610196615) (lf 1712333) (lf 2023651) (lf 1490998))) (node (node (lf 110510650499207) (lf 3557187603) (lf 66526963769431) (lf 3522833)) (node (lf 47830836387863) (lf 12685107355) (lf 107598678076773038304280644) (lf 3539273)) (node (lf 2214846493) (lf 56630151028807) (lf 68726792429645) (lf 100065222246416)) (node (lf 101716705222823) (lf 16040845519) (lf 8389566517) (lf 126458199326806))) (node (node (lf 25840603766799) (lf 93091568025196665124454420) (lf 6376087635) (lf 3227941)) (node (lf 118209782161559) (lf 68723570810909) (lf 128108608413863) (lf 3539287)) (node (lf 123705863905425) (lf 127008023044231) (lf 1648379043718479918) (lf 98966515908636)) (node (lf 1532077) (lf 132506252353741) (lf 16577650871) (lf 1884262)))) (node (node (node (lf 10000343173) (lf 3154436111) (lf 981902380739747986) (lf 139105067180221)) (node (lf 46730922074117) (lf 11437512784544503480342) (lf 14295867549) (lf 3424565)) (node (lf 101715631349909) (lf 499761) (lf 66527500738633) (lf 3506535)) (node (lf 1026915284316102788) (lf 745549) (lf 958547) (lf 131953475846196))) (node (node (lf 13355901063) (lf 26941055115281) (lf 103367511405016791359471638) (lf 3227907)) (node (lf 99516071190661) (lf 136901614280873) (lf 122610245099679) (lf 3547567)) (node (lf 10478020867438799962132) (lf 112713432342661) (lf 132506789388457) (lf 3408249)) (node (lf 127005875298439) (lf 1941709) (lf 2056403) (lf 125357748158536))) (node (node (lf 92919001325701) (lf 12550840499) (lf 66526426882073) (lf 3408153)) (node (lf 47832446984211) (lf 16845856923) (lf 130307766132901) (lf 3293515)) (node (lf 2214830105) (lf 56630687883271) (lf 132507057823917) (lf 98966247473176)) (node (lf 101716705222793) (lf 53331750412361) (lf 2023543) (lf 125359358771296))) (node (node (lf 82209907429036952849072140) (lf 103916265447589) (lf 1794259) (lf 3309863)) (node (lf 100615985488007) (lf 139100906021021) (lf 8781695141208057757862) (lf 3277151)) (node (lf 29140078370853) (lf 1646665) (lf 131407143362735) (lf 125354795368476)) (node (lf 4094042157) (lf 132505178546321) (lf 16712122600) (lf 138555109113976))))) (node (node (node (node (lf 141838207991812) (lf 90673421238059478307602444) (lf 6107603027) (lf 2056315)) (node (lf 14161191059) (lf 828761849185206420) (lf 15101288605) (lf 3506473)) (node (lf 7896026205551422750854) (lf 1564735) (lf 62129454243941) (lf 3514795)) (node (lf 55528894275589) (lf 99135754527527676485861384) (lf 62129856946257) (lf 1294366))) (node (node (lf 13221798021) (lf 11879702695) (lf 102762974708232082422267924) (lf 1024121)) (node (lf 46732801122309) (lf 9076653869361651925158) (lf 53332690034775) (lf 3408183)) (node (lf 828750302635278472) (lf 46734412161093) (lf 132506789404901) (lf 3342701)) (node (lf 56628003282983) (lf 14631420108) (lf 1007715) (lf 117659958689846))) (node (node (lf 22541666164741) (lf 132503030849681) (lf 1108003719927611542) (lf 3416479)) (node (lf 117110136283269) (lf 1116994424628641944) (lf 123709957996704) (lf 3162439)) (node (lf 86441664369572614550798358) (lf 125907840311429) (lf 136905372803241) (lf 3187075)) (node (lf 26940786663461) (lf 7449731143) (lf 1126035161941164210) (lf 1638472))) (node (node (lf 110512261243017) (lf 1482805) (lf 48933972287513) (lf 3244315)) (node (lf 100615582834835) (lf 68723570860061) (lf 1062975421309026468) (lf 3473749)) (node (lf 6509830169) (lf 113812943986823) (lf 1080994217999302828) (lf 123155503644696)) (node (lf 8560118009301034123400) (lf 123709085573321) (lf 7986798647) (lf 1835104)))) (node (node (node (lf 9798992004) (lf 12684992677) (lf 6107586579) (lf 1702428837122097210)) (node (lf 1220629) (lf 34638307680279) (lf 15101239501) (lf 3260715)) (node (lf 10330573011789929414664) (lf 4228309023) (lf 62129454243913) (lf 3391845)) (node (lf 125905692598437) (lf 1044949476249747652) (lf 132507192107217) (lf 131952670539816))) (node (node (lf 2617434119) (lf 11745419407) (lf 117112082825364) (lf 8121098337)) (node (lf 117108257235091) (lf 101717107974313) (lf 52232641437727) (lf 3244349)) (node (lf 50029859676187) (lf 55530236715013) (lf 136905372803303) (lf 3309935)) (node (lf 56628540203047) (lf 7315497029) (lf 679987) (lf 131953610063926))) (node (node (lf 40134926016521) (lf 1466419) (lf 66526426882133) (lf 3383707)) (node (lf 30238247673875) (lf 8254906427) (lf 15504023779) (lf 3408201)) (node (lf 8191210140627843072142) (lf 1026937276964839556) (lf 1941613) (lf 3416479)) (node (lf 10920940892388331929608) (lf 16040730831) (lf 8121131061) (lf 1736788))) (node (node (lf 9887797121271134789636) (lf 11363716799950764785700) (lf 66526963769369) (lf 3522847)) (node (lf 118208171548823) (lf 4094009373) (lf 108203214782563847118798886) (lf 3408215)) (node (lf 123705863954585) (lf 127008023109831) (lf 62129856897103) (lf 136349643374616)) (node (lf 483375) (lf 132505178595473) (lf 16712130743) (lf 1867876)))) (node (node (node (lf 2483200005) (lf 3288719399) (lf 14698602707) (lf 138555311210682)) (node (lf 29139004497941) (lf 11437512784544503578662) (lf 15101173917) (lf 3522863)) (node (lf 88520954929289) (lf 105015844126878) (lf 57731273269289) (lf 3359079)) (node (lf 125906229502117) (lf 1044949476249747592) (lf 1085498367919390896) (lf 116560312827956))) (node (node (lf 11208302727) (lf 3288719401) (lf 103367511432038939215151174) (lf 3162371)) (node (lf 86321931657349) (lf 136901614297257) (lf 123710025162959) (lf 3408193)) (node (lf 981886983818403986) (lf 11953940561512800755716) (lf 136904835915945) (lf 3539315)) (node (lf 100616656707719) (lf 15906513101) (lf 2023635) (lf 116561655005256))) (node (node (lf 92919001325703) (lf 3959873587) (lf 53332287348761) (lf 3178773)) (node (lf 30238247673863) (lf 16845873339) (lf 107598678076773038304280612) (lf 3162443)) (node (lf 2214846489) (lf 56630687899719) (lf 13429788193594314162220) (lf 123154966773776)) (node (lf 101716168319113) (lf 16040714383) (lf 7852564565) (lf 136353804124246))) (node (node (lf 96217938927759) (lf 11363716799950764670996) (lf 8255135771) (lf 3309861)) (node (lf 100615985488019) (lf 95509714816837451367415836) (lf 131407143297191) (lf 3359067)) (node (lf 725166411895472272) (lf 963883583378350214) (lf 132507192058063) (lf 100066027552796)) (node (lf 1532079) (lf 123709085556881) (lf 2039929) (lf 136355548954736)))) (node (node (node (lf 11074084997) (lf 7449468967) (lf 1744981) (lf 16980484285)) (node (lf 46732801155093) (lf 93696104730988573316399126) (lf 16980287645) (lf 3473717)) (node (lf 6789122479188201341064) (lf 499745) (lf 66527500738601) (lf 3539303)) (node (lf 1026919682362613892) (lf 745551) (lf 958515) (lf 136351522422836))) (node (node (lf 13356032135) (lf 3288670225) (lf 103367511432038939215052822) (lf 3252619)) (node (lf 117108257235077) (lf 136901614280857) (lf 1843297) (lf 3178821)) (node (lf 10478020867438799962124) (lf 125908377215173) (lf 136904835899593) (lf 3449251)) (node (lf 819750800968704134) (lf 5436465223) (lf 2056371) (lf 126457259802696))) (node (node (lf 110511187370117) (lf 12148170899) (lf 53332287332425) (lf 3424537)) (node (lf 47832447049751) (lf 9224227824150620029082) (lf 128108474179749) (lf 3342667)) (node (lf 53328528777241) (lf 12027736546106405347334) (lf 139104396091597) (lf 100065759117336)) (node (lf 6789194545579406164104) (lf 53331750395977) (lf 8121147495) (lf 126458870415456))) (node (node (lf 97317584773257) (lf 101716973625493) (lf 2056411) (lf 3375401)) (node (lf 118208171532423) (lf 103915996946589) (lf 9076843046387410583718) (lf 3318163)) (node (lf 55528357437477) (lf 40136939708425) (lf 131957436039342) (lf 126454307012636)) (node (lf 7315267629) (lf 132506252353681) (lf 136905708339384) (lf 2031736))))) (node (node (node (node (lf 1106053) (lf 11879686309) (lf 5704933395) (lf 8389615707)) (node (lf 14161207443) (lf 846776247694688404) (lf 16980336853) (lf 3522857)) (node (lf 1253401) (lf 4228341815) (lf 66527500755045) (lf 3309923)) (node (lf 10773348923201055662084) (lf 114912455614661) (lf 62129856946225) (lf 98967321215016))) (node (node (lf 1105927) (lf 12819243183) (lf 12544308434414017740820) (lf 8389533793)) (node (lf 83417800140907063963435012) (lf 9076653869361651925142) (lf 53332690001999) (lf 3473719)) (node (lf 828750302635262088) (lf 55530505183301) (lf 136904835916005) (lf 3211631)) (node (lf 30239321546759) (lf 1679437) (lf 1007667) (lf 123157516910646))) (node (node (lf 40133852209157) (lf 132503030833321) (lf 1108007568553853078) (lf 3482023)) (node (lf 6641530511650192507012) (lf 4228358203) (lf 1859683) (lf 3227975)) (node (lf 86441664369572614550798350) (lf 125908377182341) (lf 132506789159081) (lf 3219847)) (node (lf 22542605918217) (lf 7449862223) (lf 8389599349) (lf 125358553464916))) (node (node (lf 6198790635083801870468) (lf 33538661834773) (lf 66526426865689) (lf 3490077)) (node (lf 118207768879251) (lf 4094074925) (lf 1062977070777794724) (lf 3490133)) (node (lf 88521357631641) (lf 127008023060679) (lf 1135039063399170220) (lf 125354526933016)) (node (lf 8560118009301034107016) (lf 132505178595529) (lf 7986667575) (lf 126459138850916)))) (node (node (node (lf 1089541) (lf 15906218149) (lf 14430150867) (lf 16980599003)) (node (lf 46730922074131) (lf 30239992635415) (lf 16980386005) (lf 3309867)) (node (lf 10330573015638421454856) (lf 4228243487) (lf 62129454243881) (lf 3457381)) (node (lf 99517145063557) (lf 936859236700815496) (lf 1085498367919587536) (lf 1376296))) (node (node (lf 4764917767) (lf 16040452263) (lf 1761367) (lf 991345)) (node (lf 99516339626131) (lf 101717107974297) (lf 12913153249393756454942) (lf 3277117)) (node (lf 10404369013426501148690) (lf 55531042086981) (lf 132506789404873) (lf 3342703)) (node (lf 56628540137479) (lf 5167947789) (lf 111830139851395718072385586) (lf 136351656640566))) (node (node (lf 40134926082057) (lf 3691421747) (lf 48934106603545) (lf 3178761)) (node (lf 47830433718291) (lf 8254873627) (lf 1876069) (lf 3457353)) (node (lf 8191210140077751713934) (lf 1630279) (lf 68727060930661) (lf 3383707)) (node (lf 10920940892388331913224) (lf 14966972615) (lf 8389566565) (lf 123159664394326))) (node (node (lf 95118293082253) (lf 11363716799950764785684) (lf 66526426767385) (lf 3178789)) (node (lf 100615582834823) (lf 33538661785629) (lf 108203214755541699262988326) (lf 3473751)) (node (lf 123705863954577) (lf 118211393151111) (lf 62129856897071) (lf 138548666662936)) (node (lf 163831125229612) (lf 123709085556937) (lf 16577781975) (lf 131956831289446)))) (node (node (node (lf 4630683653) (lf 4228259887) (lf 14430134419) (lf 2072701)) (node (lf 46731190542357) (lf 11437512784544503578646) (lf 16980385949) (lf 3375413)) (node (lf 101715631349911) (lf 516157) (lf 62129454227529) (lf 3408231)) (node (lf 125906229436549) (lf 1044949476249731208) (lf 1085498367650955440) (lf 125356405981236))) (node (node (lf 13355786375) (lf 26941189333009) (lf 103366625961301253300994070) (lf 3187075)) (node (lf 99516339658901) (lf 136901614297241) (lf 123710025162911) (lf 3440961)) (node (lf 1286173) (lf 117111747322053) (lf 136905372803301) (lf 3252619)) (node (lf 127005875314855) (lf 1679557) (lf 2023603) (lf 117661166649416))) (node (node (lf 110511187370119) (lf 3691405331) (lf 66526426882121) (lf 3211543)) (node (lf 47830433718279) (lf 16845889723) (lf 107598678058756990325784612) (lf 3195211)) (node (lf 2214846481) (lf 47833655336967) (lf 139104396091621) (lf 1179664)) (node (lf 128105521160357) (lf 8781650092566125265038) (lf 7852564533) (lf 138552827412566))) (node (node (lf 113810124972175) (lf 101716973740197) (lf 12765696389844703002650) (lf 3326245)) (node (lf 118208171532435) (lf 103916399665309) (lf 9076870068535266394310) (lf 3391835)) (node (lf 1008894837821505680) (lf 1035941177416278150) (lf 132507192058031) (lf 109961632350236)) (node (lf 12483674284) (lf 132505178579089) (lf 13872496543863466164312) (lf 138554572243056)))) (node (node (node (lf 13221568645) (lf 4228243471) (lf 12544308436063486623812) (lf 139105000063164)) (node (lf 29139004465157) (lf 105015777091751) (lf 16980222109) (lf 3506485)) (node (lf 720660063086346376) (lf 401441) (lf 57731139051561) (lf 3178861)) (node (lf 1026919682631049348) (lf 181425459019852) (lf 974947) (lf 1474612))) (node (node (lf 1122313) (lf 7583703081) (lf 1108007568553951430) (lf 3293443)) (node (lf 117110136316053) (lf 136901614182553) (lf 6510338129) (lf 3227973)) (node (lf 1302559) (lf 117111478853765) (lf 136904835899561) (lf 3473785)) (node (lf 1035923583082487942) (lf 6376005711) (lf 1859795) (lf 131954818023496))) (node (node (lf 110512261111941) (lf 12550856883) (lf 66526963769429) (lf 3473689)) (node (lf 47832446984199) (lf 1548349) (lf 1062977070778040516) (lf 3342673)) (node (lf 2214830097) (lf 12027736550504854511622) (lf 139104396091565) (lf 109961363914776)) (node (lf 8560118009301034123428) (lf 62128917192777) (lf 8121147479) (lf 131956428636256))) (node (node (lf 7674638256168252850316) (lf 103915996881045) (lf 14698569883) (lf 3408169)) (node (lf 118209782210711) (lf 139100905971885) (lf 9076870068535266164902) (lf 3408225)) (node (lf 29139809902597) (lf 99135754527527676485877828) (lf 131407076245678) (lf 131951865233436)) (node (lf 4094009381) (lf 8855446076609906966672) (lf 16712122552) (lf 2064508))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20061aa84510869 0x200e1ac84a70869 0x10e2402c259054d 0x1d3438644398806) (w 0x10f42d08436900f 0x196432686eb086f 0x274137443d821e 0x1baa2d0c24f0bb2)) (q (w 0x16ac14c48098e9e 0x192438c86a909de 0x10dc37786f10c8e 0x179c1aa85150352) (w 0x191e3a786a2886f 0x42c14b880b8cb2 0x1d2a406c09d049e 0x113c085474b8e9a))) (q (q (w 0x202432c480f81b2 0x37412782969023 0x100c22584229027 0x11042da8446902b) (w 0x111e25a83610883 0x31440bc33f0859 0xba404a826e9033 0x180240dc5ad0b36)) (q (w 0x5b4092481d8576 0x208626484ea903f 0x180a411c2bd0c05 0x209e15f88258a92) (w 0x1e1e3ce87930f0e 0x1bae375874f0dc1 0x17fc2d8861f0ffd 0x1ad63a686b48f3b)))) (q (q (q (w 0x1f14414c5430ff1 0x1bac212482b8c06 0x1ccc2d7482d886a 0x14cc2fd47338c9a) (w 0x1cf434d482f8bd2 0x1c6439886ee8d37 0x20c632386968ddf 0x20ce3d788250f41)) (q (w 0x1e2241ac5a909ad 0x1d3437148339066 0x20e62a084de906f 0x9ac19086b50d31) (w 0x11d4167812e8d6b 0x191434c8270859f 0x20ee1b3844488eb 0x110241ec4b70885))) (q (q (w 0xaec412483f86d2 0x38632b80e09083 0x9d232bc6470d65 0xc842ce86b70d36) (w 0x150c301469b8d6a 0x210e2db82828d6b 0x87e10f821b0529 0x9c2422c6a30529)) (q (w 0x16741354847849e 0x17ac3ec426b84ea 0x15242f6860084eb 0x192632486669093) (w 0x199e3cf80bf0f99 0xe7c34786fd0db5 0x17ac2ff484b83de 0x213e2f685fe909b))))) (q (q (q (q (w 0x1802428c25d0505 0x166c21448538a92 0x190c34844218842 0x16ac26b442983de) (w 0xe4c1d883948d23 0x21563a686988763 0x1b9c42bc7050d3d 0x109442dc27110b3)) (q (w 0x1c3c39886e490bb 0x218626b842510bf 0x109a431c3010505 0x1b9a432c2730b5a) (w 0x20dc39d48678e0a 0x21ae25b844090d3 0x1c2c436c74f0e29 0x21c62ab858e90df))) (q (q (w 0x21ce2da85c30551 0x1092437c86f09dd 0x1a3c0f748758b5a 0x21de1e8857e8d1f) (w 0xe9243cc3b90b1d 0xf3c23c887b876e 0x91c2cc487d898a 0x964431487f8abe)) (q (w 0x3bc072800c90c7 0x17a42fd40e58f66 0x10b2279c4f301df 0xaf43ca4881868e) (w 0xac43ae47958ec2 0xaf43c848838eb6 0x19fa3c8c883056e 0x724441c6990e9a)))) (q (q (q (w 0x8fc28c826d110b 0x2d409348878302 0x1a0439e86b69113 0x1ade19e84e28d03) (w 0x9ba445c6130b89 0x1cdc31d488d8b5a 0x2246002868b111f 0x137c271820f0acd)) (q (w 0xbe417f81f69127 0x1444786d885ff 0x93c136488f873e 0x225e39b86d8912b) (w 0x1b3244cc2590509 0xdfc44dc6e30e9a 0x227e2b084de913b 0xa52450c56109c1))) (q (q (w 0xc0c0fb48a3849e 0x190c320430385f6 0x190e12e808a8c83 0x1c3420f85a909a5) (w 0x1b34322c6450dc6 0xc4410681f68dc7 0x96440282850506 0x229612f85c48e1b)) (q (w 0x229e35487050de1 0x722057c0af10a1 0x22a628c88518302 0x1712060c0c110c5) (w 0x28c21148ab8c1e 0x147c26b48ad8bb2 0x179c21a48af8302 0x82c2c748b18806)))))) (q (q (q (q (q (w 0x179c409420b8b2e 0x163c10585689027 0x22ce45382988417 0x1a1445ac7050da1) (w 0x198e3258662916f 0x1dca45cc329083d 0x18ec0024773812e 0x1934422463b8c7a)) (q (w 0x211632d81108c7b 0xe0245dc3d90b1d 0x105444548bd8a3e 0x22f602788bc9117) (w 0x22fe3c983290f2d 0x23063d483290f41 0x1a1a461c2590501 0x1b4c0e686878c96))) (q (q (w 0x1aae32586aa918b 0x1a82463c09d108d 0x22440f7464b8c96 0x224615888988d43) (w 0x23260bc832309c5 0x1fa2345c68b03dd 0x1b641cf48cb8a3e 0xbf417b81f68db3)) (q (w 0xca428b837e85ef 0x233601f811085fb 0x196a467c6330ff1 0x1b3234cc6990e9a) (w 0x8fc45448d1900e 0x234e403867e9153 0xa0a46ac0210505 0x27413848d7841a)))) (q (q (q (w 0x1cc436748d98bb2 0x1dca46dc65f0d9f 0x226c2124773813a 0x237e15888c291bb) (w 0x1382470c2b11009 0x17a42fe48e38ac6 0x239e41b865a91cb 0x18d631b86350009)) (q (w 0x1a0a31bc2b10bf9 0x23a632f86838e62 0x36440788110875 0x10ea475c4030bce) (w 0x192c46c48b39166 0x108c473810a91b3 0x23be06a810e91db 0xa6a32ec73d0cb9))) (q (q (w 0xa4a39ec5e7061a 0x2072149c29b0b46 0xd1c271429b8bd2 0x193435182988b47) (w 0x198442b826e8c9b 0x215e46d810e8d47 0x1e6a045c1310115 0x1c4426c41318c66)) (q (w 0x1d3c33e479b8e0a 0x22ce2f388b291e3 0x228a479c2bf0c05 0xb642e248f5861a) (w 0x19409342d985b6 0x10ea47bc2bf05b7 0x229c21d48f98196 0xa762f3829d11f7))))) (q (q (q (q (w 0x9ba47ec2bd0c01 0x22dc1c048ff9062 0x13c1948465039a 0x24062488782916f) (w 0x134a481c6870391 0x4cc0a7459f8b3e 0x442099c31101ea 0x1484482c1cd11d2)) (q (w 0x113c4754907809e 0x148402781cc91d7 0x10ec2d484ea9213 0x243604b87749217) (w 0x16dc30f84db0501 0x136e30185ff0b62 0x4b6095812d1095 0x17a4487c52d0bf9))) (q (q (w 0x149c26684fc9223 0x226c1c249138bd2 0x245625a843e9137 0x235612c88d511bd) (w 0x245e20a84b1087d 0x17cc07c84170889 0x10e437584229233 0x2476382871a9237)) (q (w 0x180248fc5d50849 0x247436849218a7a 0x96c0cd82808da3 0xf4154491d83e6) (w 0xf442be49238076 0x249e2d484ee924b 0x1802494c4cd09f1 0x8ac0df492b8a66)))) (q (q (q (w 0x111415482a71246 0x1bac21d41bf81e6 0x178c1aa844b102a 0x7414242a78806) (w 0x13ba496c0bb024e 0x1bc42d587050e36 0x28c17988648de3 0x21962c186188e37)) (q (w 0x178c21d86f10539 0x1bc642f84d2853b 0x1c6242fc54d0c3d 0xfa426247198e62) (w 0x24c625b84c4925f 0x24ce1f484b50989 0x1b9a38ac8f10e29 0x1a7438d46e78f36))) (q (q (w 0x1cc4387471b8dca 0x49400d81208e1f 0x17a429386008e63 0x16f442f84d88f37) (w 0xa26144828302f2 0x10ea2dec1b90549 0x202439c485f924e 0x249e434842291e3)) (q (w 0x10b249ac5570c3d 0xf841c24937817e 0x24ee2e082849273 0x1d5a320c6410009) (w 0xa7249ec7f90482 0x1f14201844b06aa 0xa763d987cd0fb2 0xaa249fc2d10629))))))) (q (q (q (q (q (q (w 0x8ae12c88050456 0x20124a0c4c909d9 0x8ac49f49438be2 0x235c1424805900a) (w 0x24003810491af 0x237646e8380820b 0x1ae249fc2d50b89 0x132427746b98d76)) (q (w 0x20124a3c355128b 0x964141822b0e1a 0x1c362f189468457 0xa14216833d0335) (w 0x251e01c82a4900b 0x11344a4c4030845 0xce426f494b8b8e 0x133427b494d8ab2))) (q (q (w 0x246e201891a929f 0x107a336c6bb0cd9 0x225c35f46e78dce 0x1fe244bc335073e) (w 0x18bc3fb49518c5e 0xca43f549538c4a 0x17b447049558f86 0x255e2f585fa91c3)) (q (w 0x180231bc5ed0c6d 0x173442349598bd6 0x231e2ec88c6908f 0x24aa46ac2b111a9) (w 0x1424386492b8bd2 0x20062f188008e1b 0x2122401c5e31005 0x175c4574849856a)))) (q (q (q (w 0x1cf606e873c915f 0x22da38dc5d10e35 0x18fc00248b78a3e 0x1631c80048c7f) (w 0x7ba31cc68903dd 0x1a4c10241ef8d1a 0x88e34a8222840b 0xe7a344c6d5073d)) (q (w 0x1b6c1cf468d8dae 0xe7e36e839e8d27 0x11da34ac6f508ed 0x1c2426544778dee) (w 0x132e38384ca8dab 0x18322d7c7350b5d 0x1d3c34a460d8e92 0x8163a682048d2b))) (q (q (w 0x198223bc74d08ed 0x1c1433546618e0a 0x19a635d86688cd7 0x88a329c6bb0ca5) (w 0x1d1436242238d76 0x18e63a286388d77 0x19c2344c7450d11 0x1d1c39046718e8e)) (q (w 0x163a380048d8b 0x19ca346c7470d19 0x1cdc35f46738e6e 0x1b1e39b86c68d7f) (w 0x7ba364c72b0d91 0x1bf436041ef8e56 0x18fe37e863e8d83 0x19da349c6fd0d25))))) (q (q (q (q (w 0x175c44346778d62 0x6fe2f981be8d63 0x204c32bc6570641 0x1a4413646d7861a) (w 0x94435046918302 0x9ac137817f04a6 0x14e419e83968db7 0x740cd46dd87f2)) (q (w 0x1a4237ac28511ae 0x1a462eb8855100e 0x14e41fc8341072d 0xc3406e82968def) (w 0x1c162f884fc8dfb 0x1aac14b4707836e 0x1c8612e82848e13 0xe52395c3230859))) (q (q (w 0x212a39ac3f90a8e 0x135426b81fd075a 0x12b425586928e6f 0x1fb419487c48e8b) (w 0x1d2618687b28e8f 0x1d3612c818f0509 0x1d3e3e2851b0fd9 0x10e2425c6250ffd)) (q (w 0x1e5a443c5df089a 0x1b5a4adc5c90b9a 0x23fc40946d785d2 0x111247fc30d049e) (w 0x84140495d8196 0xcca48ec91d04b6 0x1014447495f8d7a 0x25c2104961880e)))) (q (q (q (w 0x444473842092c7 0x15924b3c09712cb 0x187c14083bb041e 0x9ba1ddc5b10b6e) (w 0x159642a883710ea 0x25a60d281ab0d41 0x247612d891d0505 0x25024b5c0cd0c75)) (q (w 0xa440e6496d8352 0x9543504291821e 0x25be0e582950306 0xa4634386630521) (w 0x26c04780d50c81 0xa5a047c111021e 0x25ce066897184ae 0x7be17a81ef0d5d))) (q (q (w 0xe3a357c1a909dd 0xca41c2497586ca 0x69c14c4977809e 0x25ae06a896a92f3) (w 0x155241fc0fd107d 0x7f4344c6890e3e 0x25f60fe855492f7 0x25fe3f981b905fd)) (q (w 0x13ba4c0c22f05fd 0x8544a04983805e 0x26c08842198432 0x1c3c39f4985808a) (w 0x177426485f709aa 0xb44c1473f8b92 0x261e33187429307 0x134a4c4c3ab12f9)))))) (q (q (q (q (q (w 0x17744a2498b8992 0x26360278382928b 0x23ba4c7c0250019 0x540e548ef8082) (w 0x44447481ce9323 0x2656035813c9327 0xeae1d483ab0c89 0xfb603b83ed00fd)) (q (w 0x265e11a82390d1d 0x26662bb81b909f1 0x97405988d71009 0x40422248059032) (w 0x107a080c5f306d2 0x18c43fe499b880a 0x267e2f2896c933b 0xe0238ac7150399))) (q (q (w 0x234c0e549a1865a 0x234e26481a909ae 0x142c4b683c509dd 0x25b60d485e50992) (w 0x268e065834f0881 0x26961f383f10749 0x1f124d3c2b11099 0xedc1a549a9809e)) (q (w 0x2405989ab885a 0x26be308861e935b 0x66a4b9c80b12e5 0x235615888c311aa) (w 0x197c34183190399 0x10fc01d81029363 0x103c4d689b38886 0x269c3d949b58bd6)))) (q (q (q (w 0xc8c1c049a7933a 0x197c06286cf085a 0x3f41a7810f001a 0x26b4221843f0196) (w 0x10b24dbc5eb081e 0x147c4db49b990f6 0x41c4da87ed0f8a 0x1aac38e49b58516)) (q (w 0x43c4058292936f 0x18ec4b9810e9377 0x26d43e6497392d6 0x26d64d389a9133a) (w 0xf6c1ee899b0d25 0x1b3c0e68977132e 0x196c32f88370d06 0x26f6194851f0baa))) (q (q (w 0x1b4c1af83db12ed 0x5f445b829111a6 0x25ac365868b0632 0x43c4778985011e) (w 0xca428f85d5137a 0x25da477c30b060e 0x201c36784d31312 0x95414a86a50d4e)) (q (w 0x60c4b987230d16 0x175426485e511a6 0x26ec06a83290a3e 0x18f631e867c8e47) (w 0x1c8c34581cd04aa 0x234c0c1897302fa 0x3542ea83290a3e 0xc82391c5e51376))))) (q (q (q (q (w 0x8d417a81cd0d02 0x25cc356872303da 0x1794469818302fa 0x354194851f0baa) (w 0x14b42fd41ed9376 0x18ac0f687f305eb 0x259c2c085eb04ca 0x13fa340c8ef0652)) (q (w 0x122c1d2857506da 0x1e0c3f9852d093e 0x259c2f5862b0ffe 0xca434081a10352) (w 0x3444dd46818f8a 0x267434087ec8d5b 0x1a064d389a9136a 0x10b404683191209))) (q (q (w 0xe92391c7cd081e 0xf3c3ff84998932 0x103c22284790c56 0x1c8c4dd80cb0f9a) (w 0x255a391c3230bd6 0x2572391c7230a06 0x198445e810f069e 0x73414886850da6)) (q (w 0x1f143e6851f081e 0x26aa148c5eb0632 0x1b4c3318111011a 0xddc00387c5117a) (w 0x1114296834f079e 0x32c3e6840f12ae 0x17ac39182911376 0x1fca148c7ed133a)))) (q (q (q (w 0xa440d489570a5a 0x1a044d389a9133a 0x25f437188bc8523 0x1754365872506be) (w 0x1ab2342c51f0652 0x167c4b746ad861a 0x201c0e6823912fa 0x1b4c36686ab0d0e)) (q (w 0x147c1cc83db12ee 0x13022cfc5d50652 0x1b3c1ee86e38e06 0xd7c45b88bd0d0a) (w 0x2312342c6cb0652 0xf6c2cf8977046a 0x33428f87250d0a 0x72a2cfc9bb01aa))) (q (q (w 0x190432f81830d06 0x33406a859f011e 0x18ac47781ed1376 0x336194851f12ce) (w 0xf6c4bb86cf0dc5 0xf7426040d58a3e 0x167e4b0841e83db 0x1b3c41b870303da)) (q (w 0x3541af88bd0d9a 0xca44c2808f0d96 0x3340d381a90baa 0x26c4b0408f84ca) (w 0x7b41ed8965083e 0x20dc3678701070a 0x23c32d865f0cba 0xca428f80cd034e)))))))) (q (q (q (q (q (q (q (w 0x175425182650f8a 0x1a0414887ed0b02 0x13ba047c9a9134e 0x13242f281a90e2a) (w 0x198408440cd8a16 0x23c23587c481ab 0x7b631987be811f 0x43a148c5211195)) (q (w 0x23c467435f91d2 0xd841d2408f82ca 0x19762f286ae870b 0x6f2340c0b30019) (w 0x6f627e84f7045e 0x8be1ca801f0719 0x10b2342c34d0719 0x20a42fd46af8166))) (q (q (w 0x18cc4ce85eb011e 0x185623e8614811f 0x1fa371c34d071d 0x16f203fc24500ea) (w 0x23c3ec42458626 0xc9c2a984d2811f 0xc3414b45bd8b9e 0x219c20f429781a2)) (q (w 0x6b414a47018e22 0x13aa0d6c5e50616 0x15ca1e0c3c1077a 0xc3414947038e4e) (w 0x172c48d471581a2 0x13ce27984f88e47 0x12e4414c3e50989 0x23161e78378916f)))) (q (q (q (w 0x20f2213c867084d 0x21cc222483d81da 0x15c006487381e6 0x110c1e783769197) (w 0x23a62f58417088a 0x15b62b6835309d5 0x23be01284dd0335 0x24160908033024d)) (q (w 0xcd248dc93b09c5 0x66a49dc6350d7a 0x13824aec28511ae 0x1b9a4b5c55b032a) (w 0x13cc27b46e78652 0x22e62ea88b892df 0x17f24b9c4cd09c1 0x133426f49858a6e))) (q (q (w 0x6ec48949898a4e 0x17b44a388e0934f 0x21b438648e184b2 0x258e1948962928f) (w 0x13ba101c2030d11 0x235c47749a98dde 0x26f61948860936b 0x26fe2ea84c90a12)) (q (w 0x242a4e0c04b1271 0x1662485c80910da 0x1bc421249c387f2 0x258e2328962938b) (w 0x10ea4e3c3f90989 0x14f42fd49c981b2 0x259e0ae89669397 0x42a444c05b1111))))) (q (q (q (q (w 0x59408549cd812a 0x27461b184f6939f 0x6624e9c0a304dd 0x19409149d5841e) (w 0x20ee2f7883a93af 0xe4a4ecc33d0859 0x8bc34249db86ce 0x1c2638486f28d0b)) (q (w 0x13124eec9030e25 0x192c38949df87d6 0x278e2da842c93c3 0x279622183cf0889) (w 0x10b24f3c5eb0885 0x17a417a49e9876e 0x27ae29380ee85eb 0x27b621f803b0885))) (q (q (w 0x17fa1b7c36f0881 0x174c13749ef857e 0xdac1c949f1849e 0x20fe25b883e93e7) (w 0x17da4fac24f04dd 0x155c4d749f78a3a 0x27de2f089f6935f 0x1bda1b7c0f106dd)) (q (w 0x11342fb46f780ba 0x104c4ec49f98b96 0x27f626684e293f7 0x159a4ffc15b0215) (w 0xc140a54a018422 0x280e43684ee8297 0x1bd2502c54312ad 0xf342c84a0780ca)))) (q (q (q (w 0xcf41c64a098b32 0xd841f385391417 0x283e2bc8590941b 0x110402b83cb071d) (w 0x2f444043cb81e2 0x284615b86009103 0x137a509c4150885 0x275426f4a158b7e)) (q (w 0xe5a4eac5bf09c6 0x2b44fd4a1787f2 0x28660b8812093f7 0x73a50dc5430c01) (w 0x6dc1544a1d847a 0x288605f8284943f 0x7e00f80230245 0x17cc01a803710e5))) (q (q (w 0x288e15b884e90e7 0x17fa512c5ed1421 0x14f45084a27856e 0x140c3014a118bda) (w 0x28ae03281249453 0x2262503ca070245 0x1f2a516c2ad0322 0x1f5e3e187d70896)) (q (w 0x1fd4517c6290ff5 0x28ce04e880e9463 0xa6418380810d41 0xde251ac295035a) (w 0xe341cb83d1006e 0xd540e38380946f 0x17c44524a398e1a 0x28ee0128198914b)))))) (q (q (q (q (q (w 0x28f627084df041a 0x15b2383c4cd0e0d 0x294320456d8a1a 0xfbc1d24a3f8126) (w 0x3cc22043ef87ca 0x1c1e29587069483 0x19cc06f8979030d 0x61e347868b0c7e)) (q (w 0x17da1dec3bd06b9 0x213a339c10b130e 0xca426b49798562 0xab405d874c9487) (w 0x1d364c381108177 0x442494c1b91251 0x65447149878092 0x291620789d891c7))) (q (q (w 0x17f2523c2bd1099 0xee41a44a498a8a 0x18042db8a209497 0x20162098804949b) (w 0x1802527c3b509bd 0x19fa528c5ed056a 0x278c2ff447588ea 0x24a62f8892893c7)) (q (w 0x255a529c8590845 0xd3c1c94a558a8a 0x16641e6857e94af 0x941a443cd8b22) (w 0x15741f9859894b3 0x5cc1fe84c487e7 0x238615888e087fb 0x25124f3c40f13cd)))) (q (q (q (w 0x17a44b749458a0e 0x9162f8824492df 0x27da4fcc5df13f1 0xaf452645c98b92) (w 0x259e230896693ef 0x1b5a37ec5e70df9 0x141c39f46d782a6 0x23a600588e88e7f)) (q (w 0x15924e4c5e71391 0x147c4bb45658bb2 0x19162ea864492ef 0x1c8a1d5c5d50755) (w 0x178c48547238bbe 0x234e28588d29217 0x13ee27d85b309fd 0x26b227fc50b133d))) (q (q (w 0x11944bb499f8826 0x1c8e226872292ef 0xf741ed80430b3d 0xf6e052837f0702) (w 0x13240c085d709ad 0x2044c186a087bb 0x9c41368217058e 0x192c45182990392)) (q (w 0x179412786ab0d0e 0x7ec13642178352 0x1a1c32582170392 0x7220fdc1a9049e) (w 0x142c10c82210c7a 0x85e27f81a90bca 0x5c4c180810c7d 0x191c13884d70532))))) (q (q (q (q (w 0x19fc33e8855100e 0x1794264824f0bae 0x8860d4850b0302 0x192c0fd801104e1) (w 0x101c2d741fb849e 0x25f431f83330c0e 0x4c1be83ad0b0e 0x1c4c26b84d50e6e)) (q (w 0x72c0e4802b03f6 0x18e4360871f0442 0x13bc4b685d70d1e 0x13242f281a90a16) (w 0x13fc0c0824f042e 0x182c20685ae880f 0xccc4b085ae881b 0x1b6434486bf0c12))) (q (q (w 0x10144af459f875a 0x182c20685af0c6a 0x161c0fe84070b3e 0x135c26a837d075a) (w 0x25b42eb81fb0e26 0x72c01581c909fe 0x17940d4850b09de 0x61413841fd8992)) (q (w 0xca444d841e830b 0x9aa202c4030896 0x187c16f842310b2 0x1c3c51c84d6881b) (w 0x1b84372886d0d9e 0x132422584031172 0x26d451045878baa 0x17fc2da85b7126e)))) (q (q (q (w 0x27222cfc2bd017e 0xedc52c45af9022 0x18f626f84e10c73 0x33c21d46898aae) (w 0x178c1aa84590816 0x1a862a28a508817 0x175c13889e109ad 0x42c40884388d7f)) (q (w 0xb1c16482948e3f 0x9426e834a858f 0xd5427542c993d2 0x36408644dd8992) (w 0x3c4073800c89d7 0x147628e878e8e6f 0x32600580070191 0x226e34686f9095d))) (q (q (w 0x257e2f183550875 0xa62340c0c50d01 0x29a12bc0db04ae 0x622053c6350caa) (w 0x23c44fc41f983f2 0x17843d24655910e 0x179c3ea48878bbe 0x1fda3d7c8870f5e)) (q (w 0x29a316c6230c5a 0x1fde06c80db01be 0xf601c803d0881 0x221e01980370881) (w 0x23c62f78367122d 0x1b8e00380530dc5 0x15524b0c6cb06b9 0x13241ee84d5075a))))))) (q (q (q (q (q (q (w 0x164a4c1c1810bae 0x193a2c9c20f040e 0x29443d9464f8c6a 0x26d626489bc935b) (w 0x1c7a4dec5e90fe5 0x1f9238fc5e701b2 0x16ac27649e1919e 0x9c2510c86d0532)) (q (w 0x17842fb4a398302 0x29362ee87f28bc3 0xd541ab8a3f0da9 0x38600280e08dab) (w 0x294631884970fbd 0x274a053c081014d 0x223a4e9c5d905d2 0x2840488a59864a))) (q (q (w 0x171c22b894b083e 0x2861ab83510806 0xd724a5c5f1143d 0x1d0a363c6d90d8e) (w 0xaa2481c5c91206 0x6a44514a1f81e6 0x296e04e810c9147 0x2482086c6630219)) (q (w 0x14f430149218bd6 0x297e0d481cc94bb 0x9b24eec9dd09a9 0x60412781cf1106) (w 0x1240e64a618bae 0x2586320896094c7 0x28ee2708a3b09bd 0x299607380ad0245)))) (q (q (q (w 0x299e03280eb103d 0x29a6128825312d1 0x142535c32907b9 0x37c42f40518c9e) (w 0x161426e464f86b6 0x16dc140485f85fa 0x29be4b481c894db 0xdfa538c5150b0d)) (q (w 0x9b2468c4d311a2 0x135a539c1810bae 0x251253ac1830662 0x190253bc1ab06b6) (w 0x2342067c0cf01ae 0xc432048d1864e 0x29ee2d284ec94f3 0x193a53ec0df0c75))) (q (q (w 0x7ec0e5464f835e 0x20d20fdc1810992 0x5f434748358652 0x10d401780a694ff) (w 0x113420185df0caa 0x2a064fc87391012 0x266a541c93b083d 0x2a16361839f066a)) (q (w 0x1e0a543c32f083d 0x1f944258a89892e 0xf142b94a8b812e 0x1cfc0e28941128a) (w 0x864392872f12fa 0x1cec41b89488433 0xf162e5844d13f2 0x100c22685cb0845))))) (q (q (q (q (w 0x250654583c48e7f 0x25163f28a890ffd 0x223a4a0c6311281 0x6c2545c1a904ae) (w 0x8560e581cf042a 0x1f92018c0310395 0x7a40d84a8d892e 0x8540fc8189039a)) (q (w 0x2a465468782951f 0x18fc33c8675151d 0x7e40e54a93800a 0x258433a81a914be) (w 0x7e40e64a958c7e 0x25a44544a978396 0x604174826a9533 0x2a76312876e9537))) (q (q (w 0xe3254fc9410ee1 0x1fe4550c52f07f2 0x133c19187470fe6 0x2a9641b84229547) (w 0x2a9e2ab85390b31 0x2aa605b82af10c5 0x2aae1958351111d 0x2aa63c18aa90f65)) (q (w 0x2642556c1bb09f9 0x2aa43b840118022 0x8de11b868a9323 0x97414a81350295) (w 0x5e4143824d04b6 0xb9c13541358392 0xca4549414b82f6 0x14e41c6424d802e)))) (q (q (q (w 0xd5410a425b87f2 0x55c1904a9386fa 0x73418780511553 0x18fc31d89970d16) (w 0x8ec11b4aaf92d2 0x8ee24b877a846f 0xc0c3be4ab18fb6 0x155c49a84e5099a)) (q (w 0x2acc528877e9567 0x1ffc31783231562 0x1814305868b0426 0x1b5419286d90e66) (w 0x177c2e5835106aa 0x27e439c80a30806 0x9a40bd81790c4a 0x294624b877684d3))) (q (q (w 0x14e42734ab38f72 0x125c3bf4ab58aae 0x2acc55a87df156f 0x1f0a558c1791562) (w 0x1f8c3f5895304b6 0xd3c05182691562 0xbc05280930c76 0x1cec41b841f0646)) (q (w 0x11342e5840313f2 0x2aba134c62f0c4a 0x9441338997040a 0xb8453742058c7e) (w 0x814136831b05ce 0xe641d683af12c2 0x1ae41348a931276 0x3843a1864b0d0e)))))) (q (q (q (q (q (w 0x29401780050cf2 0x1cec41b841f0126 0x11342e5840313f2 0xe7c0a08476840b) (w 0x6c40ab83590642 0x73c0e481e900a2 0x99c26a89970aaa 0x1ae42d385ab04a2)) (q (w 0x18fc07087430d0e 0xbc00286790e4a 0x6c639d88070302 0x1441de821b00f5) (w 0x7244c1806d0d16 0xc7417382e1039e 0xcbc0d8826d0636 0x18bc10281810652))) (q (q (w 0x192c34380a30c4a 0x1b2c40387430ca6 0x18ec3288a3f0e4a 0x107c0528093005e) (w 0x177c39c8809086a 0x27e439d88370caa 0x1b622685cb0806 0x1b2049c0510429)) (q (w 0x4f2036c3c51282 0x8040a0c3210282 0x54c0c481f905da 0xbb417189688363) (w 0x14403d81430642 0x1ee0a981cf0392 0xc6c4cb812b0279 0xea41d7896100f6)))) (q (q (q (w 0x6c4549893b0732 0x18fc0a986790cea 0x5c05380e1000a 0x1b44a085cb083e) (w 0x1a1c35c83c50102 0x20dc3a186530cd2 0x202421a802f0e76 0x177c22689f90e72)) (q (w 0x1a2a03dc6550806 0x7320a1c309061e 0x51c039821b00a2 0xc8417181390d16) (w 0x1ce31d814302a6 0x265c11e812b1329 0x22e419780730636 0x18fc0a98651083e))) (q (q (w 0x5f405380e10c76 0x1b44a085cb002a 0x1a1c35c83c50102 0x20dc3a186690cda) (w 0x202421a802f0e76 0x177c22689f90e72 0x5603d86550806 0x14417680690281)) (q (w 0x54c04081cf00e6 0x8f410c809280d3 0x1904002867900d2 0x5c19780a701c2) (w 0x1ec00a841f1172 0x20244368435005e 0x1a1c3368669106e 0x1cec39c80810d72))))) (q (q (q (q (w 0x18bc4fc86550e86 0x100c2ef85cb0c4a 0x1b41e28941089a 0xd541be824c802b) (w 0x18241728618805f 0x7240d1868a80d3 0x9b418d82e705c2 0x87c111406d849e)) (q (w 0x61c4cb830b0346 0x1ccc1928aab0c16 0x15c439f86d5083e 0x1aac226835106aa) (w 0x100c39c873b106e 0x1cbc31f85cb0bbe 0x93c4fc87430c82 0x28d2039c17b0302))) (q (q (w 0xe64541407b8352 0x1ec053c9610127 0x6040bd80730846 0x1aac226862f00da) (w 0x20dc3a1864b0d0e 0x100c4fc824f0e76 0x1b631d85cb0bbe 0x1b2039c61d09c9)) (q (w 0x211a036c0df01b6 0x192c03680a502fe 0x1ca036c9f90e86 0x25443f98935099a) (w 0x1ccc30287ed0ffe 0xc8c1be81cd051e 0x172c0bc81f9083e 0x1ce422684030bbe)))) (q (q (q (w 0x1cec41b87430d0e 0x18fc265867513f2 0x1ce1aa80df01b6 0x4ae0e7837d083d) (w 0xa3c09e82cf0e65 0xdf419281cb00d6 0xc6c11e831f083e 0x1994328866901ba)) (q (w 0xd5431f84cb0c76 0xf1454080730256 0x20dc404843500da 0x37c3a186870e76) (w 0x19544fc873901b6 0x100c2268941002a 0x4ac11c85cb0bbe 0x1d0c34385cb00e6))) (q (q (w 0x1954036873b106e 0x27e439c8809086a 0x100c2ef844d002a 0x1ccc30380a080d7) (w 0x107c1be8a97051e 0x1a1c2e584cb00d6 0x2a0439d88370e86 0x18fc33a806d078a)) (q (w 0x195406f894101b6 0x1ce4404843506aa 0x177c226801513f2 0x1cec41b88b90806) (w 0x1ae201844d13f2 0x6240e481a9014d 0x36c31f86750806 0x57c09e407381be))))))))) (q (q (q (q (q (q (q (q (w 0xe6c54a812f00a2 0x172c20f893b0732 0x1a1c06e844d0806 0x1cec41b87430cd2) (w 0x36c31d866513f2 0x7ac0ff820101be 0x202421a8a8100e6 0x1a1c39d88370806)) (q (w 0x19544fc87390e86 0x2862e585df089a 0x132c1ce860d0e65 0x7240d4828f12c2) (w 0x172c03981eb0142 0x1cec41b87430d0e 0x27e439c8809086a 0x190420185df089a))) (q (q (w 0x195406f80db0c7e 0x1440498a9480e7 0x1a1c2e58073047a 0xf1439d88370e86) (w 0x1ce4404843500da 0x100c2ef844d13f2 0x195406f894101b6 0x29ea039c06b002a)) (q (w 0x7fc0f486190ae6 0x14411b81c90312 0x258454a80690352 0x107c49d8399075a) (w 0x1a1c2e580730c42 0x1cec3a588370e86 0x1b41e28a8110da 0x27e439c8809086a)))) (q (q (q (w 0x18ec20185df089a 0x18fc33a86410e5e 0x195406f894101b6 0xc82034c06b002a) (w 0x169c14686950272 0x5f41cf807b02be 0x297c4818a8700a2 0x19042e589610352)) (q (w 0xd641a78aa280a3 0x100c2ef844d086a 0x1a402880738fca 0x36c06f86ab00d6) (w 0x1ae4343841f0c5e 0x1b41e28a810e86 0x195439c8809086a 0x1cec41b85df1282))) (q (q (w 0x172c201801513f2 0x15cc27f4051889a 0x1b6320872f12c2 0xa540e2807309b1) (w 0xe644be899704aa 0x18bc18c823500da 0x201c3a186ab0b96 0x202421a886d0e76)) (q (w 0x177c22689f90e72 0x1ac392863f0806 0x37c320805100d2 0x5600a865501b6) (w 0x14614a82cd0e65 0x107a00ac6250029 0x20dc1e28015002e 0x172c20189f90e76))))) (q (q (q (q (w 0x2aaa00ac631089a 0x1f92034c32506ae 0x1e0c24b806b8c62 0x1b61e280a30ffe) (w 0x72a018c02b0061 0xc421d802d0052 0x5ec177826a8063 0x1b6312806c80e7)) (q (w 0x2a3a049c1a909e1 0x28621d895f06fa 0x19d2053c92713f1 0xe0c54b83350d82) (w 0xefc21d8029005a 0x10ea014c0010786 0xd5c0218a97005a 0xa434988970cea))) (q (q (w 0x12b444780018002 0x19ec05040298956 0x444b80810cea 0x12b400b80290e8a) (w 0xf442c740018956 0x14e41fc825b074a 0x1fe43e284830aae 0xe9c19287ed0fca)) (q (w 0xc8c3ff84030002 0x1d0c34385df0c5e 0x1d0445a87391012 0x27e439d8837083e) (w 0x622685cb0806 0x100c070802f0875 0x5e43e28031002e 0xabc0b68899138e)))) (q (q (q (w 0x1ecc3f287850ff2 0x24404684030ee2 0x4317879f128a 0x100c2ef85cb083e) (w 0x1d0c34384a3089a 0x1ce4404873b106e 0x5e4018400193f2 0xb60b689c68053)) (q (w 0x2017c5b309bd 0xf1403680151282 0x149426f40018c62 0x1fe426685570063) (w 0x10e31787ed0fe6 0x2861e183c70126 0x72a070c0db12e1 0x95c32080190026))) (q (q (w 0x5c03489608033 0x3840d381a9083e 0x1aac2e5830d0e7a 0x10ec39d88370e86) (w 0x1ce4404844d01ba 0xf1420185df13f2 0x2a5a034c4ab095a 0x4ae0d3802b8056)) (q (w 0x37c0d3802b0875 0x662002c671000a 0x1b43cf402b8ac6 0x1aec0d4835c825f) (w 0x19dc35e812b0032 0x661cd8a85066a 0x10cc00c895f0085 0x113420185df0b96)))))) (q (q (q (q (q (w 0x20dc3a186870d56 0x27e439c88090e76 0xbfa00cc0170646 0x8e40a6813500ea) (w 0xa5403d8757060a 0x13bc54b85ab009a 0x5b4021808d0352 0x19bc3b887e50f0a)) (q (w 0x1fdc31a893b026e 0x10ec065808101be 0x177c1cd84710032 0x128c4a0844d0806) (w 0x1a1c355806d002a 0x1ce443688090e86 0x6600b832313f2 0x6a444d832506b9))) (q (q (w 0xc06d82570876 0x1be437d80050d92 0x100c2ef8019095e 0x1aac0368015089a) (w 0x1ce440487430d0e 0xe92001c01713f2 0x28400140058906 0x1ce443685df0646)) (q (w 0x403483c513f2 0x172c20f812f002a 0x1cec41b844d0806 0xc2000c7ff13f2) (w 0x9540284003899a 0x66065895e802f 0x2018c30b0d1d 0x2a2a000c6250c62)))) (q (q (q (w 0x25b453b8a8714ea 0x177c2e584030992 0x201c41b87430d56 0x172439c886d0e76) (w 0x281a021c001089a 0x1e1412c82af01d6 0x1463e287710f66 0x24414280290c75)) (q (w 0x1ecc4c88259055e 0x12b425586d90ee2 0x544a085df00a2 0x20243a18687099e) (w 0x108c04688b90e72 0x20dc20f832f0662 0x172c20189f90e76 0x1e7c4258001089a))) (q (q (w 0x69c39e402980da 0x1aac021889b0d8e 0x22e401486310e86 0x1cec41b841f065e) (w 0x11342e5840313f2 0x10e00a83c30002 0x1fe2028c63f14fd 0xb63c287c5005a)) (q (w 0x22e400a84a30c5e 0x100c4fc873b106e 0x1ac54f8001089a 0x12ac021843a8003) (w 0x177c201800101ba 0x1ce44048015089a 0x257a000c02913f2 0x151c50b40158dd6))))) (q (q (q (q (w 0xd3c47c402980ca 0x10e03287350246 0x1a60c8853b1235 0x1352036c0cb0241) (w 0xabc54f40758992 0x38453c843a80f7 0xe7c18680dd0e7a 0x14ac4fe40819136)) (q (w 0x28603287348123 0x1e0a070c1610ea1 0x3ae046809710c6 0x1e3a095c3570875) (w 0x5b416d41358002 0x4e6032881e826f 0x32c3f287470f0a 0x100c1e184ad0876))) (q (q (w 0x202415c844d0bbe 0x4f626789f90e72 0x1f943a381370f09 0x4f404084ab026f) (w 0x1d0c39c86ab1012 0x100c04687b313f2 0xae4318844d0bbe 0x133c1978331026a)) (q (w 0x1cec4fc4081953e 0x204053413d906e 0x20622685cb0806 0x107a0a0c4c909ad) (w 0x172c2018081027a 0x1a44a84081889a 0xc8c3c782b90fda 0x20dc211841f011a)))) (q (q (q (w 0x100c04089f90e76 0x2a7c000844d0b96 0x107c503874680d3 0x1d1c02189508103) (w 0x1b94404870f09ae 0x1fb426480810dc2 0x100c1428a2d02f2 0x1f9422685df0b96)) (q (w 0x96403d894b0fe6 0x10c04680a68087 0x18c409a80bb01ca 0x100c54f80690516) (w 0x1d6a034c44d0b96 0x1ee3b987590146 0x4ba040c0df0255 0x151c4e1406980d2))) (q (q (w 0x92c2a381e4814f 0x4be31287e28257 0x24209ac54f09b1 0x91c0fb40918322) (w 0x18a43df413d8486 0xc4c18881f68287 0x57e38387f2828f 0x2820c4c89d0849)) (q (w 0x1f120d1c7c5069e 0xbfa09cc7e50272 0x24343ae41b18452 0x79624983a4838b) (w 0xdec1aa815f0e8d 0x9644a5415f869e 0x1e3c318813883d3 0x1e140658a9f0002))))))) (q (q (q (q (q (q (w 0x4e6034865501ba 0x107c1918091026d 0x195406e85cb0c62 0xd543f9873b106e) (w 0x2a7c15c808d0272 0x202421a80010f1e 0x177c22689f90e72 0x10a09bc0690806)) (q (w 0x2ec072808d0c62 0x2a7c000878f0f66 0xae409c4043826e 0x4de000878f153e) (w 0xd543a380910fe5 0x10d4191813706f6 0x1ce441b8809084a 0x172c20189f90e76))) (q (q (w 0x1e3c034844d0bbe 0x68a048c0430002 0x20243f9843506aa 0x32c370895103d2) (w 0x18c439184230fca 0x11342ef85cb0806 0x1e3c54f82b900d2 0x2443d980430002)) (q (w 0x24605d80e48087 0x1ffa05dc0a112a1 0x18c43f28625092e 0x10c3cf80a30f06) (w 0x18c405d87e481cb 0xd3c54f80010f1e 0x27e439c8809086a 0x1a420185df089a)))) (q (q (q (w 0x5e427140bb8f8a 0x1ecc29584cd108e 0xd540af87470fe6 0x109419180bb06f6) (w 0x20dc404843501ca 0x1d0c39d87390c96 0x1e3c021879f13f2 0x177c2e5840300d2)) (q (w 0x472000c001089a 0x2962021c05501d2 0x20dc54340698656 0x257c377870c8177) (w 0x1e0c04b877081cb 0x1de404b8764826f 0x57e07d800c8273 0x1f140d1c5491359))) (q (q (w 0x7e629a88e483d7 0x7fe3f6853f0c6d 0x32095c0630255 0x2182100c0e301d2) (w 0xa041418179011a 0x8562bb84f8840b 0xe0210cc4850749 0x239c407421b807e)) (q (w 0x272210fc403084a 0x15e42ca42239352 0x8de17f861d0486 0x22e2126c15b11d9) (w 0x138200ac403002a 0xd22128c5570a76 0x124c1a6425b876e 0x36c03442678052))))) (q (q (q (q (w 0x9a62a2860280d3 0x32146c5451359 0xfc40f428f80aa 0xdfc2528068859b) (w 0xd54400880312be 0x1a620185e70102 0x2062ea87010511 0xa262ea870109ad)) (q (w 0x22ea167c5d51389 0xd5426e837f0ad6 0x43608686f285b7 0x56c0f386631199) (w 0x109409e81790dd2 0x7143ba82f9136a 0x29242db8497040a 0xca42ea84030a8a))) (q (q (w 0x7e43d584c90eba 0x714180808085c7 0x1b3c42f4081811a 0x109437086e510da) (w 0xb8c3d68081059e 0x1eac2f184c906aa 0xca42ea840303f2 0xb8e04b8a508103)) (q (w 0xb9606c84030499 0x292a11dc0970475 0xb9e27184e10046 0xbb62d985b7050a) (w 0xbbe27083391401 0x107a187c6f1083d 0x43fe43118baa 0x1ecc35087f88627)))) (q (q (q (w 0x18a43b5431b8c52 0xc9651187b2863f 0xd4618983358ee2 0xc4a11bc3e9046d) (w 0xa343d6431b8636 0xd6618087fe851b 0x13241ac87470409 0x96415d81f90fe6)) (q (w 0x175431b85490a7e 0x1b844368820840b 0x25c16784250b06 0x1e041aa85e30992) (w 0x100c3e187f112aa 0x160c26e43598baa 0x1b84167835d90da 0x1d1c21285e30992))) (q (q (w 0x100c07587f30f8a 0x1fe410283590baa 0x7e429f86a10806 0xaec0ff86370a92) (w 0x644176881c83ff 0x2043d482058a7e 0x1e9c3d888250f42 0xc4c15d831b03fe)) (q (w 0x20620e8351020e 0xaec2ff85ed1065 0x4040844b0ffa 0x1a8446740818386) (w 0x18cc14641ff8626 0x206040831303fe 0x7e1338105003d 0x139a0ffc4950431)))))) (q (q (q (q (q (w 0x180a10cc5590672 0x18a43ff428d8576 0x9a21a8c7f90637 0xdf618983598576) (w 0x22e4187835d0dc1 0x1f142ea84c90896 0x100c3f987ed0e8e 0x1fe4146853f0a92)) (q (w 0x134a187c2bb03f2 0xaec102435d8b16 0xdf42f3830e840b 0x1dc2040c3130102) (w 0x18ac3ff430f889e 0x206040879e86fb 0xe4c1cb83c906f1 0x23dc0b887828703))) (q (q (w 0x139a1ccc08d0146 0xe6e2a081930682 0xe7634f88671291 0x2d4054828f0249) (w 0x2d615f8a1902e2 0x274a147c5b309c5 0xea612788ad10b2 0xca41ef83550311)) (q (w 0x8940e041898806 0x1a20e0c1e703c6 0x1a74034c8090d9e 0x1a437242258d2e) (w 0x21f401440698dc2 0xc4a1d7c3f90142 0xafc13443bd8d42 0xbac1ce85a08787)))) (q (q (q (w 0x1dc43d9839d813a 0xf0c04085d9077a 0x1fe21dec7ff0626 0x179c3d543c58c52) (w 0xef41e244338bc6 0x554186880c877b 0xef61de87fe886b 0x17f216dc54505b5)) (q (w 0x15140a144718a7e 0x112c18988250c06 0xafc3b84477877a 0xc4c23b844f0957) (w 0x209c3b74477877a 0xef422784770fae 0xef6217841d0626 0x11de1a783231059))) (q (q (w 0x10e2256c5d91549 0x37425486fd114e 0x12be38484388953 0x132e24988b70009) (w 0x6be0d7835b1165 0x283a018c3070061 0xbee17d8303027a 0xbec4d7813d1411)) (q (w 0x7da17dc53b0aae 0xaac2e0825f042a 0x28ca181c5f1028e 0x93c0ad89d30d32) (w 0x13660b288ec89af 0x2aca295c2b5109d 0xfcc1a64555904e 0xe340ea81db04a2))))) (q (q (q (q (w 0xd361fc8735045e 0x2082188c8370621 0x1b3438b82fd0b0a 0xca426482cf0622) (w 0xc4c29587b287e7 0x26f44f787708ac7 0x15e605187828ae3 0x1fb41f98583892e)) (q (w 0x180c3e2853f06aa 0xf0c15f88270ff2 0x15c420187e50ee2 0x15c418943f38bce) (w 0xbf418886cc8b0b 0x1fe43f6874707be 0xbf63e28a4908e2 0x32c366821b0239))) (q (q (w 0x100c19480150622 0x24d44f0411d86aa 0xd5417e85b1097a 0x1f14046811d0fda) (w 0xea43c18167104e 0xfcc25487850806 0x16143b882bf049e 0xef418985630bce)) (q (w 0x127c1d2421b8102 0xd2217dc2fb0916 0xa3c45081c100b6 0xf7c112826d02f2) (w 0x86c16f82fb0ff2 0x10c08e87ed0a7e 0xa2c2ec841d011a 0xea43c1816709d2)))) (q (q (q (w 0x16cc12784a90f0a 0x209c3e2835505fa 0xfcc2c28771057e 0xef418985630bce) (w 0xb6a021c4030102 0x1fe436687170a9a 0x6241948311059e 0x4762ec84030992)) (q (w 0x89421288c904e1 0xbec3fc83df00d2 0x10c08e87ed0a7e 0x1f141aa82fd0b66) (w 0x1dc43c182bf104e 0xea412785e70bb2 0x158c1de831307e6 0x10e2c284030102))) (q (q (w 0x1daa034c82703d9 0x135c544411d8c66 0x176420184d88313 0x1f920f6c0d9013a) (w 0x10c0c4c1ed0312 0x10e1de80810ac6 0x7f2040c3290621 0x37c0d741ed90da)) (q (w 0x604194885c835f 0x216c211421b8bb2 0x69c1ab88b2844b 0x1eac41787a0834f) (w 0xb6e0268938859f 0x1c4c385868703d9 0x93c264818109aa 0x5e323801683db)))))))) (q (q (q (q (q (q (q (w 0xdec3cb88bf0b0d 0xa7606e829c85f7 0x21820b1c163130d 0xca410d82fd8b56) (w 0x257a10dc5d90302 0x1cc36d410d821a 0xc462ba84fa80e7 0x20dc46384d10849)) (q (w 0x10e437986ed0c96 0x2742ec840301b2 0xd5e2ba858e8627 0x17640528a530309) (w 0x1764052833105fa 0x137c01584e2830b 0xd040cb84e28057 0xe601c84fc85fb))) (q (q (w 0x7f21dec51d0fd9 0x201c341871914ea 0x13242ea86a50d4e 0x295a1efc24f0302) (w 0xfe455343418682 0x10e634c826a87e7 0x168434f88670e7d 0x136628f821a88e3)) (q (w 0xc42238c09d08e1 0x1344135431186c6 0x1bcc376864b0aca 0x147619c889e89a3) (w 0xe922b1c82f0ff9 0x3bc3e045658aea 0x14bc3e045638ac6 0x27422b1c5630a5a)))) (q (q (q (w 0x129426045858aea 0x33c36f839f07c6 0xcbc0b1810b1006 0x196c37686ff0662) (w 0x142c26484ad10c2 0x1fcc04e81650302 0x176420187710fda 0x16042f685fd056e)) (q (w 0x15340c281ec819f 0x142c2fd85b10c3e 0x1fb43f987b30302 0x33e06785d90806) (w 0x17ea0b1c5430f89 0x15741d2432f8bda 0xb430f84b90966 0xb0437e85b10f0a))) (q (q (w 0x142c12783df0bf6 0x1f943f987b30d6a 0xcbc2c087c50fda 0x1e7c2b18163019e) (w 0xe7e1ef88a2819f 0x1d21f1c543065d 0x153438780758a16 0x604135840d0d3a)) (q (w 0x58c2fd440d8bb2 0x722260c5ed095b 0x28d434e82390d06 0xf7c05281af04da) (w 0x1ecc206824f0352 0x176420185fb0b62 0x1fb416f850b0302 0x13040b184330fe6))))) (q (q (q (q (w 0x1ff43cf80cf0ac6 0x16cc51e8934819f 0x58e29b85570b62 0x6b412b8307030d) (w 0x5ec0bf86ab1146 0x100c21182250dd2 0x8e60d4824f0bb2 0x103629b81630bf5)) (q (w 0x81c27040cf819e 0x33c3fe44c19476 0x13643f640cf8f1e 0x219c1ed455d8806) (w 0x2041aa87110d9a 0x1fb43f9874714d6 0x2062ec837b0806 0x147c2ec81810dcd))) (q (q (w 0x15944b743db8a9a 0x1e0c2dc860f093e 0x100c3f683db0c3e 0x2021edc55d0146) (w 0x15741ed87ed0a3e 0xa242d5826c87b7 0xca445c86e90c96 0x1764201851f0302)) (q (w 0x202144c2df0fda 0xa241ed85030a5a 0x206067879f0aba 0x147c10d80a31521) (w 0x1fb406780810806 0xbd417d87988103 0x33c04087970a3e 0x24d42dc863c8103)))) (q (q (q (w 0x17ea067c5370aae 0x1034040421b8a6e 0x25ca040c7fd0f1e 0x20bc3e242898a4a) (w 0xf6e41787be85f7 0xb843fc8a990fe5 0x52c343818104d6 0x176421186e90c96)) (q (w 0x146428587ee8297 0x894129814b030a 0x28d20a5c5d90302 0x2044f041858aa2) (w 0x7b40d78184844b 0x1dd412783df0352 0x8920c2c77d0866 0x100c0a541af892e))) (q (q (w 0x52e04087ed05f6 0x288c28c882f0309 0x1ec3bf87770ef6 0x52c05180a5035e) (w 0x1e3c2ec80810806 0x1240b0899280f7 0x1ecc2f689ca8297 0x17ec2ed89bd0472)) (q (w 0x1ec3e284cf0a7a 0x15c045800c830b 0x22e0b3811f00ba 0x3a445983410019) (w 0x22c06580e30232 0x12a42da85b70f0a 0x1ecc2fd81a9049e 0x284452e87f30866)))))) (q (q (q (q (q (w 0x1dc43c182fb0a7a 0x27404684030f8a 0x28c03d8a910146 0x1c7a03dc78f030a) (w 0x1ec3cf408b82ca 0x38e4f587ec80f7 0x1f942c1840309b2 0x1d1c2c340e9919e)) (q (w 0x466290837b0fda 0x1ca08fc8cf1519 0x35c0d2865b10aa 0x56c08689070222) (w 0x59e174823f009e 0x1dc419285e30471 0x100c08f878302ce 0x1fcc08c84cf0bb2))) (q (q (w 0x1f942c187f901d2 0xaa074c78f119e 0x466003802b8692 0x1e7a08fc24f13a5) (w 0x20603d808101d2 0x106a074c17b04d9 0x229416e808908fe 0x37c0d3408984be)) (q (w 0x59e15681e881bf 0xc420c2c5390431 0x142c1ee41a78a5e 0x7a62f38256835f) (w 0x299a10cc5cd0bc1 0x17344fa42258566 0x94e2f889988473 0x137212bc52f0b09)))) (q (q (q (w 0x144c52f425f8bc6 0xace28f8a6a84db 0x24a16ec5e51145 0x175453a40938bca) (w 0x4d62e781348623 0x101216dc52105b5 0x179c32743418baa 0x1016068843487bb)) (q (w 0x218221ac5370d11 0x113c10f447f8baa 0x7b628581ec843f 0x12ba086c4590219) (w 0x6040fe44a98bce 0x12be2f28a3483fb 0x2a2a0c3c5e7030d 0xc0405744d992da))) (q (q (w 0x97e284825e815f 0xf7a26ec32914e1 0x175c0f643df8a16 0xd362a3834c83db) (w 0xc5226cc5e509b1 0x6ec47082a901f6 0x247446a800d03e2 0x2bc06082590bd2)) (q (w 0x269a18ac2b10602 0x2bc18a800d1246 0x96415885e90182 0xac449587c4815f) (w 0x56c02789928183 0x1fe43c1823f066a 0xac414588c302f2 0x54c19042918522))))) (q (q (q (q (w 0xc1437487850d72 0xbfc1528425048a 0x1e0c4bf87470baa 0xb7c12c84e90fda) (w 0x17a414887f9047e 0xdec05782b11222 0x2bc2938636815f 0x20420180c10f1e)) (q (w 0x30602784ea815f 0x1dc4122c2bd0bfd 0x109437486630182 0x100c3f687470baa) (w 0x1ecc17d837b0bd2 0x1fe411f89088523 0x13dc0d08981019e 0x1a0c4e4834f1226))) (q (q (w 0x30432c865f1012 0x1334293837b0bd2 0xa9447e8770854b 0x10743d982910a4e) (w 0xa4617d85e90806 0x247a152c6330f4d 0xa443c742fb8652 0x251a057c081015e)) (q (w 0x26fc46e86e1038e 0x1fb43a385d505f6 0x14541aa837b0806 0xa464bc8080838f) (w 0x21b41ad833109b1 0x23ac10f80bb0c8e 0x594252865b0cb2 0x1754201808b139e)))) (q (q (q (w 0xb943c1408b81b2 0x175404587e5092e 0xf7418880508117 0x5c38781e90392) (w 0x1aac343880910da 0x108c37486e10dca 0x17fc1dd82ff0426 0xaf44158581047e)) (q (w 0x1324285808b0ee2 0x6a420187ed0baa 0xa642ce88ec802f 0x5944e786590c8e) (w 0x163c0d8861e80a3 0x272c1f983f90b62 0x1fe42ab80510fca 0x16044f040518a7a))) (q (q (w 0xa642ce84228117 0x196c32c88370c8e 0x125c3c1815b101e 0x100c06c80510116) (w 0x14600b87c50352 0x22e18080b71085 0x1443b882bd14b9 0x43200bc7c5002e)) (q (w 0x10d2028c04f01b2 0x278405bc9850b66 0x100c0288771057a 0x107400b837b038e) (w 0x1e1416681cc8177 0x1ba406580dd0d0e 0x14540d48815054e 0x43620180510ee2))))))) (q (q (q (q (q (q (w 0x1ecc21787490539 0x22cc13f806c8363 0x4341a4859d09ca 0x5b4496861d0926) (w 0x16dc26d81b10f0a 0x8fc05d85ff0b66 0x1dc415e80b70ff2 0xd5428a81c700a2)) (q (w 0x1ecc0d4801706f6 0x100c20e87f30f1e 0x20405782910866 0x1460b688b6802f) (w 0x2592036c5431045 0x7ac00b40af8646 0x4360c4879e8177 0x5c15f87710176))) (q (q (w 0x62628180428177 0x2ec0e3c8250f89 0x5c0c4828d002e 0x4340c489ac8177) (w 0x1fe428b8042821b 0x84e284804283d7 0x5c05d810d0ae2 0x1fe42868570843f)) (q (w 0x10c25587ed016e 0x2ec086837b083a 0x442086c21f002e 0x292210fc1610096) (w 0x10c0f58509137a 0xdec10281eb8fda 0x2ec08682bb083a 0x280c34b4017802e)))) (q (q (q (w 0xf7c14c82710862 0x142c0c081a9049e 0x1e3c3cf87b30992 0x17542fd85db137a) (w 0x1e0c17486b08177 0x1fe424b824f0352 0x150c3c7879f0fe6 0x2ec3e28325105e)) (q (w 0x2ee225830f1446 0x132a086c4930009 0x1e0c36b878502da 0x58c3fc823f092e) (w 0x1e7c3e287b30fda 0xa3651185fb0f1e 0xa463e2853d0fd9 0x1f9405d8771051a))) (q (q (w 0x5c224844f0896 0x21b434181fc8177 0x1cf40a98656851b 0xa4c21884ee82a7) (w 0xa762f186a50e2e 0x2782153c30f002d 0x112c3dc82cd80da 0x1d240a942e58892)) (q (w 0x6a411f80510f0a 0x1fcc4158783074a 0x17a4511844b064a 0x1e3c2ff84930906) (w 0x1b452e83bb05be 0xaf417285ff0116 0x2ec153844b0f8a 0xafc0e3408b802e))))) (q (q (q (q (w 0x22c00b844b054e 0x22e412875e802f 0xa205dc8410f89 0x54e20180a108ee) (w 0x93c18680dd0951 0xa9e02b8394838f 0xa2426f819704b5 0xb962ab8525099a)) (q (w 0x1ff2182c9b709dd 0x143c0e44017802e 0xc463268658861f 0x1eca00fc01f0051) (w 0x26e04b809b0fee 0x22ca18ac0970f05 0x3642f382230b56 0x113c22487648447))) (q (q (w 0x7401283968663 0x187c143855f0336 0x16c42db83e7126a 0x127c24585fb074a) (w 0xc54180808d0a86 0xdec03d877113c2 0x39203dc331002e 0x1fb43f980e58352)) (q (w 0x26c3d9878f0f8a 0x100c20e80cf05ea 0x233c13283150602 0x26e4bc83310ee2) (w 0xbd43ed80e50fb9 0x1ee4201841d019e 0x1e9c18080d913c2 0x26c3b281390f16)))) (q (q (q (w 0xcc403d808112f2 0xb34040407b802e 0x11243f2409b80f6 0x112c3dc409b8136) (w 0x13743f640e58892 0x107448880b70fe6 0x1e3c4f087c5057a 0x1ec04d80e50102)) (q (w 0xa943d6407b8ffa 0x39611d87668137 0x48c0cd816d0209 0x1bd414288d7024e) (w 0xaf451185ff0b6e 0x10bc24b8137020b 0x20403d8017011a 0x4e624b8136824f))) (q (q (w 0x48211dc07b002e 0x19f40b688090032 0x8fc0d881c90f0a 0xa443f987f90352) (w 0x140c201841d0f1e 0x16dc1428179064a 0x180c52e80b70f36 0x8ec15e8a230bfe)) (q (w 0x23420e8127099e 0x66040807b002e 0x125c040c5790f3d 0x6c603d8017024f) (w 0x10bc0d881050ee1 0x64227807b011a 0xa44301407b802e 0x133c0d88771057a)))))) (q (q (q (q (w 0x64227844b00f6 0x2743cf40198ffa 0x209c03dc0170ee2 0x14343fc41058032) (w 0x15c40f58043016e 0xafc3e28107083a 0x10e082801900f6 0x112c3c380a30aa9)) (q (w 0x5c03d80430892 0x1eca021c0190386 0x10a03dc77101d6 0x3ae4f0801906b2) (w 0x62417188f30115 0x10c15d8825002e 0x1df2045c01901d6 0x392082c769012e))) (q (q (w 0x23cc24b81050426 0x209420e8205002e 0x10c15d80eb03f2 0x640c4808b0032) (w 0x5c22580ba802f 0x5e3fe80190086 0x144c3ee401980d6 0xef400040438f16)) (q (w 0x144c3f9408b802e 0xfcc03540bb8f1e 0x13043c785230f8a 0x133400b80010a06) (w 0x1592072c08b0aae 0xce41fc858f0906 0x133407284df05ca 0x4281841d0176)))) (q (q (w 0x640458557002e 0x42a045c01712a2 0x1bcc2688663063a 0x1619d800481cb) (w 0x39421d834f0726 0x3ec3b8800d00be 0x8940d380cb01ea 0x177c20181b70606)) (w 0x22c1fc887f089a 0x39600b80010a06 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66527433515093),(1,1085497268072390852),(2,9335065924476379635845),(8,10920940888539839766533),(10,31133566493744192247373846),(11,139096274690133),(12,139103254011989),(15,2821372337703397564016388357217684337252876441),(20,8892344063958235553945),(21,42041541452770861791971978035911262340),(22,8302034716406730784798),(23,1112518865903722692),(24,222105577119788),(28,74357498236005667501695111),(30,122060220457095),(33,8486511172590022500448),(40,1013423729102020761),(52,9187559505536926621768),(53,1835129),(54,1121528811856765081),(57,6247269378149671555078905619709958),(58,107598678076772488547999780),(61,76471347307679521557626901),(63,72845455265533977341075596),(64,98966516178965),(68,5071174397523272421231499501068471),(69,139099495915605),(71,8412530502476195242009),(72,6752323575429251391542),(73,108202919607636518030991401),(77,131956429209654),(80,8892344063958369771673),(83,8892393616748611764393),(87,59542843625801021925785608),(90,9187491951542784958614),(91,76473745654667421163258040),(93,126455112474729),(96,693273021577906737622934560788),(100,954862087519248519),(102,31133566412661804285370376),(103,76473745654667421163258044),(106,15827450544176243048456),(111,217903744076398367667885776903),(112,702640708921819161),(113,16711999588),(114,2821372338201858030240524526044165582849744916),(116,93091568025196665124528169),(119,16712007911),(128,968389382095954055),(134,16980385998),(140,42041541452770861791971978035911262343),(142,131951596675096),(143,1387155418165714973),(147,1139534412863152149),(149,8892235968219517862033),(150,23576857594774246954082331),(151,138553498476640),(152,131953475723316),(153,8191196642473344655502),(154,107599010140684363212816420),(155,85772108210197),(156,1139534410984103957),(158,132503634845865),(160,107598678058758090038738980),(161,131954818129992),(163,105015642783903),(165,257518126310462717474587705361),(169,2687546083953450433336519141083623157597380628),(175,824246153117843588),(177,76473745681695617137934504),(179,1040432131384615062),(194,1085493418036633764),(195,421966752096624259329823143097241952206852),(209,136902687924278),(214,1396172513025081391),(215,13134545706772720951337),(222,609136625549358428175966994566),(223,569517405582540486678446145689),(224,574473698252265855907775185030),(226,6715317487940734992405),(227,28413003779760659003514911),(242,139103322194126),(244,1396163716931960851),(246,32644797613767974375989252),(247,37478951172067865758367772),(252,136904701313193),(253,589428548463757269909757713303278266425382),(254,7261835529744121302002566739337220),(255,15101182109),(256,87421443301508),(257,37480832969667857997201445),(261,76171219038349435975893196),(266,74357830281905344559308966),(267,886396201694677381888801579044),(268,13872496536165005320245),(269,136905708413157),(271,10330573038178409807889),(272,1002839641639843438053548269609),(273,2109625641027444646751466701504537),(277,9076626847213997441172),(279,1044949476249747589),(283,76473450434692551600939177),(284,11363739317949035880468),(290,136905707921561),(294,287228688618555549263105015828),(296,9335137994716478775460),(297,8892375605650314944687),(299,9076883578784056991945),(301,116561655931012),(303,13208364209366677250121),(307,5132046385739881878291821473505412),(308,136905372401833),(309,1387141674136010772),(310,89464975227449398050234376),(314,16712130646),(324,1085497268072390820),(326,8621046651157975999391358970568708),(327,1112516666678870180),(328,136904834842696),(329,1396149973036613654),(331,11437512780695877181465),(333,1121523866067706025),(334,8437739917780722073242583626604582),(339,8560226109437932413063),(345,107598198429891477224464425),(355,11437512783995016241190),(356,70427788251393435828002964),(359,1121496369619075126),(364,1108009767241474203),(365,99136086568917154631327761),(366,11437445230550093045801),(371,70126147164364328548991125),(374,611612505554079163135789801636),(375,5111761501465225093724939937620132),(378,16712081639),(379,103915996954781),(381,102762421305909871135760404),(382,8560320698774204096645),(383,139100905971886),(386,93998336375069806460190758),(391,89464680079540369936924708),(392,10367601624420723245078),(393,19608242840928193490152244789146722329),(397,2064497),(399,131951596904472),(402,16711360566),(407,16712007863),(416,31435797944143150066507784),(422,5132046385135418968484508832571561),(424,2064624),(427,8892393620598915989711),(428,136905372377257),(430,881448370989392170525762658372),(431,10957762314144546209800),(439,999917328669024391),(446,2064481),(448,70126184003803232857030790),(450,981902929958609095),(460,616562149057825009877450661909),(461,1062975419631083653),(462,309520071917132709844245454873),(463,2393581855892634949342602126073897),(468,3247009808024875737117),(469,126034354072504369630814285),(471,8892344063956423540889),(472,1044947826982305928),(477,76473671863186975331123381),(480,108203214755541699263078479),(481,136905372278937),(482,1966205),(485,64987400661665223802036359),(486,8892393620598848618670),(493,1121528264113651784),(497,136905372541111),(502,72845418376549429549342860),(503,123709689569481),(505,9335137994716411928752),(510,1085491220153835665),(514,35666558688424741988196377),(515,886396201694690895436865437737),(517,12618036865012607426579),(518,9335174030110768922792),(528,1531272257522401300),(531,15827828879534317928468),(532,224854020571180),(537,126456051982423),(539,255044061096568090691153240086),(540,1265544484197007380),(542,232759326963731751916120752136),(544,122060220711062),(547,1013428127551529110),(568,36573216159650315363590169),(570,10957888426480662511636),(575,2109620692289638961272484285153300),(588,139102852391118),(598,136905708413000),(599,6287802009404685512048074960191492),(619,3210116305033915244569),(622,3800484190580992712745),(633,75264709141079201391853767),(637,1071984270166769830),(639,13208364209366676987945),(654,9335097462319832735945),(661,16711606441),(690,1085498917339742412),(694,108203214796074095909396553),(700,85767611654165),(713,8892402627796626940069),(719,9187528004530670469273),(720,11363577188362450542617),(721,8560320698775009263749),(727,84930285846742924660236313),(734,107599010100150317097787465),(778,16913490106),(790,138554572218465),(796,116561655931045),(799,222652312633348),(801,7748447747163028619411),(802,126034501659974905216278596),(803,3383607),(804,3514653),(805,3547445),(814,108202698242201285109932073),(816,3514649),(819,84122639433780),(821,3514655),(825,2454463750953809558968432324689940),(832,117110136283270),(833,3481897),(834,70126110207823587592184006),(835,3547433),(838,216060075294796),(839,222105241501740),(840,126034354072493372836585513),(844,2531609),(845,18740564052032768300023828),(848,136905372393641),(849,10367592619970448998420),(853,3547447),(854,26598397344524330000916488),(855,959382182505652371),(856,34155880916661281571020838),(858,136905372541112),(859,8560320698775009566884),(863,257522057164172478927826354196),(866,3219821),(871,3481929),(872,2941257),(877,6247269378149671555080555692457990),(878,8892362091552025682056),(881,564564738657337360201624461447),(891,8892362091551219982469),(894,1396163716932059167),(897,1765472634030112814),(898,8560329705973257527462),(902,13208332683068834390054),(903,3481957),(906,1396146123605008409),(908,3481959),(909,128150748948012475185659933),(912,828761848245551251),(917,117112082432069),(920,828750302635278469),(922,8892344063958369771656),(923,118207768879236),(931,125357748035653),(932,12214329375),(933,3416445),(934,13909241365938074451976),(935,125357748330601),(968,1121498015665127448),(970,9187433413538822389784),(973,136904701681848),(974,1121526062205304956),(983,136353804632183),(1024,103366958043230825345597513),(1026,7859218300092588294291),(1027,3416421),(1028,3383639),(1029,2547993),(1030,2393542236369772647757286555721750),(1032,2810137),(1033,11437373172956055117855),(1035,959382182840926341),(1036,959382182841196677),(1037,1387154318519672857),(1038,1121531562716209321),(1041,136904768397465),(1042,136902688047273),(1043,136902687924377),(1044,1013431975842226336),(1045,136901546606664),(1047,16711999689),(1048,2548021),(1050,881448370657337257603008897060),(1051,3416405),(1052,8707894651363880632489),(1053,1040449725517078678),(1054,9076811512392851906713),(1055,1013428127148531847),(1056,136902688022697),(1057,1112492474403037332),(1058,15348087403687419478024),(1060,136902688039081),(1061,2064505),(1062,16711868600),(1064,89464348029142593159110694),(1065,1121531560635859113),(1066,3416373),(1067,12138353934861957513224),(1070,2352977417163207235219136799080468),(1074,114852565098911132782813244),(1075,3514709),(1076,3088725),(1077,1013428126947205270),(1078,3383655),(1079,107900983300638041969311782),(1080,9335137999664684245200),(1081,7932928714642126086279),(1082,102762974708232081482604564),(1083,131407076188334),(1084,8892402627796627202245),(1085,14631420101),(1086,1013424278723928224),(1087,9335137996364538290345),(1088,1031441426750316677),(1089,2531625),(1090,11400556238304780271652),(1091,122060220211335),(1092,6789163015433608175749),(1093,9076816018191838306482),(1094,11363716812595618291732),(1095,3320765255821304053764),(1096,1121496924677243028),(1097,76171182117838041390874820),(1098,11363716799950899028004),(1108,10920981453922841731110),(1109,9335160511064878760114),(1111,107598124629397786098835497),(1112,103366625961301253502320695),(1113,217903744076384856869003640854),(1114,3514697),(1115,1013423729102028959),(1116,12544240882069076066377),(1118,812119194395110487953636663321),(1120,8412616117598292582454),(1122,1035950524204638342),(1125,905307647540011140),(1127,1966177),(1128,19275996696640531701773554442796867654),(1129,287233222680611878381157646344),(1132,15975263202941212065817),(1133,2695449),(1135,1121499673590669476),(1136,1121500773102297223),(1137,9335097462319832539309),(1138,136904768807096),(1139,2793753),(1140,9187514494832574906515),(1142,287228688618555550912372457492),(1143,1049447026616762533),(1144,1040455223679312073),(1145,136904768299161),(1146,11437512780696078565407),(1149,93998336303003415255498774),(1150,1121531562716209305),(1151,35062058772539289297477652),(1152,15101239324),(1154,828750302635262087),(1155,2292130184724220264900957787332628),(1157,1022571721747150195846537592854),(1159,1121531563320598712),(1160,136905372786872),(1162,9076811512392852299974),(1163,1108009218089869510),(1164,118210789040275),(1168,1121522215726686392),(1170,131957435981998),(1172,8781695141208258961583),(1175,1085491220154278048),(1176,1013428127618302111),(1177,1085491219684516000),(1178,1139548160853319868),(1179,959382182505652377),(1182,131951059410985),(1183,9076816013242291151026),(1185,8523251547150365401238),(1190,8892375604550803497161),(1191,9076870068535266418886),(1192,1966201),(1193,16913399929),(1195,16712007895),(1196,136904768676024),(1197,125356406153333),(1198,68915560935102388437680260),(1199,103366958002694580072947734),(1201,12544240880419002884121),(1202,26599504284276740992434184),(1203,3579051193653321211912),(1204,31131979875570177766735876),(1205,8892375604550803300525),(1206,13208332683068297371689),(1210,7674777890300112208007),(1211,99135643833552435346219033),(1212,16711606453),(1213,37480832969667857997201457),(1214,13429788193594314162225),(1218,1121531563320582328),(1220,1121526065091354820),(1221,107598678076773038438522948),(1222,812120101089506725772310945817),(1223,108312969494662),(1225,2109588490735310581555671108583432),(1229,12544308437712955416644),(1230,2031713),(1231,1026937826452086931),(1232,812120101569158100485777981445),(1233,122060219670551),(1234,132505782591689),(1237,8412674679794329354372),(1239,1139543212245352635),(1240,10367538578423382589448),(1241,609133602644441514852582883474),(1243,2941239),(1244,981901830849675412),(1245,217896187293743957622208512008),(1246,16712130662),(1248,812122821762932697843544301585),(1249,8892393620598513279152),(1251,1085491220154228896),(1253,136905708314825),(1254,84628054238689389493559318),(1255,10330613578821393367060),(1257,1387155418031472669),(1258,70126147096801536703266948),(1259,7416419872881677353108),(1260,1031441426750709908),(1261,8560329699926145007752),(1262,2353026940507877404979661744947236),(1263,1013431975841890449),(1264,1966304),(1265,1121513418358456468),(1266,1108003719927685270),(1267,1121518367436087446),(1268,117112082899092),(1269,16711999717),(1270,1108007568553951367),(1272,11363757332347545362452),(1273,8560329692229227577479),(1275,9187523500931043066009),(1277,1031441426146336915),(1279,10330573013989154013204),(1282,136905372655817),(1285,8560320691627848442054),(1286,8892362086054467592393),(1289,1108007568822427798),(1290,1062977070777917636),(1291,8892375602350102446216),(1293,1121531563320352952),(1294,10920940888539705516040),(1295,74356870835014338048475289),(1296,8377402724799867251619418779992086),(1297,16711606425),(1298,136904768413849),(1299,136905707937945),(1300,16711614569),(1301,7416419872882147139734),(1303,138555109081201),(1304,138555110064248),(1307,72241878047169870420320452),(1308,93091568209844249846685716),(1309,71335183677961894102401192),(1312,999917328065290393),(1313,881448370657337264749968695332),(1314,1031442526463664276),(1315,136903627546777),(1318,15436030071),(1319,8560320698774741164228),(1322,136905372655785),(1325,84628054382816122173046792),(1328,257522055762161382530610438152),(1329,89464347790445215167488017),(1330,7933059319581075726472),(1332,31131795439656287464644612),(1334,1112492474403037348),(1337,11363649245956354228265),(1342,14647106637931078631428),(1348,16980385820),(1357,11363649242107258052628),(1358,138548666638360),(1360,8892371098750475092164),(1364,11806195463339580317713),(1366,74357498236005667501957255),(1371,1139542662220480540)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753257,get4 s2753257 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753257 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3ae0a983130ee1 0x11c418b831d1019 0x128c016877101b2 0x4fc07287b301d6) (w 0x22c22685cb0bbe 0x5c000851b0b02 0x34c0aa88ec81cb 0xd8c00240eb8806)) (q (w 0x1dc4050802904ce 0x49c072878501d6 0x10743f6874f0f3e 0x113404585cb0002) (w 0x1fca002c019002e 0xeba014c7ed0a0e 0x1401440e582da 0xd5a002c0170002))) (q (q (w 0x124c1a483a507f2 0x137c0c980190906 0x140c20e84cd0512 0x155c04580170002) (w 0x57c0a740eb800a 0x26bc16983d30266 0x4f40a3857f07aa 0xfcc43f858f0486)) (q (w 0x155c3e283f90736 0x1dc406988ec81eb 0x21dc3ab80a102ae 0xfcc2c7824b0486) (w 0x100c3c287c507f2 0x3d42ab844d0b96 0x3ac00c87f30a22 0x4281808b000a)))) (q (q (q (w 0x3d600c8127002e 0x2843c184d70ee1 0x163c1218877092e 0x1f143d983f907e6) (w 0x3d43f985110aae 0x22c00280eb0032 0x1e7c00b80010a06 0x2461458090800b)) (q (w 0x4ac3ab816111d9 0x6dc3a787710196 0x42e5840302ce 0x22c1568017089a) (w 0xa4156807b000a 0x5c00080050516 0xa40b380910116 0x1404580170002))) (q (q (w 0x146c28387bc80f7 0x1eec28887e68123 0x56c3c140918122 0x1ecc06c849711da) (w 0x5c22685cb0806 0x4e43b8807b0032 0xd8c05040eb8032 0x120c249874f074a)) (q (w 0x6404580170002 0x39400f40a181d6 0x284048401f8572 0x10bc03d80eb003e) (w 0x22c00b8001083a 0xe9200fc019000a 0x124c2dc8935046e 0x7c0c882510906))))) (q (q (q (q (w 0x254404580050032 0x17ec3fe4005802e 0x12e403b814c802f 0x7e11381f68033) (w 0xe9203bc5d71471 0x5ec0c3407b8686 0x9aa045c24f0302 0x29ca048c1cf1106)) (q (w 0xbd41ed40a1849e 0x3ae22987fc81cb 0x1144075863301c9 0xa7418c885081cb) (w 0x6a434e88550d06 0x209c3c740f58992 0x101a082c77101f7 0xba4539412790da))) (q (q (w 0x93c28580f50f06 0x1fcc3d987ed093a 0x17b408281c302c6 0x115446785430bf6) (w 0x1f1407580e504ca 0x28544ec40e588a2 0x3d62ab833d0a72 0x416301859f0261)) (q (w 0x1a408282bd0261 0x1b43cf4069823a 0x4162cf860280db 0x1b43c982bd04d2) (w 0x39407580690ee2 0x42a034c45508a2 0x36412781a90622 0x1dc04f81fc80db)))) (q (q (q (w 0x1a9c42a86830e32 0x200204fc24f0d4a 0x215440480730b36 0x13c088865b0cb2) (w 0x1b2039c15d012a 0x1dd2036c09502ba 0x4403b40e585d2 0x1d438986870c96)) (q (w 0x175c285818103da 0x17ea008c1a9049e 0xc5c53940eb8a86 0x93c355864b05ba) (w 0x8844be8850823b 0x15cc393872d0d8a 0x13fc4b68217075a 0x474389871d035e))) (q (q (w 0x142c0c081a9049e 0x1ecc30b812b8022 0x1fb2098c99d1446 0xbd43f98131081a) (w 0x4c63c78581133a 0x4ac3f681631309 0xa2c16089110fe6 0x1e3c2c0899d0c2e)) (q (w 0x8d44c9412b8262 0x604174809500e6 0xd5421e80d70a16 0x1e0a039c04f02ca) (w 0x1ce03980d7893a 0x6bc03a832712f5 0x1b343438807039e 0x129c252898d0da6)))))) (q (q (q (q (q (w 0xd540278073097e 0x1a430b87710f8a 0x142c0c085d70b02 0x1ce4ce85ed01d6) (w 0x1cc099c21b0fd9 0x4ac3d985ed0f1e 0x442039c131133a 0xba404a812b8872)) (q (w 0x4f617a87f28263 0x1ce3cf899d00e6 0x273a09fc8570705 0x93c17480950d46) (w 0x1dc406c80d7029b 0x175c1e186a10f66 0x1a44ce80730fda 0x273c2cd85ae829f))) (q (q (w 0x35c06c8095029a 0xbc075414d86aa 0x5343e2402f867a 0x53c2ab802f0ee2) (w 0x1a8403487b30a8a 0x4f44ce80730786 0xc12039c79f133a 0x53645982990b52)) (q (w 0x1ce25e807313c1 0x1dc4082c2bd0209 0x10dc25f813e829f 0x54e06c8355009e) (w 0x55e08789b11375 0x57e11185ad0299 0x1d5c1fd8395069e 0x150c0ab803f0092)))) (q (q (q (w 0x3642f381530f8a 0x155c01741538352 0x142c28a87ed0f8a 0x267403481530a06) (w 0x4f424e878302ba 0x25e4039402f933a 0x1e3c4ce802f0f66 0x27844ce8073029e)) (q (w 0xd64039402f897a 0x1f94467899d005e 0x6a4386402f891e 0x1ce243849880d3) (w 0x1d7a0a7c0950471 0x57a0a9c45b08ae 0x5760d4815781b2 0x57e0d4835502ad))) (q (q (w 0x102c2b68409111d 0x20c063416392be 0x47438e806882cf 0x56c0c0813080d3) (w 0x5762f1815c823b 0x1f320c3c0eb13c1 0x57a017c005005e 0x3020afc4590bce)) (q (w 0x14540af40c18d32 0x1a1c0d481fa8313 0x69e0268a1c8327 0x1c0a0d8c0db14f9) (w 0x97c386868d043a 0x7ae05e800c8393 0xe420f6c0d91399 0x1ada0fdc541067a))))) (q (q (q (q (w 0x14443e242058a82 0xdc1c642138fe6 0x199c3b84217872e 0x11e02389a08437) (w 0x463f980110fd9 0x11fa10ec0f31075 0x147c19486bf0b5a 0x1d342fb42218302)) (q (w 0x8962ba894e8447 0x164a113c88d0845 0x7c41d083f10afe 0x1fac36e87c2846b) (w 0x217211bc7e30f96 0x224a11cc17f0656 0x564111423b8b66 0xd8421f40498092))) (q (q (w 0x97e194898a84a3 0x20a2128c4b504a1 0x16fc2804267896a 0xe9214ec5ef087e) (w 0x12d44ef42a58792 0xb4e2338672859b 0x53a171c4670bed 0x149c27b414f85e6)) (q (w 0x3a2172c5e9099a 0x170c21f40e985e2 0x149c27142f18b6e 0x257c23981c88607) (w 0x201c404886d0b7a 0x4fc32d8659077e 0x132422c843d021e 0x257a0e4c3550a12)))) (q (q (q (w 0x196442a88091036 0x116404a89ff0cb6 0x8842d482fa860b 0xc4629e895685f7) (w 0xdfa144c5570511 0xd2a189c3c106a6 0x144c2fb431593d2 0xbee04e82fa862f)) (q (w 0x93c34b828d0d39 0xbee23282fa851b 0x1b6a18cc0cb0211 0x196c0bd81a510aa) (w 0xc9e2f5843e863b 0x296a195c0ed10d5 0x21b40b14331809e 0x27b20b1c5e31012))) (q (q (w 0xbc51843358962 0xd0e52788928677 0x321a5c0bd0859 0x110c4f680e71102) (w 0x21d21a9c5bf0b66 0x20dc42a89d30146 0xd662a183c486af 0x1a044ec820b0789)) (q (w 0x180c2da85ed0582 0xf441ac86170bf6 0x12341f783a506ca 0x27ac3f9435b8902) (w 0xb6c1c1874706aa 0x1f142258521009a 0x222410080b485b7 0x6a43d940b5857e))))))) (q (q (q (q (q (q (w 0x27ac0e68a230fe6 0xd0436987ed0d0e 0x24f4290804d05b6 0x1f143ab832b0fb2) (w 0xfbc3e683eb0792 0xecc2428491074a 0x1e3c3fc84c507b2 0x12541d240b5816a)) (q (w 0x2d605a84b30972 0x80625c83b30749 0x24c27785a510c9 0x19fc33e874b10da) (w 0x1fcc1aa81a9039a 0xbcc53087ed13d6 0x13424787ff0ba6 0x1f142908757127a))) (q (q (w 0xb6e2f387f907de 0xd061f583f50749 0x8043ec80ed13cd 0x288c3cf87b305b6) (w 0x70c05a8783020a 0x20d420f40b58682 0x8062ea8837100e 0x17fa16dc315126d)) (q (w 0x152416d83158b6a 0x4140c8818f11e6 0x1e7c3e68667057a 0x152418a89aa820b) (w 0xb6e15d86030576 0x11c0b1858911a1 0x1c2c388890b116a 0x1ffc2e7854f09aa)))) (q (q (q (w 0x116406c87f90776 0x1f643d9854506aa 0x14ac2ff86030f8a 0x9c5148825109a) (w 0xb6c059827f001a 0x5e40fc87f30992 0x6443f6818f0576 0x4143b8879f0f9a)) (q (w 0x17a42ff40278ffa 0x58e0ad8900808f 0x1f9413fc02f06f9 0xc561af81ce85b7) (w 0x17ea112c36d0449 0x103c0ca842d11de 0x1e3c3ec8275011e 0xd8e01f839486bf))) (q (q (w 0x3ac3f9815f0f89 0x57e2fd850305ea 0x7c4103820f0799 0x9f413f835e840f) (w 0x1f343cf81050ee2 0x1fcc4de890e86bf 0xe0c0c4882a8707 0x189c3ff43838ff2)) (q (w 0x1e3c3fe8383005e 0xe4642687d88707 0xe441c189790f65 0x414013835f0ee2) (w 0x27721afc7fd0f3e 0x173c2a783838992 0x6244158291047e 0x1f644de87b30352))))) (q (q (q (q (w 0x140c42685ff12f2 0xe0a1cdc48f0ffe 0x116418a43838352 0xe6c3c74315809e) (w 0xb26164842c8737 0x57c18a823f0ff1 0xb2420787d901b2 0x57e281817906f6)) (q (w 0x1ffc2e7854f0705 0x1fcc3fc848f047e 0x1f14148882f0a86 0x9f42fc87b302be) (w 0x5e4281839b0562 0xd8a0afc1630f1e 0x1fb42e788d307de 0x1ffc191848106b6))) (q (q (w 0x26f4247842d13b2 0x1ecc2fd878f0b6a 0x180c0bc82b104fa 0x1eca18ac77102be) (w 0x17b44de83638312 0xe0e4ac86010fb2 0xe6e13a81891379 0xe0c15887b30bf6)) (q (w 0x1f940af83150f8a 0x1dc4013878f06be 0x1f343fe879f020a 0xbcc0608272804f) (w 0x174c2488783012a 0x1f6422c848f0ffe 0x5e42fd82c9081e 0x1e3c1cd824f06f6)))) (q (q (q (w 0x72c2e984748183 0x1fcc24781a90ffe 0x234010819d0a4e 0xe6c2fd80c10a06) (w 0x13c1328179049e 0x8fc04840c18f1e 0x14dc3ff87f905d6 0x17b42fd848f0a06)) (q (w 0x5e40468021033a 0x4c2082c78f04ca 0x12443c1813182b6 0xb2420787d908b2) (w 0x1ecc2f681050bf6 0x5e41bd804f0182 0xcf40ce40c18f1e 0xd641ad838d045e))) (q (q (w 0x123c3ff848107de 0x9943b880c10f8a 0x1b622a806c8183 0x1eca082c0c1030d) (w 0x17b413a89bd00da 0x1e3c3c181050bb6 0x1b606087e50ee2 0x1b4082c49d06f9)) (q (w 0x1e0a036c0c10fca 0x5e40988105820a 0x1f14235878f009e 0x3043f2877100da) (w 0xcf44ea406d8ffa 0x57e29b82068183 0x278a0c3c55909bd 0x2762139c0bd004a)))))) (q (q (q (q (q (w 0x1f1414880c18182 0x8fc4424315899e 0xbac0d487f9112a 0x1ecc28185370ba6) (w 0x1fcc51186030f3a 0x6643cd820f041a 0x9940bc8273033a 0x35c3ff42738f1e)) (q (w 0x17ea06bc2eb05d2 0x187c2d885bb0592 0x174c18a87ff06f6 0x5e41358895011a) (w 0x83c10680d7033a 0xc3a18ac2650332 0x57c3fc830f847e 0x6a418a869d0d06))) (q (q (w 0x1e3c0bc89eb0fe6 0x1ecc1328199033a 0x5320afc273056e 0x5362f381a906aa) (w 0x10b4207827f0fb1 0x57e0af80bd004a 0x57c0cec48f0fc9 0x13141f480b484e7)) (q (w 0x123424083a50972 0x191c37e878502da 0x174c17588950d2e 0x5e412782730ffe) (w 0x2d60af87e50f1e 0xb743f982f50789 0x1e1434b87490c8e 0xbac207883d112a)))) (q (q (q (w 0x1ffc3ec82750ba6 0xc941458273016a 0x1e3c036815f0fca 0xd42036c7fd02f2) (w 0xafc13480b5891e 0x57c1e189e082bf 0x257a0afc06d0ffa 0x215440482710b36)) (q (w 0x1164085865b0cb2 0x81c28287f884e3 0x1fb40cf84c90d7e 0x9940bc8323067a) (w 0x1f6406c8270833f 0x15240eb87c5109a 0x81e12781790bf6 0x81c3f985350bf5))) (q (q (w 0x58c3f242078ee2 0x9a41e2416382ca 0x21343ec802f0ffe 0x285c012819e84d3) (w 0x1f943ff87c5078a 0xbc2f489bd08b2 0x93c10381ed04fe 0x7544ab87b30fb2)) (q (w 0x198413481d7056a 0x254174826b0d3e 0x963b8816302f2 0x1f6413f84910fc9) (w 0x1e0c13481d712ae 0x3f40064025804a 0x12ec1d240fd81ee 0x1b401287fc82c7))))) (q (q (q (q (w 0x963e6802702be 0x1f344ce819d1095 0x1ffa012c0250bea 0xe40de40278c46) (w 0x17bc1b689148073 0x13c237822280db 0x67626486be82bf 0x67e04a82f304d5)) (q (w 0x1aba0ebc3c70ae5 0x14dc30141ed8826 0x6760c0819c840f 0x284a111c5d90845) (w 0x133418142698962 0x9ce1b38aa084e3 0x117c3e286b50ff9 0x1604415430388ba))) (q (q (w 0xc542288390862b 0xd2e19f834a86b3 0x8740df8261001a 0x7aa0dfc40f0202) (w 0x6fc03289d714ca 0x406207810101e6 0xec40bb83e702c5 0xda401e80b9054e)) (q (w 0x1cdc0068a2b13ae 0xf60328a650a8e 0x1c19f89db0381 0x78c0f3824b007a) (w 0xf6080854700ca 0x58e1c784791349 0xc8c19e819d0fd9 0xda4127844102c6)))) (q (q (q (w 0x48c006808d0436 0x1fcc08087b314ca 0x1f3420787371076 0x1cac46941638ee2) (w 0x1e7c4ad87ed0302 0x34056880513f6 0x2ec0b1803f00ae 0xd2c39b883b0fe6)) (q (w 0x4043d9803d0f1e 0x1dc43e287d9081e 0x1ff4236846908a6 0x12f43e6802506b2) (w 0x28143ec403d8606 0x117c22487c50ffa 0x11b400b40bb88ba 0xe9423c83530ee2))) (q (q (w 0x1adc2d98185141a 0x2ec3e680250a72 0x1f6422980168203 0x14e435b85b30202) (w 0x5e05d80250f9a 0x13240d781a910dd 0x281416141018a16 0x99413f87d9007a)) (q (w 0x1ff20b1c1c30516 0x9fc3ec846d140a 0x1dc415b899c82ef 0xf40b187b302ee) (w 0xf415f899c82c7 0x1ff20bbc1630f1e 0x5dc3b8846d12ae 0x1f640b1878f0a8e)))))))) (q (q (q (q (q (q (q (w 0x11b43b8416384fe 0x5de15d82b90ffa 0x23c3b882bd1339 0x58c3cf81770f1e) (w 0x5e01e801704fe 0x29cc080832d0519 0x255a080c5e5049e 0xdcc00641638a6e)) (q (w 0x26ac08080ad0fe6 0x11141a781630fda 0xadc3d987c50e6e 0x1e7c06b82bf0f1e) (w 0x2b63e6840f057a 0x1fb4539828d0279 0x3c05e842d068e 0x1e7c12780d7015a))) (q (q (w 0xafc15e87b30f1e 0x1dc42078275056e 0x11a423587d90ffa 0x1f3400b87c508a2) (w 0xb92007c03d0176 0x5e26689bd09e6 0x1ffa01ec30d1025 0x2ee3f280ad891e)) (q (w 0xe8c25040bd8f9a 0x14f450540d78742 0x4f61f6857e8203 0x22f2063c007018d) (w 0x132428a84ef0da2 0x6761208a6282ef 0xa0d7c5ef0449 0x103c21f41bf8ab2)))) (q (q (q (w 0x17446541c18bd6 0x6be29281ae83c7 0x7ae02c836503f5 0x31a066c23d0199) (w 0x8c42be40c78016 0xb44104801e83f7 0x4e0098332803f 0x8262f8836b1559)) (q (w 0xa0c14f81fb09f1 0x87612c85f10112 0x96414182a10c85 0x24a411882aa844b) (w 0x872118c5f10372 0xb441d28375129a 0x17c438282ab07a2 0x16ec0058259099a))) (q (q (w 0x21c04284170826 0xa7c141421d8832 0xe92120c25905a2 0xd2412bc56704ae) (w 0x9ec27184e10772 0x17c4044894305f2 0x16ec0f98009099a 0x106404384170826)) (q (w 0x90410e84f88113 0x13342f880850112 0xe944a68374810b 0xaac1e8892501f2) (w 0x184c005870509f2 0x96404285c505ae 0x2260fa85f1099a 0x138c27083b904ad))))) (q (q (q (q (w 0x20c4a1827d05ce 0xb5c04482250166 0xb6430882d50c26 0x17c40f980850b8a) (w 0x28c2042c259099a 0x156c46f808992a6 0x65447184e10422 0x21426681b903ee)) (q (w 0x13842ad81fa83e7 0xaac15481f704fa 0x21412c80830462 0x7cc27c870507a2) (w 0xa1a0fdc5f1099a 0x8460ca84e10422 0x185428e860f0749 0x3e404383750b8a))) (q (q (w 0x7ec10881f70462 0x7cc38284f907a2 0x13342f8800b010a 0x106c49f400b84b2) (w 0x156c1d1828703ee 0xbf4270837505ce 0x137a042c007032e 0x8c42be855704b6)) (q (w 0x1c1427c803b06e2 0x9642f882090376 0x21e005800d099a 0x24a42bd83750e09) (w 0xb9c14382ff0372 0x21c003819705fa 0x7da043c259099a 0x844143856705f2)))) (q (q (q (w 0x138c27082e7068a 0x340cb82fd010a 0x13e427b89290376 0x2c12c84cd0be2) (w 0xb9c104800c810b 0x65410884e30046 0x6560058259099a 0xb5c2e2847b0835)) (q (w 0x6ec382803b0556 0x2c12c84cd0be2 0x6540fb800b001a 0x171423d83a483e7) (w 0xa1c2b382d50aea 0x138c27082e7068a 0x7dc0f9819705fa 0x21412c84cd0be2))) (q (q (w 0xdd2043c195010e 0x1c1401d800d05fa 0x21c0dc857b0462 0x2140058259099a) (w 0x1ec0c383a4810b 0xaac16b85c50822 0x96427a83750076 0x1334129896b03ee)) (q (w 0x1ee2ba85f1010a 0x92043c5a30019 0x13f40dd8087083a 0x214266800b00f6) (w 0x65c043407b8be2 0x13e40dd8087801a 0x17c4042800b099a 0x7ce0cb800c830f)))))) (q (q (q (q (q (w 0x1c1401d82311249 0x96426680870376 0xee0c380850016 0x1ec10482fd0019) (w 0x2c26681870076 0x133400580868077 0x17c41b98aac80f7 0xbe42ba8566810b)) (q (w 0xd1414384e1074a 0x13340068023131e 0x8c0f984e28047 0x6e40ca81f71116) (w 0x9642f884fd09ee 0xec042807b0016 0x186c2b34023899a 0x7dc2e281b9042a))) (q (q (w 0xa1c1d2888b082a 0x138c27082e7068a 0x17c40ca800d032e 0x21403d800b04b2) (w 0x8c1b68367099a 0x1054455400b8076 0x54c23787b68047 0x1ee19d87d48077)) (q (w 0x149429389510ff9 0x1224063400b8016 0xe5a042c411085a 0x18e4144415387e2) (w 0x5a001c5570006 0x12341d240178a4e 0x23ec14941878902 0x65620180d9089e)))) (q (q (q (w 0x6200bc4e9002d 0x105419a401982de 0x6e62ee8316832f 0xb8a0ddc5d504bd) (w 0x175452141f38b96 0x3a62e980e883f7 0x7f2104c4650661 0xca410041fd849e)) (q (w 0x52e11e814a8403 0x55a108c5e5073d 0x172c16941578bc6 0x53628a814c842b) (w 0x8e20c9c50b0325 0x36412640a5814a 0x89631287b0843b 0x82a118c323083d))) (q (q (w 0xfa41eb423990f2 0x23c419c83a48483 0x214a0d7c273035e 0x17da126c5eb0576) (w 0x7e2129c5cb08c6 0xecc49841f98576 0x15a40f8857e84af 0x76c10580a707a6)) (q (w 0xfe417a87350202 0x1a7a053c545091a 0xecc26240d581aa 0x96e2d484268203) (w 0x97e1c683b70d09 0x215403b809903f9 0x1a9c38c86830d4a 0x8220fec29900ef))))) (q (q (q (q (w 0x826201895f1022 0x88437485ab11b1 0x119404e818105f6 0x98631687e28443) (w 0xca4139c15b12c9 0x16a445c4283809e 0x15bc0d284ec850f 0x4fe1f0813e834b)) (q (w 0x1ada144c3d10415 0x762df89d5003a 0x7f2146c5e90489 0xdc50b41fd8352) (w 0xa7e1fc887d118a 0x7f612785e503f9 0xf5a150c3650719 0x1312153c361096a))) (q (q (w 0x9a41c242ab88f2 0x3e62f980f91232 0x1f3a134c01b0019 0x98c01142b9805e) (w 0x98e31487b08047 0x26a161c53501dd 0x1eb431487b1091e 0x5cc16681e485a3)) (q (w 0x1a4424b80e4859b 0x1d4c02681cf0cfe 0x26c0c08483059a 0x13a429982cf1182) (w 0x8fc16887a30a32 0x1e243d686290f62 0x1ea408387910586 0xd7204dc0ef13d6)))) (q (q (q (w 0x1b3c21289770b52 0x196c32f8837100e 0x1dd40e2815b0222 0x13c2ea8519092e) (w 0x1e243d4875d08ca 0x1e7c04787a704c6 0x1e84460875d0442 0xe2072c7a90f12)) (q (w 0x12d403684410b7e 0xb0c072403986da 0xb443d189eb0f5a 0x26e41787a50136) (w 0xc6a072c2650581 0xb443d1809b000a 0x291c3cf409b8f5a 0x26e04d8046838b))) (q (q (w 0x1f343f682210f89 0x1dc43cf878f039f 0x288c16189eb12f2 0x1ffc247882f0136) (w 0x123c3e442638c52 0x20bc3b587bf0442 0xd443cf87e91446 0xac402342218f1a)) (q (w 0xb0c4f582630442 0xa1c0fd40478136 0x219c34e870f08ba 0x23c3cf409b8d3e) (w 0x11e02389e083f7 0x1c3c34f825b115d 0xbcc051871b04d6 0x173c3e342218302))))))) (q (q (q (q (q (q (w 0xbd402342638ba2 0x15d41b684fa808f 0x1ffc29683c484d7 0x3be07787d9000a) (w 0x1d1c0df8565002d 0xbac53941bf8646 0x14b401c81fe850f 0x1c3c3f281350ff2)) (q (w 0xa2c2f4869d0136 0xa1c0778329008e 0xca40c082210f06 0x176412787c50a3e) (w 0xe607180470386 0xac1d280090045 0x7d42bd8a3b0ac2 0x462004c4cd03e2))) (q (q (w 0x24942be81bd0742 0x5c0048003099a 0x11c14585e90a4e 0x1a7a004c0ef083a) (w 0x2044e986bf04b6 0x18cc3f284970f06 0x147c0c082f50ff2 0x1ffc00487ed0e8e)) (q (w 0x9943e281c30072 0x262ec8047049e 0x2600482c30f1d 0x8e19189890e8d) (w 0x1e0a015c2f506a1 0x119408381370506 0xac4f587ed092e 0x243cf81f90f1e)))) (q (q (q (w 0xa343b8402b8f8a 0xae004879f0056 0x243cf8a4701dd 0xbdc067837c8073) (w 0x5c20e89e10aee 0x10bc01c8771011e 0x1f94004879f01de 0x20743cf40478056)) (q (w 0x1e3c29a85e90012 0x149c14d4047808e 0x6fc44581f68103 0x239413b89e10aee) (w 0xc8c0118271041e 0x2043c7804f12ce 0x17a42668527002e 0x1f14004879f01de))) (q (q (w 0xac3f280470f06 0x207200bc0390ee2 0x5c047878f0a6a 0xac3f280390ee2) (w 0x10bc2f480090f3e 0x2782004c82f01de 0xf143ff8017891e 0x24015c7cd0047)) (q (w 0xb6c3ec400985ea 0x11e122879e8073 0x8ba040c03509f5 0x14c1ff408f87de) (w 0x14e1c683930766 0x26e45c88e7021d 0x38e230846b0f69 0x3be085869913e1))))) (q (q (q (q (w 0x143ff85d90739 0xaec3cf410b889e 0x9bc1cc8770821f 0x1f6208cc24f0b42) (w 0xa5c0858785096e 0x179408c8831049e 0x1f6208cc0090fe6 0x17ec2f58135805e)) (q (w 0x6f61a887c50a92 0x123c1a684c3053d 0x244ab85fb0b66 0x1dc20dfc6b50a8a) (w 0x21241e187b30232 0x21043cf82eb0ba6 0x1f340de81bf0ffe 0x7c42b489c28233))) (q (q (w 0x82c43b81f58452 0x285a0fcc3f90d0a 0xfe42cb823903b6 0x76c0fa857e83b7) (w 0xf3c24680590dba 0x4644ab80a7118a 0x151400486b5037e 0x1dc2053c7c5037a)) (q (w 0x1e7a08cc7c5104e 0x1f1408c810b1082 0x6fe2418350837b 0x152450b839707de) (w 0xe1c48b41db8f8a 0x6fc43d41f587de 0x7d41ca8361140a 0x1f620dfc5490bd6)))) (q (q (q (w 0x1f340df81bd837a 0xe920dfc1db0f8a 0x1cd4240848f0512 0xcf405a854907f2) (w 0x1f140ed81bf066e 0x4244058296816b 0x3f404e824f0f0a 0x105c221879f0196)) (q (w 0x1fcc2f285eb049a 0xfc05381bd0012 0x58402f8059001a 0x46405a80630eae) (w 0x2cc39041bd8f8a 0x279c3ec41bf8576 0x2b20edc0cb01b2 0x42432d885513e2))) (q (q (w 0x1e0c174809503b6 0x940df879f0922 0x340b081bd0f9a 0x17c03180590eae) (w 0x46405380b5007e 0x29e3e281a30f8a 0xc3a056c15b01c1 0x1c06040b58352)) (q (w 0x16d40f188fd0702 0xcf429e8009085a 0x17ac48b40e193f6 0x17ac20782508233) (w 0x6f61b083ca8347 0x1e7a061c0c30f3d 0x3740a641bf84ba 0x62e0c5879e81bb)))))) (q (q (q (q (q (w 0x1e7a0edc2bd0f3d 0xa143cf41f58502 0x886158879e83ff 0x1e7a05fc0bf0f3d) (w 0x2cc3cf40ab8156 0x316062879e8167 0x1e7a117c27d0f3d 0xab43cf418f831e)) (q (w 0x916157879e8473 0x1e7a126c2590f3d 0xbe43cf425984f2 0x6460c8879e84b7) (w 0x1e7a0ccc2650331 0xc043cf425d84f6 0x9de448879e84e3 0x1e7a13cc9370f3d))) (q (q (w 0x8ac3cf427b85fe 0x9f64cf879e8457 0x1e7a140c8050f3d 0x23843cf42839032) (w 0xa1e13289d4850b 0x1e7a144c9f70f3d 0x994064428d8d02 0xa5e536879e8193)) (q (w 0x1e7a14dc8430f3d 0x208c3cf42ad85da 0xac617e879e855f 0x59a15dc9790f3d) (w 0x25743cf416784ca 0x7b60f6879e857b 0x212043c0870f3d 0x994063408584ca)))) (q (q (q (w 0x2e005879e818f 0x30200ec2650039 0x32448240c184ca 0x996093867c8193) (w 0xa3404385bf13b1 0x7b41c68397006e 0x21e31387f4806f 0x53a146c62b0ff5)) (q (w 0x1cd43c1803f01aa 0x7f426281510f1e 0x35404a878281ab 0x8943f687ff0ee2) (w 0x5d426240d58ffa 0x12d407b873500c6 0x39c248838507ca 0x123424083a5088e))) (q (q (w 0x3dc162828081ef 0x12d406580e701aa 0x3e41c281a307ca 0x111c0418a450922) (w 0x123c2468481074a 0x12041d2806d0fe6 0x68c044840f091a 0x1234240848f074a)) (q (w 0xe3c44382688107 0x68c04440d58856 0x1234240848f074a 0x103c03687f28113) (w 0x7f416282bc80db 0x3de3d987ed0f1e 0x1cd407b8a9d0ed9 0x40c003803301aa))))) (q (q (q (q (w 0x28141fc8083091e 0x111c0658089141a 0x17cc2db8361096a 0x1b6036840f04a2) (w 0x103c06a88170019 0x1b441f80d586c2 0x12d404483f90106 0x1b41b780d480db)) (q (w 0x2241fc8083096a 0x124c1c2406d830e 0x143ff40838906 0x110408b81fe8113) (w 0x16dc0ff40d585e2 0x215441b822681ef 0x14e426f40f98bb2 0x6620a7c3390ab2))) (q (q (w 0x137c2168021041e 0x862d985b5051e 0x26941cb41a38bf6 0x3dc02342258a72) (w 0x16d4164422783b6 0xfe43e74251844e 0xee3b1803b08da 0x1ea134c0b913b1)) (q (w 0xe5c29e853912a2 0x103c4fd81e3067a 0x78e1d984a080f7 0xa06208807b07de) (w 0x6344d283b50acd 0x16fc19e82051072 0x1f820c6c07b0822 0x3844d287fb010e)))) (q (q (q (w 0x1ec1f782810172 0x21e0c6840f0822 0x98431186210fbd 0xe941f383ef0173) (w 0x21c03d84110766 0x1ec207813480f7 0xfbc4ba83a480f7 0x15c19e8481091a)) (q (w 0x1ec1a589fb001a 0x38629489f2810f 0xe3c039847903c5 0x3c41b481bd0882) (w 0xbc05c418d80ae 0x34043818d0fb2 0x1ec134834b13f6 0xa343f040b9867a))) (q (q (w 0x1cc11d89cb037b 0xcf404383890792 0x28ba0f1c3b30172 0x35a102c7f500e6) (w 0xe4c29e8205005e 0x2e43ec805703c6 0x27ec0068087031a 0xcf403d82690696)) (q (w 0x14f41b28204810f 0x2e40438397071e 0xcf44fd800d00ae 0xe5a043c07b0696) (w 0x209c0d140b99196 0x21c29c807b04f2 0xe9424381bd067a 0x2e41f383f90766))))))))) (q (q (q (q (q (q (q (q (w 0x27ec03d834b0a72 0x8da0c6c087067a 0xdec26786310c4a 0xecc1d28487083a) (w 0x27ec1a580b907ce 0x15c043853900f6 0xd2c006818d067a 0x4aa02bc9fb00f6)) (q (w 0x1d94179815908b6 0x1f3c3f187790eaa 0x20940de81790c62 0x14e402b86b703aa) (w 0x1ee1fd83f9007e 0xfe43f280eb0519 0x2e6318812e810f 0x110403d85b3010e))) (q (q (w 0x23400d806702ce 0x104423c848713b2 0xfe41fd83e7074a 0xcf41c9838d0766) (w 0x1ca033c53900ae 0x123c15c407b941a 0x2762043c6311096 0xcf402f801b003a)) (q (w 0x21c03687e48037 0x255c0de401d8c62 0x7403d806d0a72 0x7600e87fc80bf) (w 0xdec053802101d5 0x35a010c539067a 0xe2c1e8802110e2 0x74004838106f2)))) (q (q (q (w 0x14e419e806700be 0x53c36e84a0803b 0x3d406085bf00b2 0x1c063808513b2) (w 0x14e402b833d003a 0x341f381ea800f 0xcf420983a5050e 0xf9c150401d8a72)) (q (w 0x2c40064021874a 0x1224010801d13b2 0xcf429c80070936 0x7400d8224803b) (w 0x14e419e80070912 0x84158800c800f 0x126c4ec84890b7e 0x1c0f685390186))) (q (q (w 0x7b4006401b867a 0x85a00ec33d000e 0xa0a010c02107e2 0x7202cc2b10b7e) (w 0x1c02c833d0042 0x188c3b7401d8a72 0x116c01d40218eca 0x17ec05c81bc8077)) (q (w 0x7424384810b66 0x221c1c9405f8a72 0x204070406786d2 0x171c024407b86d6) (w 0x1de43aa878b0086 0x8401d80270fc6 0x176c03381bd00f6 0x8bc2c685c50d6a))))) (q (q (q (q (w 0x1adc26f819104b2 0x11f410b83fb00be 0x344ec808d08f2 0x742408411090e) (w 0x1c0f6801b00b2 0x1e29c8057067a 0x87a00dc0d901dd 0x65c1bb401d813a)) (q (w 0x88a010c5eb0232 0x9e05189d30b5a 0x8600483a30041 0x100c22780970439) (w 0x120c13381e48077 0x1264d184f08087 0x6ea002c0050fb1 0x143e640578a12))) (q (q (w 0x264022812a800b 0x33c12e80b680b3 0x19e0f3878e80bf 0x7fa03dc1910f1d) (w 0xe3a040c0ab037e 0x3c407380d5131e 0x21e4db865c810b 0x1e3a000c5130001)) (q (w 0x39c474405580aa 0x243e940978012 0x26614585e50f5e 0x1e3a051c57f0b1d) (w 0x29543c740a78a8e 0x2662f380988157 0x692058c3e5054d 0x17641ab40b98a1e)))) (q (q (q (w 0x31e2f381948183 0x72070c4590411 0x1764052401d88ca 0x22e0bf808a814b) (w 0x52073c2bf0f1d 0x15143c740158896 0x3be123878e81d7 0x1e3a078c18b0f1d)) (q (w 0x15243c740f58a7e 0x4ae29d878e8233 0x1e3a097c5410f1d 0xad43c741598a62) (w 0x62e125878e82cf 0x1e3a0c6c1d10f1d 0x74c3c741918486 0x18e031878e832b))) (q (q (w 0x1e3a032c0650f1d 0x63c3c7405b80b6 0x65e11c878e831f 0x1e3a0d1c1b30f1d) (w 0x7643c741a5836e 0x6d60da878e8367 0x1e3a087c10f0f1d 0x7743c741b783be)) (q (w 0x6f60f0878e8377 0x6620cdc1c30335 0x70c2a541998386 0x3960e180e483a3) (w 0x137c271820f0331 0x39c07586028387 0x70e29b81c283a7 0x7da0eac0d90029)))))) (q (q (q (q (q (w 0x27c2077c0ef0322 0x29c1ca41d985d6 0x841d2406580ca 0x4060808933138e) (w 0x48443980a90019 0x2a639880f3024a 0x1ffa020c0410399 0x10c432e4121826a)) (q (w 0x178c323886d0532 0xc1c04541258352 0x28409286968117 0x49628584c9049e) (w 0x7a40d6808b0169 0x1a743238683052a 0x6a412785e50d2e 0x77606c81fc8117))) (q (q (w 0x662043c08705b9 0x14e40a94199846a 0x94430141538672 0x77e0ed8047017e) (w 0x131c270854d0c31 0x1a94043874b0b4a 0x2254257803102f2 0x17440d481d901d2)) (q (w 0xc604482eb049e 0x6b445881d70125 0x22c323880910da 0x32045c24f0d2e) (w 0x15402d81b30102 0x16e07585fc80ab 0x116022817f0121 0x15c0a083130405)))) (q (q (q (w 0x3c403340578992 0xd60d1803503ee 0xc526821304a5 0xb7c2bc80f90e76) (w 0x166407789af04b6 0x118c24b810d07d2 0x155c3e6806b0f8a 0x5d2033c9510256)) (q (w 0x111c047806501fa 0x6442bf8877092e 0x10c24188710316 0x19c1fc81af07e6) (w 0xbc3ec806b0256 0x8f4136406592a2 0x91450f4067809a 0x1ecc0d085f3049a))) (q (q (w 0x13411e8067039a 0x148c03583fd0eae 0x4e40ad815e809b 0x12d4013804d0ee2) (w 0x20dc24b810d0f06 0x1d0c39d86870c96 0x1f643f98a4d0372 0x118c03585cb005e)) (q (w 0x1f3400187c50a46 0x5d2001c06512a2 0x23c07e873700fa 0x21dc24b8447072a) (w 0x120c43882290afe 0x6bc29c83f30086 0x1f64035800307f2 0x15a001c951005e))))) (q (q (q (q (w 0x201c43688b51336 0x1cec39c8741106e 0x2341a780d4804f 0xeac210817906fe) (w 0x20dc10080c1116a 0x94c39d8741004e 0x185c49984630b96 0x1e0c52687f30c5e)) (q (w 0x1f6408684b5092e 0x258a013c06b005e 0x9c3b881f310d2 0x293403584970f06) (w 0x1f143a787470fda 0x1ecc39d8218804f 0x6940c6864503ea 0x153430e85c1032a))) (q (q (w 0x163c27b859704d6 0x1361b685ef02b2 0xcac14e822d00f1 0xdb412083fd06de) (w 0x13c1394057896a 0x13402b8771026e 0x4343c1856507d2 0x9c24984970906)) (q (w 0x1f143a3874f08c6 0x1fb401787d900d6 0x1d241088084804f 0x290408981150f66) (w 0x852016c37b005a 0x29c0168771026e 0x130c22386850196 0x124c24b810d0106)))) (q (q (q (w 0x18bc3f98a4d0052 0x10c0a883f90fda 0x25443e68003004e 0xa6035802f0fb2) (w 0xa4297836704bd 0x1f34001802707f2 0xbc3ec806b12a2 0xe425806b091e)) (q (w 0x61a013c035036d 0x12e41d240299266 0x12041f7402d8902 0x6ea01ac4c5005f) (w 0x1fb200fc2a3003e 0x1363e287f30566 0x17f202bc1810401 0xadc054406582ce))) (q (q (w 0x1ae07a85fa80cf 0x39c42640798bd6 0x156403f80a280fb 0x1c60b483f700e2) (w 0xc7203fc6290fdd 0x241c09881110356 0xba42ec8465009e 0x236c4e04081847e)) (q (w 0x29a40e64085803a 0x61402e8198811b 0x1f9a02ec53902a6 0x1fca047c50d0a2e) (w 0xd0426240918012 0x1e143ab84b702de 0x11943a38405010a 0x17943f287cd0042))))))) (q (q (q (q (q (q (w 0x2443d98009011e 0x17fa042c01700f2 0x1dc42f5808502ce 0x47a042c7fd119e) (w 0x10843bf86e90c96 0x1fa43d68329092e 0x27423280f502ce 0x1f7c3e485fb0bfe)) (q (w 0x21400b85eb0ed6 0x1f141a888cf0ffa 0x2a240ad8080810b 0x243f987cd013a) (w 0x3e442240818ffa 0x23e04e82e902b6 0x2043e48465156e 0x21401189e1009e))) (q (q (w 0x8e3e2877106a2 0x1f6011807d0ff9 0xcac49882570549 0x47c544408182da) (w 0x1e1447a86a510aa 0x1ff401080230102 0x1f342f2807d0352 0xc943ff87f3091e)) (q (w 0x1ff400489e10c52 0x255a011c7f90046 0x1f601187fd0232 0x22a435882c704c9) (w 0x1dc0d485e50aa2 0x1fcc3fc87ed0022 0x394490824f0ee2 0x110203bc0090516)))) (q (q (q (w 0x20625b80ff0106 0x4ec2a8812912d1 0x1c3c32488a900ea 0x1a7434f83090d06) (w 0xba454d80450d36 0x1e140a884970f06 0x18a43ff80810086 0x27418887ed0302)) (q (w 0x8fc03687cd0bb2 0x1fe43f287b30a1e 0x1dc46787710fe6 0x1f401187fd0012) (w 0x1ff41888022808b 0x19f4170812680eb 0x1fb42a888a90d62 0xc9412780110352))) (q (q (w 0x1d404880fb0012 0x1fe43fe8023008a 0x279c33083188023 0x47408240238d3e) (w 0x1f1400787ed009e 0x1ff400880ab02c6 0x440558163039e 0x8c0cf40458ffa)) (q (w 0x12443c184c3012a 0x123c0c081510ffe 0x1f943f6804f0052 0x4405581630f8a) (w 0x58c0e780450ffa 0x8e3fe80110156 0x1dc2022c9e51371 0x1ff40088a050046))))) (q (q (q (q (w 0x2794039837c8047 0x1ce07685eb081e 0x15c38987170325 0x1ecc3f685d9009a) (w 0x1fcc3e287cd001e 0x74c00485030a6e 0x17ac513895700e6 0x6a404f88f4801f)) (q (w 0x1e143f687830bca 0x288c29b87f30f66 0xdf4004849d12ae 0x84202bc00f03a6) (w 0x1ecc3c287ed0e92 0x140c29b87f30f9a 0x74c00489571446 0x112007c057001e))) (q (q (w 0xa42ff81170236 0x1f9420785eb0042 0x324398800c8043 0x5cc07982b700ce) (w 0x69c0c987570f66 0x1c2c0c0868710da 0x58c02687ed0e26 0x1f343f285150bb2)) (q (w 0x74c01087f30f8a 0x281404b8009001e 0x3e3fe80110046 0x482008c17f00b1) (w 0x8e1e28021801e 0x1f92022c24f01b9 0x6243e2404d8c56 0x9d44e540578fe6)))) (q (q (q (w 0x1f62033c7d100b3 0x1c41d24073801e 0x1a0c046826e80e3 0x196c32f817b10aa) (w 0x8f400e814b0022 0x1454232809d02c2 0x17b40324011809e 0x19616d8072803b)) (q (w 0x240203ac4550fc9 0x3ac2fd89bd060a 0x1cc06c87fd0046 0x240203bc0650f9a) (w 0xb401a407d812a 0x6c47f81510f0a 0x1cc3e2848d00fa 0x843e682eb0ba6))) (q (q (w 0x21da00dc06500ee 0xd61ca81bd0322 0x18c08484910159 0xa640d08035007e) (w 0x1a5c34f86470cc2 0x1234105807d03b2 0x943e286b707f2 0x8c07585fb0b66)) (q (w 0x1943fe80090866 0x6c22c80d9049e 0x1f34010861700e6 0x8c075801d0f66) (w 0x42c3d9401b8ffa 0x3ac00e801b00e6 0xe9200dc7fd0046 0x1234240802d125e)))))) (q (q (q (q (q (w 0xb604887fc803b 0xd600d807306c6 0x243de89bd1435 0x1ff4011803501ca) (w 0x1fb201fc1070036 0x1eca031c7c5000e 0xd4039806303ba 0xfe01f801b0046)) (q (w 0x1ad43d0810b0f69 0x1ff401a80e5007e 0x6c03981070046 0x1bc09e8590806b) (w 0xfe0f882490ab6 0x8a032c27f00e5 0x1ff401a85ed0266 0x1f3448087e480df))) (q (q (w 0x194027806f023a 0x64038406f8036 0x1d5c01f8485028e 0x1e14008853702d6) (w 0x240e787e50f06 0xdec01a80230ffa 0x22431582eb083a 0x1cc07080d30196)) (q (w 0x23c01685d90036 0x12b400d804f00de 0x1ff401180350bda 0x4422c84ac8023) (w 0x1ff403980350bda 0x28943d940118046 0x74c3b840198ee2 0x6e3fe80110046)))) (q (q (q (w 0x1ff407282070ecd 0x7201ac0110046 0xd43c2801d82da 0xa2c0168069008a) (w 0xd6011800f0fb2 0xc9401fc0110ee1 0x6c3fe8035008b 0xf201ac0650fca)) (q (w 0x39435a406f9062 0x1ff401180110ebe 0x18e031802280e3 0x18c050806f0f09) (w 0x2ec038801d05d6 0x1f943ec80230036 0xa2c01a800f00ca 0x1d7c1f1875c80df))) (q (q (w 0x1e842a1801880e3 0xd403780711446 0x1f3401187fd0022 0x14dc04580308023) (w 0x8c3fe851506aa 0x1ca406f80db0c7e 0x93c052814d0362 0x1f64008801b0806)) (q (w 0x6601687ed001e 0x6c00c80690059 0x1ff4022800f0fb2 0x4402680888033) (w 0x1f12018c00f0fb2 0x22dc3c240198032 0x125425183a5038e 0x1e0c0b889c70556))))) (q (q (q (q (w 0x4420187b30752 0xadc1fc800f0fb2 0x8c01880190d6a 0x97a008c7fd007e) (w 0xaac14f83a500ba 0x3c028816d138e 0xfe43fe85430012 0x169430c40198046)) (q (w 0x153435280870e96 0x14dc270803d061a 0x1fb401287850b66 0x4941aa85150266) (w 0x1f6400d8011005a 0x1f3400e82eb0ba6 0x1943f2803f0042 0x1ecc3fe8023001e))) (q (q (w 0x763fe803f1446 0x1f32010c0650179 0x1f64016812500c6 0x74007801b0022) (w 0x288c3d9802105d6 0x2aa200ec03f0ffa 0x1842cb87570466 0x21f41d2839507a6)) (q (w 0x1acc0b889c70556 0xc3447f86470af2 0x1e142d981c3007a 0x6402e89cb0dee) (w 0x1f143f6829107f2 0x6c004802d024a 0x112c2ec841d007e 0x11243f2808905d6)))) (q (q (q (w 0x3c3ec8011003a 0x1ad200cc0230ffa 0x643e287b3056e 0x1ff401f801d0896) (w 0x4400787d90046 0x62c0db400f8006 0x712008c1a10eae 0xc3fe4019801e)) (q (w 0x6c0b180168037 0x18ac00bc1210ffe 0x6fc05981fe803b 0x11c3b84021801e) (w 0x6a011c5eb001e 0x5c1e2802d82c6 0x43c07a86028063 0x1f6201ac00f0036))) (q (q (w 0xbc01b40318062 0x3c00d833d0a7a 0x1dc40128288805f 0x3c00d841d0a6e) (w 0xbc0ef801a807b 0x743f2831f001e 0x15a01ec03d002e 0xd400d8009000e)) (q (w 0x14a003c031007a 0x30c00680d7069e 0x143c4ec828302ba 0xd0c03a87df0b7e) (w 0x14f401b802f03da 0x6c00b8617067a 0x191c510402f801e 0x740178142806f)))))))) (q (q (q (q (q (q (w 0xf40c48007002e 0x1c03f80350062 0x1ecc00d8009002e 0x17b41108984800f) (w 0xf1400780070036 0xabc3b04007802e 0x255c3ec4017801e 0x14f400b8089003b)) (q (w 0x1e5405b4017800e 0x5c3ff80070f92 0x7143b84017801e 0x3c00b80890fb2) (w 0x1200bc62b133a 0xbe00387cb0622 0x2674017808900b1 0xc600387cc805f))) (q (q (w 0xc404480790fb1 0x139c09b80ae807b 0x33c2ab805f04e2 0x14dc08380070ffe) (w 0xf43e2804f001e 0xc400380e302ca 0x18ac4ce8017005e 0x1f6200bc6330ff2)) (q (w 0x3c0fa402f8112 0xfe00781fe807b 0x312022c00f0165 0x3c126404d801e) (w 0x14e007825a80a3 0x9ea02cc00f04ed 0x3c13e405d801e 0x18600781ee80bf)))) (q (q (q (w 0xa12031c00f0505 0x3c1444065801e 0x1be007829680d3 0xa6a038c00f0455) (w 0x3c1564073801e 0x1de007821a80eb 0xaea03ec00f03f5 0x3c005407f801e)) (q (w 0x11e00780468017 0x76a040c00f0441 0x3c05f4085801e 0x2260078226810f) (w 0x43a045c00f01ed 0x3c03d408d801e 0x23e007818e80f7 0x152048c00f032d))) (q (q (w 0x3c0134055801e 0x1f6400c801a801f 0x1ff40428206804f 0xa3a049c7710006) (w 0x1fe204ac06f05de 0x5c3f240938126 0x25e04686b4802f 0x23403ac07500d5)) (q (w 0x276095807b000e 0x1ff204bc0970ff9 0x8c204bc097013a 0xd3c352838d106e) (w 0x100c06c80c70526 0xe9204ec5d1089e 0x1e140b58485116e 0xec3c1809d061a))))) (q (q (q (q (w 0x26f42e8814f0352 0x272c03387cd0b66 0x133c29c83f90ffa 0x19e04b8121000e) (w 0x1ff400480570fb1 0xb4001809700ce 0x1ecc3fc80170126 0x19e046884c805b)) (q (w 0x1264368049006d 0x23403585b30129 0x1403a812f00f6 0x6c07a808d00f2) (w 0xb42c0800700f6 0x1ae188801a800b 0xd4203ac0230035 0xb42c08079892e))) (q (q (w 0x11944834017802e 0x1e0c0ad806b0f8a 0x6a411f8017026e 0xb400387cd0fe6) (w 0x41c00d80050012 0x18a4017400580ea 0x1409a831a802f 0x2132002c7b3005a)) (q (w 0xb6002801b0102 0x2c3f980010ff9 0x1c3e68035000a 0x1fe2000c02d0fb2) (w 0x1404085ed130a 0xb401880170002 0x114026800c8003 0x134047803e800b)))) (q (q (q (w 0xaa40da8004800f 0x21403986008017 0x834031819a805b 0x1804034802d0b6a) (w 0x150c0008087010a 0xc60328004805b 0x2e028800b00e1 0x60c0e580130281)) (q (w 0x10a434786c30c7e 0xd6075832e8027 0x584025813f0391 0x7a01fc3550a12) (w 0x8401e800d0066 0x1a2006c09100a2 0x6a00fc41d004a 0x1dc2010c77103a6))) (q (q (w 0x1dc0914027804e 0x1fe404680170ee2 0x84013842f0036 0x1dc04580468067) (w 0x1dc400d808d004a 0x5407d87c4807b 0x1fcc01980cb007a 0x1dc43f6801b0012)) (q (w 0x1f3200ac001004e 0x5402a801f002e 0x843fc8027085e 0x5600d808d0ee2) (w 0x1740298191001d 0x16c045806f000a 0x123c4f0808d01d6 0xc52002c01b0ffe)))))) (q (q (q (q (q (w 0x42007c01b011a 0xd5422c8157007e 0x1f6406c800f0a12 0x1fcc04680eb12b2) (w 0x1ecc3f6801b0012 0x1f340128005002a 0x9400283c50002 0x19c01740058f9a)) (q (w 0x46002800f8036 0x1fe200bc0010fd9 0x1f14046801f8d6a 0x46008801b0c52) (w 0x1fcc42681d50fb1 0x1ecc00b808d0012 0x6c00a80050022 0x1640068030800b))) (q (q (w 0x1f34012800b000e 0x142f68051011a 0xd400d40078036 0x3c0034005800a) (w 0x1600287f90c52 0x1f143fc802d0035 0x1e3e680050ee2 0x1c005c27f00f9)) (q (w 0x1ff2006c001000a 0x3e3d9800307c6 0xc2c11980410025 0xa64149859904aa) (w 0x5f42a6855303d2 0x1c2c0a084d30d56 0xdc191871d0cfa 0x173c2b58a3709fe)))) (q (q (q (w 0x123c24687ff0416 0x1fcc28584c90352 0xc3fe80090a86 0x1c3d9809901b2) (w 0x1f643fc83f90fda 0x1f1400687e500da 0x7a003c001000a 0x1c00187fd0102)) (q (w 0x1ff2003c7cd0f8a 0x1dc403b80030112 0x1f94005800d804a 0x26ca005c001000a) (w 0x4620781070986 0x7043ab834f0199 0xa400884b702de 0x1fcc02b805f0fb2))) (q (q (w 0xc3fe80090736 0x1fb4027837b0f66 0x1ff2008c001000a 0x1f34008800300fe) (w 0x1fe4006800b000e 0x1e0e8801c8007 0xe00185810055 0x1f4011400b883a)) (q (w 0x4002842f001b 0x1004065809a8023 0x404193844102a2 0x14001804f08ca) (w 0x1e140aa86ac8027 0x5dc1a78013096e 0x13c3d985e50352 0x1d1c3b8807f08ca))))) (q (q (q (w 0x1f9450280190f8a 0x243f987ed0022 0x460008003000a 0x6c217800d0fc9) (w 0x1e2006c001000a 0x1b8c08140138022 0x56000800b02ea 0x6742b580490cf9)) (q (w 0x5bc0a487570162 0x11041938417002a 0xfbc041810d0926 0xf143ff84830086) (w 0x1fe43f6850b0026 0x3400c87710022 0x1fcc3d981a90bca 0x4002801b0012))) (q (q (w 0xb2c03040138f8a 0x514190817d025a 0x1acc05a80b912da 0x191c34187190cd6) (w 0xe9c1e286a70d52 0x1d2406881550e2a 0x12d42588785074a 0x1fb426484a3096e)) (w 0x6a42f287f9047e 0x5600080050f66 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,229),(1,84),(2,40),(3,75264487744119318753493033),(4,2040039),(5,213),(6,1835223),(7,16174882870),(8,16712081623),(9,122060220579912),(10,72543851216131846398861337),(11,100),(12,16711868569),(13,248),(23,14362312789),(28,1835222),(29,4280036485001132613657),(63,2039991),(66,16711622809),(252,5111763977345340566994031556001993),(305,125358553669749),(482,1966205),(622,3800484190580992712745),(858,136905372541112)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753257 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (w 0x54009837b000d 0x4400487f3085e 0x6c00680190ee2 0x6c03f80050002) (w 0x1f62006c039000f 0x12543c14011800e 0x2140fc87710076 0x185c00486b50a86)) (q (w 0x44003802f04c6 0x2c001800d0036 0x13743e240018002 0xa005c0050006) (w 0x1f12002c00509ba 0x4400b80050002 0x1c1e2802e8003 0x1fcc0018001000b))) (w 0x2a000c01b0012 0x4400b8001001e 0x243f98003000a 0x36))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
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
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h63 h64 h108 h110 h122 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4015 u63 63) u127 127)
  have u81 := (R (R Z4016 u63 63) u127 127)
  have u33 := (R (R Z4101 u63 63) u127 127)
  have u97 := (R (R Z4102 u63 63) u127 127)
  have u53 := (R (R Z4160 u63 63) u127 127)
  have u117 := (R (R Z4161 u63 63) u127 127)
  have good : Claims4 f s2753257 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1082 21),Z2064,(R (R Z3102 u108 108) u122 122)⟩,⟨(R u1 Z408 1),(R Z1336 u122 122),(R u110 Z2356 110),Z3510⟩,⟨Z558,Z1545,Z2646,Z3760⟩,⟨Z898,Z1842,Z2859,Z3959⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1144 21),(R Z2139 u46 46),(R u64 Z3275 64)⟩,⟨Z477,Z1375,(R u110 Z2379 110),Z3570⟩,⟨(R Z614 u108 108),(R u32 (R Z1627 u28 28) 32),Z2666,Z3811⟩,⟨Z936,(R u101 Z1889 101),(R u57 Z2921 57),Z4053⟩⟩,⟨⟨Z149,Z1201,(R Z2218 u108 108),Z3327⟩,⟨Z502,(R Z1441 u96 96),(R Z2457 u46 46),Z3639⟩,⟨Z736,Z1754,Z2689,Z3863⟩,⟨(R Z988 u81 81),(R u37 Z1961 37),(R u121 Z2943 121),Z4111⟩⟩,⟨⟨Z185,(R u121 Z1277 121),Z2236,Z3437⟩,⟨Z533,(R u32 Z1501 32),(R Z2589 u122 122),Z3707⟩,⟨(R u32 Z794 32),Z1796,Z2796,Z3929⟩,⟨Z1038,Z2030,(R u57 Z3003 57),Z4138⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1104 85),(R u57 Z2076 57),(R u57 Z3112 57)⟩,⟨(R u65 Z450 65),(R Z1340 u122 122),(R u110 Z2362 110),Z3517⟩,⟨(R Z586 u28 28),(R u32 Z1556 32),Z2650,Z3774⟩,⟨(R Z908 u17 17),Z1850,(R u64 Z2867 64),Z4018⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1159 85),(R Z2143 u46 46),(R u64 (R u32 Z3279 32) 64)⟩,⟨Z486,Z1391,Z2389,Z3578⟩,⟨Z619,Z1726,Z2676,Z3821⟩,⟨Z945,(R u37 Z1906 37),(R u57 Z2926 57),Z4057⟩⟩,⟨⟨Z158,Z1224,Z2224,Z3337⟩,⟨Z510,(R u21 Z1452 21),(R u57 Z2490 57),Z3647⟩,⟨Z755,(R Z1760 u97 97),Z2693,Z3872⟩,⟨(R Z1011 u28 28),(R u101 Z1985 101),(R u57 Z2948 57),Z4120⟩⟩,⟨⟨Z261,Z1296,Z2240,Z3458⟩,⟨Z543,(R u32 Z1512 32),Z2594,Z3715⟩,⟨Z805,Z1800,(R Z2804 u117 117),Z3933⟩,⟨(R u21 Z1044 21),Z2045,(R u121 Z3027 121),Z4144⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1111 85),(R u121 Z2096 121),(R u121 Z3138 121)⟩,⟨Z466,Z1358,(R u110 Z2368 110),Z3525⟩,⟨(R Z591 u28 28),Z1591,Z2655,Z3782⟩,⟨Z924,Z1867,(R Z2907 u128 128),Z4034⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1170 85),Z2179,(R u64 (R u32 Z3283 32) 64)⟩,⟨Z492,Z1424,Z2409,Z3613⟩,⟨Z645,Z1732,Z2680,Z3830⟩,⟨(R Z962 u17 17),(R u101 Z1932 101),(R u121 Z2935 121),Z4063⟩⟩,⟨⟨Z163,(R u57 Z1242 57),Z2228,Z3375⟩,⟨Z518,(R u85 Z1475 85),Z2557,Z3658⟩,⟨Z777,Z1770,Z2766,Z3896⟩,⟨Z1016,(R u101 Z1996 101),(R u57 Z2952 57),Z4125⟩⟩,⟨⟨Z288,(R Z1312 u28 28),Z2276,Z3489⟩,⟨Z547,Z1518,Z2619,Z3722⟩,⟨Z816,Z1810,(R (R Z2827 u53 53) u63 63),(R (R Z3939 u63 63) u127 127)⟩,⟨(R u85 Z1060 85),Z2049,(R u121 Z3040 121),Z4152⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u21 Z1133 21),(R u121 Z2109 121),(R Z3183 u46 46)⟩,⟨Z473,(R Z1365 u28 28),(R u110 Z2372 110),Z3564⟩,⟨Z599,(R u64 (R u32 Z1615 32) 64),Z2660,Z3789⟩,⟨(R Z930 u81 81),(R u37 Z1873 37),(R Z2911 u128 128),Z4043⟩⟩,⟨⟨(R u65 Z128 65),(R u32 Z1193 32),Z2193,Z3319⟩,⟨Z498,Z1434,Z2417,Z3619⟩,⟨Z677,Z1750,Z2685,Z3858⟩,⟨Z980,(R u101 Z1937 101),(R u121 Z2939 121),Z4105⟩⟩,⟨⟨Z177,(R u121 Z1265 121),Z2232,Z3432⟩,⟨Z522,(R u85 Z1490 85),Z2567,Z3665⟩,⟨Z788,Z1782,Z2791,Z3918⟩,⟨Z1031,Z2011,(R u57 Z2956 57),(R (R Z4132 u63 63) u127 127)⟩⟩,⟨⟨(R Z347 u69 69),Z1322,(R u110 (R u101 Z2304 101) 110),Z3500⟩,⟨Z554,Z1533,Z2642,Z3752⟩,⟨Z883,(R Z1817 u97 97),Z2842,Z3952⟩,⟨(R u21 Z1077 21),Z2054,Z3087,(R (R Z4164 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1083 21),(R u57 Z2067 57),(R (R (R Z3104 u108 108) u122 122) u128 128)⟩,⟨(R u65 Z434 65),(R Z1337 u122 122),(R u110 Z2358 110),Z3512⟩,⟨Z559,Z1546,Z2647,Z3761⟩,⟨Z899,Z1843,(R u64 Z2861 64),(R (R Z3960 u63 63) u127 127)⟩⟩,⟨⟨(R u65 Z70 65),Z1154,(R Z2140 u46 46),(R u64 Z3276 64)⟩,⟨Z478,Z1384,Z2382,Z3572⟩,⟨(R Z615 u108 108),Z1712,Z2667,Z3813⟩,⟨Z941,(R u101 Z1895 101),(R u57 Z2922 57),Z4054⟩⟩,⟨⟨Z151,Z1215,(R Z2219 u108 108),Z3328⟩,⟨Z504,(R Z1442 u96 96),(R u110 Z2465 110),Z3641⟩,⟨Z741,Z1755,Z2690,Z3864⟩,⟨Z989,(R u37 Z1969 37),(R u121 Z2944 121),Z4112⟩⟩,⟨⟨Z186,(R Z1282 u81 81),Z2237,Z3439⟩,⟨Z539,(R u32 Z1503 32),(R Z2591 u122 122),Z3708⟩,⟨Z795,Z1797,Z2797,Z3930⟩,⟨Z1039,Z2034,(R u57 Z3013 57),Z4139⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1106 85),(R u57 Z2080 57),(R u57 Z3124 57)⟩,⟨Z455,Z1341,(R u110 Z2365 110),Z3521⟩,⟨(R Z588 u28 28),(R u32 Z1558 32),Z2651,Z3775⟩,⟨Z920,Z1851,(R u64 Z2873 64),Z4025⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1166 85),(R u110 Z2161 110),(R u64 (R u32 Z3280 32) 64)⟩,⟨Z488,Z1393,Z2395,Z3579⟩,⟨Z621,Z1727,Z2677,Z3823⟩,⟨Z946,(R u37 Z1908 37),(R u57 Z2927 57),Z4058⟩⟩,⟨⟨Z159,Z1227,Z2225,Z3339⟩,⟨Z512,(R u21 Z1455 21),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3651⟩,⟨Z773,(R Z1761 u97 97),Z2696,Z3874⟩,⟨(R Z1013 u28 28),(R u101 Z1986 101),(R u57 Z2949 57),Z4122⟩⟩,⟨⟨(R Z270 u5 5),(R Z1309 u28 28),Z2241,Z3465⟩,⟨Z544,(R u32 Z1513 32),Z2615,Z3716⟩,⟨Z807,Z1801,Z2806,Z3936⟩,⟨(R u21 Z1046 21),Z2046,(R u121 Z3028 121),Z4146⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1129,(R u121 Z2100 121),(R u121 Z3150 121)⟩,⟨Z469,(R Z1362 u28 28),(R u110 Z2369 110),Z3528⟩,⟨Z592,Z1596,Z2656,Z3783⟩,⟨Z925,(R Z1868 u108 108),Z2908,Z4038⟩⟩,⟨⟨(R u65 Z116 65),Z1182,Z2188,(R u64 (R u32 Z3284 32) 64)⟩,⟨Z495,Z1428,Z2412,Z3614⟩,⟨Z656,(R Z1734 u33 33),Z2681,Z3833⟩,⟨Z968,(R u110 (R u101 Z1933 101) 110),(R u121 Z2936 121),(R (R Z4064 u63 63) u127 127)⟩⟩,⟨⟨Z174,(R u57 Z1245 57),Z2229,Z3399⟩,⟨Z519,(R u85 Z1481 85),Z2562,Z3660⟩,⟨(R u32 Z780 32),Z1771,Z2770,Z3902⟩,⟨Z1020,(R u101 Z1998 101),(R u57 Z2953 57),Z4126⟩⟩,⟨⟨Z308,Z1313,(R u37 Z2287 37),Z3491⟩,⟨Z548,Z1519,Z2630,Z3724⟩,⟨Z821,Z1811,(R (R Z2830 u53 53) u63 63),Z3944⟩,⟨(R u85 Z1062 85),Z2051,(R u121 Z3041 121),(R (R Z4153 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u21 Z1141 21),(R Z2112 u97 97),Z3193⟩,⟨Z474,(R Z1366 u28 28),(R u110 Z2373 110),Z3566⟩,⟨Z603,(R u64 (R u32 Z1621 32) 64),Z2661,Z3791⟩,⟨(R Z932 u81 81),(R u37 Z1875 37),(R u57 Z2917 57),Z4046⟩⟩,⟨⟨(R u65 Z129 65),Z1194,Z2194,Z3321⟩,⟨Z499,Z1435,Z2421,Z3620⟩,⟨(R Z694 u46 46),Z1751,Z2686,Z3859⟩,⟨Z982,(R u110 (R u101 Z1939 101) 110),(R u121 Z2940 121),Z4106⟩⟩,⟨⟨Z181,(R u121 Z1268 121),Z2233,Z3433⟩,⟨Z528,(R u85 Z1493 85),Z2580,Z3668⟩,⟨(R u32 Z789 32),Z1785,Z2792,Z3923⟩,⟨Z1032,Z2016,Z2999,Z4133⟩⟩,⟨⟨Z377,Z1325,(R u110 (R u101 Z2307 101) 110),Z3505⟩,⟨Z555,Z1536,Z2643,Z3754⟩,⟨Z894,Z1818,Z2851,Z3953⟩,⟨(R u21 Z1078 21),Z2056,(R (R (R Z3099 u108 108) u122 122) u128 128),Z4165⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1102,(R u57 Z2070 57),Z3105⟩,⟨(R u65 Z441 65),(R Z1338 u122 122),(R u110 Z2359 110),Z3514⟩,⟨Z564,Z1553,Z2648,Z3763⟩,⟨Z903,Z1844,Z2862,(R (R Z3980 u63 63) u127 127)⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1156 85),Z2141,(R u64 (R u32 Z3277 32) 64)⟩,⟨Z479,Z1389,Z2383,Z3574⟩,⟨(R Z616 u108 108),Z1723,Z2674,Z3817⟩,⟨Z943,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u57 Z2923 57),Z4055⟩⟩,⟨⟨Z155,Z1218,(R Z2220 u108 108),Z3331⟩,⟨Z505,(R Z1445 u96 96),(R (R Z2486 u108 108) u128 128),Z3642⟩,⟨Z747,Z1757,Z2691,Z3866⟩,⟨Z990,(R u37 Z1970 37),(R (R u121 Z2945 121) u122 122),(R (R Z4113 u63 63) u127 127)⟩⟩,⟨⟨Z187,Z1288,Z2238,Z3445⟩,⟨Z541,Z1510,(R Z2592 u122 122),Z3712⟩,⟨(R u32 Z796 32),Z1798,(R Z2802 u117 117),Z3931⟩,⟨Z1040,Z2042,(R u57 Z3014 57),(R (R Z4140 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1107 85),(R u57 Z2083 57),(R (R Z3129 u53 53) u63 63)⟩,⟨Z459,Z1353,(R u110 Z2366 110),Z3522⟩,⟨(R Z589 u28 28),(R u32 Z1559 32),Z2653,Z3776⟩,⟨Z922,(R Z1865 u108 108),Z2888,Z4030⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1167 85),(R (R Z2167 u108 108) u122 122),(R u64 Z3281 64)⟩,⟨Z489,Z1422,Z2400,Z3601⟩,⟨Z622,Z1728,Z2678,Z3824⟩,⟨Z954,(R u37 Z1911 37),(R u57 Z2928 57),Z4061⟩⟩,⟨⟨Z160,Z1235,Z2226,Z3341⟩,⟨Z515,(R u21 Z1462 21),(R u121 Z2516 121),Z3653⟩,⟨Z775,(R Z1763 u97 97),Z2753,Z3875⟩,⟨(R Z1014 u28 28),(R u101 Z1987 101),(R u57 Z2950 57),(R (R Z4123 u63 63) u127 127)⟩⟩,⟨⟨(R Z272 u5 5),(R Z1310 u28 28),Z2242,Z3467⟩,⟨Z545,(R u32 Z1514 32),Z2616,Z3718⟩,⟨Z810,Z1808,Z2812,Z3937⟩,⟨(R u21 Z1050 21),Z2047,(R u121 Z3029 121),(R (R Z4147 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u21 Z1130 21),(R u121 Z2102 121),(R (R Z3155 u117 117) u127 127)⟩,⟨Z471,(R Z1363 u28 28),(R u110 Z2370 110),Z3543⟩,⟨Z596,(R (R Z1603 u96 96) u127 127),Z2657,Z3784⟩,⟨Z927,(R Z1869 u108 108),(R Z2909 u128 128),Z4039⟩⟩,⟨⟨(R u65 Z117 65),(R u32 Z1187 32),Z2191,Z3317⟩,⟨Z496,Z1429,Z2413,Z3615⟩,⟨(R Z669 u69 69),(R Z1735 u33 33),Z2682,Z3841⟩,⟨Z970,(R u101 Z1934 101),(R u121 Z2937 121),Z4103⟩⟩,⟨⟨Z175,(R u57 Z1248 57),Z2230,Z3412⟩,⟨Z520,(R u85 Z1482 85),Z2563,Z3661⟩,⟨(R u32 Z783 32),Z1773,(R Z2777 u53 53),Z3909⟩,⟨Z1029,(R u101 Z2000 101),(R u57 Z2954 57),Z4130⟩⟩,⟨⟨Z334,(R Z1314 u28 28),(R u37 Z2296 37),Z3495⟩,⟨Z550,Z1525,Z2639,Z3733⟩,⟨(R Z824 u96 96),(R Z1813 u97 97),Z2838,Z3945⟩,⟨(R u85 Z1066 85),Z2052,Z3052,Z4162⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u21 Z1142 21),Z2117,(R u110 Z3204 110)⟩,⟨Z475,Z1367,(R u110 Z2374 110),Z3568⟩,⟨Z612,(R u64 (R u32 Z1622 32) 64),Z2662,Z3792⟩,⟨(R Z933 u81 81),(R u37 Z1879 37),(R u57 Z2918 57),Z4047⟩⟩,⟨⟨(R u65 Z130 65),(R u32 Z1199 32),Z2195,Z3322⟩,⟨Z500,Z1436,Z2435,Z3632⟩,⟨(R Z695 u46 46),Z1752,Z2687,Z3861⟩,⟨(R Z983 u81 81),(R u37 Z1959 37),(R u121 Z2941 121),Z4107⟩⟩,⟨⟨Z182,(R u121 Z1271 121),Z2234,Z3434⟩,⟨Z531,Z1496,Z2583,Z3670⟩,⟨Z790,(R Z1788 u33 33),Z2793,Z3924⟩,⟨Z1036,Z2022,(R u57 Z3001 57),Z4134⟩⟩,⟨⟨Z396,Z1328,(R u110 (R u101 Z2310 101) 110),Z3508⟩,⟨Z556,Z1543,Z2644,Z3756⟩,⟨Z896,Z1822,(R (R Z2856 u117 117) u127 127),Z3954⟩,⟨(R u21 Z1080 21),Z2057,(R (R Z3100 u122 122) u128 128),(R (R Z4166 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1103 85),(R u57 Z2074 57),(R u57 Z3111 57)⟩,⟨(R u65 Z447 65),(R Z1339 u122 122),(R u110 Z2361 110),Z3515⟩,⟨Z565,(R u32 Z1554 32),Z2649,Z3773⟩,⟨(R Z906 u17 17),Z1845,Z2863,Z4017⟩⟩,⟨⟨Z88,(R u85 Z1157 85),(R Z2142 u46 46),(R u64 Z3278 64)⟩,⟨Z480,Z1390,Z2387,Z3577⟩,⟨(R Z617 u108 108),Z1724,Z2675,Z3820⟩,⟨Z944,Z1905,(R u57 Z2925 57),Z4056⟩⟩,⟨⟨Z156,Z1221,(R Z2221 u108 108),Z3335⟩,⟨Z506,(R u21 Z1449 21),Z2488,Z3645⟩,⟨Z748,Z1758,Z2692,Z3868⟩,⟨Z992,(R u37 Z1972 37),(R u57 Z2947 57),Z4116⟩⟩,⟨⟨Z188,Z1294,Z2239,Z3456⟩,⟨Z542,(R u32 Z1511 32),(R Z2593 u122 122),Z3713⟩,⟨Z804,Z1799,(R Z2803 u117 117),Z3932⟩,⟨Z1041,Z2043,(R u57 Z3015 57),Z4141⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1109 85),(R u121 Z2093 121),(R u121 Z3137 121)⟩,⟨Z463,Z1355,(R u110 Z2367 110),Z3524⟩,⟨(R Z590 u28 28),(R u32 Z1561 32),Z2654,Z3780⟩,⟨Z923,(R Z1866 u108 108),(R Z2906 u128 128),(R (R Z4033 u63 63) u127 127)⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1168 85),Z2170,(R u64 (R u32 Z3282 32) 64)⟩,⟨Z491,Z1423,(R Z2406 u63 63),Z3602⟩,⟨(R Z644 u5 5),Z1729,Z2679,Z3825⟩,⟨Z956,(R u37 Z1912 37),(R u57 Z2929 57),Z4062⟩⟩,⟨⟨Z161,(R u57 Z1239 57),Z2227,Z3351⟩,⟨Z516,(R u21 Z1467 21),Z2541,Z3656⟩,⟨Z776,Z1765,Z2764,Z3881⟩,⟨(R Z1015 u28 28),(R u101 Z1995 101),(R u57 Z2951 57),Z4124⟩⟩,⟨⟨Z287,(R Z1311 u28 28),Z2243,Z3488⟩,⟨Z546,Z1517,Z2618,Z3721⟩,⟨Z812,Z1809,Z2813,Z3938⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2048,(R u121 Z3039 121),Z4150⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u21 Z1131 21),(R u121 Z2106 121),Z3158⟩,⟨Z472,(R Z1364 u28 28),(R u110 Z2371 110),Z3563⟩,⟨Z597,(R u64 (R u32 Z1610 32) 64),Z2659,Z3786⟩,⟨Z929,(R Z1870 u108 108),(R Z2910 u128 128),Z4042⟩⟩,⟨⟨(R u65 Z118 65),Z1188,Z2192,Z3318⟩,⟨Z497,Z1430,Z2415,Z3616⟩,⟨Z671,Z1749,Z2684,Z3854⟩,⟨Z971,(R u110 (R u101 Z1936 101) 110),(R u121 Z2938 121),Z4104⟩⟩,⟨⟨Z176,(R u57 Z1251 57),Z2231,Z3424⟩,⟨Z521,(R u85 Z1488 85),Z2565,Z3663⟩,⟨(R u32 Z785 32),Z1774,Z2790,(R (R Z3917 u63 63) u127 127)⟩,⟨Z1030,Z2009,(R u57 Z2955 57),Z4131⟩⟩,⟨⟨Z335,Z1316,(R Z2299 u46 46),Z3496⟩,⟨Z551,Z1532,Z2641,Z3735⟩,⟨(R Z827 u96 96),(R Z1814 u97 97),Z2839,Z3949⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2053,(R Z3076 u28 28),Z4163⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u21 Z1143 21),(R Z2138 u46 46),(R (R Z3206 u122 122) u128 128)⟩,⟨Z476,Z1372,(R u110 Z2375 110),Z3569⟩,⟨(R Z613 u108 108),(R u64 (R u32 Z1626 32) 64),Z2663,Z3810⟩,⟨(R Z934 u81 81),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u57 Z2920 57),(R (R Z4049 u63 63) u127 127)⟩⟩,⟨⟨Z141,(R u32 Z1200 32),(R Z2217 u108 108),Z3325⟩,⟨Z501,Z1440,(R u64 Z2443 64),Z3635⟩,⟨Z724,Z1753,Z2688,Z3862⟩,⟨(R Z985 u81 81),(R u37 Z1960 37),(R u121 Z2942 121),Z4110⟩⟩,⟨⟨Z183,(R u121 Z1274 121),Z2235,Z3436⟩,⟨Z532,Z1500,(R Z2588 u122 122),Z3696⟩,⟨(R u32 Z791 32),(R Z1791 u33 33),Z2794,Z3928⟩,⟨Z1037,Z2028,(R u57 Z3002 57),Z4137⟩⟩,⟨⟨Z403,Z1331,(R u101 Z2320 101),Z3509⟩,⟨Z557,Z1544,Z2645,Z3759⟩,⟨Z897,Z1839,(R (R Z2858 u117 117) u127 127),Z3957⟩,⟨(R u21 Z1081 21),Z2061,(R (R (R Z3101 u108 108) u122 122) u128 128),(R (R Z4167 u63 63) u127 127)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
