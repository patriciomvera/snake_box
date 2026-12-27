import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2745295 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 10201530392) (lf 286725) (lf 286725)) (lf 125906229436549) (lf 1925325) (lf 110621361578709332567638062)) (node (node (lf 92918464454789) (lf 16107044899) (lf 92918464454789) (lf 92918464454789)) (lf 7315234853) (lf 132505178579145) (lf 2089087)) (node (node (lf 117108525670533) (lf 16107044931) (lf 117108525670533) (lf 117108525670533)) (lf 170428463505430) (lf 123709890928845) (lf 3522869)) (node (node (lf 6241624093) (lf 17047576702) (lf 6241624093) (lf 6241624093)) (lf 1614019) (lf 1612345848116068390) (lf 3342703))) (node (node (node (lf 4630585349) (lf 126454307012636) (lf 4630585349) (lf 4630585349)) (lf 100616656707719) (lf 14832771277) (lf 13577312605488510992464)) (node (node (lf 918828892453707908) (lf 125355600674856) (lf 918828892453707908) (lf 918828892453707908)) (lf 7449468967) (lf 121510330671253) (lf 141304157569248)) (node (node (lf 100615582834835) (lf 13422755912) (lf 100615582834835) (lf 100615582834835)) (lf 101716906541208) (lf 53332690001951) (lf 3227973)) (node (lf 122606218076311) (lf 7822338331541218279556) (lf 62129454227497) (lf 3375485))) (node (node (node (lf 1105927) (lf 123155906297886) (lf 1105927) (lf 1105927)) (lf 10920940892388331913224) (lf 7449862223) (lf 9445818463007429755056)) (node (node (lf 7674638247921714299016) (lf 15772057652) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7583703087) (lf 119311441764553) (lf 3211529)) (node (node (lf 1253401) (lf 15772336214) (lf 1253401) (lf 1253401)) (lf 139100906021045) (lf 122609976598687) (lf 3490125)) (node (lf 794655) (lf 118211393151111) (lf 132506789388489) (lf 100065222246416))) (node (node (node (lf 22541666164741) (lf 1335363) (lf 22541666164741) (lf 22541666164741)) (lf 483373) (lf 53331750395977) (lf 1761463)) (node (node (lf 46732801155093) (lf 138550679928886) (lf 46732801155093) (lf 46732801155093)) (lf 1080961229026328744) (lf 14832853147) (lf 3211559)) (node (node (lf 10404369013426501156891) (lf 15301804132) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 8523341855) (lf 1153045214430691536) (lf 3375457)) (node (lf 1368227) (lf 12101532530700077006856) (lf 139104396091621) (lf 10200834072)))) (node (node (node (node (lf 1204357) (lf 10469269532) (lf 1204357) (lf 1204357)) (lf 1368103) (lf 1794243) (lf 132507192058031)) (node (node (lf 92919001391241) (lf 16912449571) (lf 92919001391241) (lf 92919001391241)) (lf 12685025453) (lf 132505178579089) (lf 210015244501054)) (node (node (lf 7822122132367603810436) (lf 16912449603) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 105015777091735) (lf 123709890863261) (lf 3473719)) (node (node (lf 103914386186381) (lf 16912449656) (lf 103914386186381) (lf 103914386186381)) (lf 55530505183301) (lf 62129454243941) (lf 3482023))) (node (node (node (lf 78582687194285503361908741) (lf 138548935098396) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 127005338427527) (lf 15906480325) (lf 13577312604388730732592)) (node (node (lf 113810124972175) (lf 11275272232) (lf 113810124972175) (lf 113810124972175)) (lf 11879702671) (lf 120960574849172) (lf 3227907)) (node (node (lf 118208171548823) (lf 123159530176596) (lf 118208171548823) (lf 118208171548823)) (lf 12685107355) (lf 69825364418591) (lf 3375433)) (node (lf 855771350710796430) (lf 56630687899719) (lf 66528037642281) (lf 3408255))) (node (node (node (lf 11208302727) (lf 15771877406) (lf 11208302727) (lf 11208302727)) (lf 101716705222821) (lf 14027448463) (lf 991285)) (node (node (lf 1543675923) (lf 139650057355316) (lf 1543675923) (lf 1543675923)) (lf 3288670225) (lf 119311441666201) (lf 3211543)) (node (node (lf 119307280507017) (lf 139652339056726) (lf 119307280507017) (lf 119307280507017)) (lf 139100905971869) (lf 1843297) (lf 3539285)) (node (lf 237585) (lf 7896134315035445444742) (lf 1080992019110461608) (lf 116557896908816))) (node (node (node (lf 40133852274697) (lf 14227767331) (lf 40133852274697) (lf 40133852274697)) (lf 1417379) (lf 53331750363153) (lf 8389500989)) (node (node (lf 99516071190675) (lf 14227767363) (lf 99516071190675) (lf 99516071190675)) (lf 1387141674136010772) (lf 53332555767837) (lf 3375401)) (node (node (lf 120407060603027) (lf 15772467302) (lf 120407060603027) (lf 120407060603027)) (lf 140200551866527) (lf 128108474179749) (lf 3424615)) (node (lf 29139809902597) (lf 128107668971721) (lf 139104396091565) (lf 100065759117336)))) (node (node (node (node (lf 1335431) (lf 100066027552796) (lf 1335431) (lf 1335431)) (lf 56628540153895) (lf 5436448837) (lf 140203773452495)) (node (node (lf 6198790635083801870468) (lf 98967321215016) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11611185293) (lf 132506252353681) (lf 1153061708313116862)) (node (node (lf 47830836387863) (lf 116561655005256) (lf 47830836387863) (lf 47830836387863)) (lf 855785096552431766) (lf 139103053717661) (lf 3326271)) (node (lf 121508719730829) (lf 117111747322053) (lf 66528037642343) (lf 3375481))) (node (node (node (lf 13221568645) (lf 92369580261406) (lf 13221568645) (lf 13221568645)) (lf 8486322024707295297670) (lf 15906480269) (lf 141303419314385)) (node (node (lf 113811198828687) (lf 12080144436) (lf 113811198828687) (lf 113811198828687)) (lf 16040452263) (lf 188022797295686) (lf 3350935)) (node (node (lf 100615985488019) (lf 15772319828) (lf 100615985488019) (lf 100615985488019)) (lf 4094124085) (lf 123710025162959) (lf 3490121)) (node (lf 999903581552427150) (lf 98531217785703672605851654) (lf 108807751488355205487820840) (lf 3539327))) (node (node (node (lf 13355835527) (lf 139648580960286) (lf 13355835527) (lf 13355835527)) (lf 128104984289417) (lf 16040845519) (lf 827477)) (node (node (lf 10403094675) (lf 116560447045686) (lf 10403094675) (lf 10403094675)) (lf 97318524493969) (lf 123709622395033) (lf 3522841)) (node (node (lf 828746454143238280) (lf 15772418144) (lf 828746454143238280) (lf 828746454143238280)) (lf 1135011022429847708) (lf 123710025212113) (lf 3490135)) (node (lf 6509764625) (lf 1646665) (lf 909419) (lf 126453501706256))) (node (node (node (lf 79791760533807327459983364) (lf 15033172003) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1532079) (lf 101553901350691461298487312) (lf 141304224653501)) (node (node (lf 117110136283283) (lf 15033172035) (lf 117110136283283) (lf 117110136283283)) (lf 103366442524836) (lf 105181121517887267174711324) (lf 3522857)) (node (node (lf 837756402579759250) (lf 139653412798566) (lf 837756402579759250) (lf 837756402579759250)) (lf 860289795624386718) (lf 127558718357668) (lf 3178857)) (node (lf 99517413531813) (lf 8560262138234951729288) (lf 9298240007368015970476) (lf 116558433779736)))) (node (node (node (node (lf 873787397950718084) (lf 116558702215196) (lf 873787397950718084) (lf 873787397950718084)) (lf 88859811120685952352403462) (lf 7315497029) (lf 9372026984762366017710)) (node (node (lf 95118293049477) (lf 109962437656616) (lf 95118293049477) (lf 95118293049477)) (lf 15906218125) (lf 6241820741) (lf 141304224686305)) (node (node (lf 47832447049751) (lf 126457259802696) (lf 47832447049751) (lf 47832447049751)) (lf 101716973658265) (lf 1826911) (lf 3440961)) (node (lf 990895282651873420) (lf 125907571875973) (lf 66527500754985) (lf 3506553))) (node (node (node (lf 11074183301) (lf 13087522846) (lf 11074183301) (lf 11074183301)) (lf 10920688686960707141640) (lf 6376005711) (lf 9445818464107210014896)) (node (node (lf 79724190736521) (lf 117659824472116) (lf 79724190736521) (lf 79724190736521)) (lf 8781505959783715618958) (lf 1540282755446259734) (lf 3522821)) (node (node (lf 118208171532423) (lf 139652204838996) (lf 118208171532423) (lf 118208171532423)) (lf 8389107765) (lf 123710025097375) (lf 3244363)) (node (lf 253977) (lf 127008023060679) (lf 128108608659625) (lf 9663963152))) (node (node (node (lf 7305658333200028598407) (lf 12080930868) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8560118005452542083208) (lf 1712209) (lf 2089175)) (node (node (lf 46731190509587) (lf 126456051843126) (lf 46731190509587) (lf 46731190509587)) (lf 132503030833321) (lf 1794139) (lf 3244321)) (node (node (lf 972878684850667656) (lf 139653010145376) (lf 972878684850667656) (lf 972878684850667656)) (lf 4228309039) (lf 1013431976714764496) (lf 3178845)) (node (lf 1335331) (lf 12101532530700077023300) (lf 62129722662989) (lf 138548129792016))) (node (node (node (lf 92919001325703) (lf 15435874339) (lf 92919001325703) (lf 92919001325703)) (lf 1053944579064430754) (lf 132506252353743) (lf 140754468831420)) (node (node (lf 99516071190661) (lf 15435874371) (lf 99516071190661) (lf 99516071190661)) (lf 846777897163456660) (lf 123709890977949) (lf 3326251)) (node (node (lf 1286173) (lf 1925240) (lf 1286173) (lf 1286173)) (lf 175926021685296) (lf 61029942616135) (lf 3211631)) (node (lf 125906229469349) (lf 12175328519692063703106) (lf 62129856897071) (lf 126454038577176))))) (node (node (node (node (node (lf 286727) (lf 138548666662936) (lf 286727) (lf 286727)) (lf 6641602578041397330052) (lf 1695939) (lf 110621361574202983892762670)) (node (node (lf 110510650499205) (lf 16107462768) (lf 110510650499205) (lf 110510650499205)) (lf 7315365933) (lf 114912724066449) (lf 69826438225983)) (node (node (lf 117110136348821) (lf 16107724912) (lf 117110136348821) (lf 117110136348821)) (lf 170427993604118) (lf 139103322218709) (lf 3359031)) (node (node (lf 85837127663780156267462668) (lf 16107110512) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 1630403) (lf 13208364209916567142438) (lf 3375473))) (node (node (node (lf 2483200005) (lf 15771861020) (lf 2483200005) (lf 2483200005)) (lf 127005875314855) (lf 15906513101) (lf 13577312605488510992432)) (node (node (lf 87420906365063) (lf 126455112319016) (lf 87420906365063) (lf 87420906365063)) (lf 7449600047) (lf 120960776315076) (lf 3162371)) (node (node (lf 118207768879251) (lf 138551887888456) (lf 118207768879251) (lf 118207768879251)) (lf 4094124059) (lf 69825498701855) (lf 3342661)) (node (lf 105014032031887) (lf 8412634141899923931268) (lf 66527500738633) (lf 3416479))) (node (node (node (lf 4764917767) (lf 125354929586206) (lf 4764917767) (lf 4764917767)) (lf 101716705222823) (lf 100949364644900102929432590) (lf 1024121)) (node (node (lf 936845489248256140) (lf 131953475846196) (lf 936845489248256140) (lf 936845489248256140)) (lf 3288703017) (lf 119311441764505) (lf 3326217)) (node (node (lf 1677893641) (lf 131955757547606) (lf 1677893641) (lf 1677893641)) (lf 139100906021021) (lf 140202699579551) (lf 3359055)) (node (lf 1946361873) (lf 127007486173319) (lf 132506789388457) (lf 9664225296))) (node (node (node (lf 40133852209157) (lf 1597603) (lf 40133852209157) (lf 40133852209157)) (lf 385059) (lf 62127843418185) (lf 139653413519542)) (node (node (lf 83417800140907063963435012) (lf 139650191573046) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1080961229026328720) (lf 14967070875) (lf 3227943)) (node (node (lf 87421711769747) (lf 138553766936676) (lf 87421711769747) (lf 87421711769747)) (lf 69823216672799) (lf 1876069) (lf 3490145)) (node (lf 1351717) (lf 119310502125765) (lf 132507057823949) (lf 10939990040)))) (node (node (node (node (lf 1335429) (lf 10940022812) (lf 1335429) (lf 1335429)) (lf 30239724216359) (lf 1925339) (lf 140203907735759)) (node (node (lf 110511187435657) (lf 16912769148) (lf 110511187435657) (lf 110511187435657)) (lf 11879686285) (lf 132506252353737) (lf 1720444884026638398)) (node (node (lf 1237015) (lf 16913031292) (lf 1237015) (lf 1237015)) (lf 12416639127) (lf 139103322218653) (lf 3506487)) (node (node (lf 121506572230797) (lf 17046683768) (lf 121506572230797) (lf 121506572230797)) (lf 46734143692805) (lf 66527500755045) (lf 3506545))) (node (node (node (lf 9463472261) (lf 139648446742556) (lf 9463472261) (lf 9463472261)) (lf 6715398561535624495238) (lf 13758931085) (lf 141303419363565)) (node (node (lf 113811198713999) (lf 138549740404776) (lf 113811198713999) (lf 113811198713999)) (lf 16040468655) (lf 990910679573102740) (lf 3252619)) (node (node (lf 100615582834823) (lf 125358553464916) (lf 100615582834823) (lf 100615582834823)) (lf 12819325083) (lf 123710025195735) (lf 3408201)) (node (lf 999886538786652302) (lf 47833655336967) (lf 62129453998121) (lf 3441023))) (node (node (node (lf 13355786375) (lf 131951999451166) (lf 13355786375) (lf 13355786375)) (lf 97318121808009) (lf 14966972615) (lf 1024101)) (node (node (lf 1812127763) (lf 12214362166) (lf 1812127763) (lf 1812127763)) (lf 7583703081) (lf 123709622493385) (lf 3326231)) (node (node (lf 119309428007063) (lf 125359358771296) (lf 119309428007063) (lf 119309428007063)) (lf 139100905906333) (lf 6510338129) (lf 3359063)) (node (lf 6509797393) (lf 8486430125394151096454) (lf 1049465172316979368) (lf 117657408552976))) (node (node (node (lf 40134926016521) (lf 14228414548) (lf 40134926016521) (lf 40134926016521)) (lf 1532077) (lf 62127843385361) (lf 68726792364093)) (node (node (lf 117108257235091) (lf 14228676692) (lf 117108257235091) (lf 117108257235091)) (lf 103916265447589) (lf 105181121531399715726983244) (lf 3424553)) (node (node (lf 102815008776339) (lf 131956831289446) (lf 102815008776339) (lf 102815008776339)) (lf 105015642808479) (lf 130307497435301) (lf 3457383)) (node (lf 55528894308389) (lf 8560262142083443769540) (lf 139104127590605) (lf 10201096216)))) (node (node (node (node (lf 1597575) (lf 10469531676) (lf 1597575) (lf 1597575)) (lf 56627600613383) (lf 6241787981) (lf 140203773452463)) (node (node (lf 86321394720901) (lf 100066832859176) (lf 86321394720901) (lf 86321394720901)) (lf 15906218149) (lf 8855446076609906966728) (lf 141304359002353)) (node (node (lf 47830433718279) (lf 117661166649416) (lf 47830433718279) (lf 47830433718279)) (lf 101717107974313) (lf 139103053652125) (lf 3350935)) (node (lf 846763051944411276) (lf 125907840344261) (lf 62129454243913) (lf 3424633))) (node (node (node (lf 10000375941) (lf 98966650126366) (lf 10000375941) (lf 10000375941)) (lf 1384489) (lf 8707854109071898083468) (lf 141303419314353)) (node (node (lf 927837190414786694) (lf 13087703092) (lf 927837190414786694) (lf 927837190414786694)) (lf 12819226767) (lf 188022797295638) (lf 3449251)) (node (node (lf 118208171532435) (lf 131955623329876) (lf 118208171532435) (lf 118208171532435)) (lf 4094124061) (lf 140202833862871) (lf 3539273)) (node (lf 2080612377) (lf 118211393167559) (lf 108807751456828358694338600) (lf 83572547584016))) (node (node (node (lf 11208417415) (lf 11274616867) (lf 11208417415) (lf 11208417415)) (lf 6789194545579406164104) (lf 14966972559) (lf 827445)) (node (node (lf 84672462880915) (lf 117659958689846) (lf 84672462880915) (lf 84672462880915)) (lf 132503030849705) (lf 1008925627905638600) (lf 3277083)) (node (node (lf 972861642219094152) (lf 131956428636256) (lf 972861642219094152) (lf 972861642219094152)) (lf 1564735) (lf 141302345490649) (lf 3539287)) (node (lf 794649) (lf 40136939708425) (lf 1941739) (lf 15771762704))) (node (node (node (lf 84122371432583) (lf 15033720928) (lf 84122371432583) (lf 84122371432583)) (lf 1925295) (lf 123709085573321) (lf 141304224522429)) (node (node (lf 86321931657349) (lf 15033983072) (lf 86321931657349) (lf 86321931657349)) (lf 103366442524820) (lf 105181121531399715324264476) (lf 3195179)) (node (node (lf 981871590655615122) (lf 16107044971) (lf 981871590655615122) (lf 981871590655615122)) (lf 1144019321196298414) (lf 129757741613220) (lf 3342697)) (node (lf 95119098552453) (lf 8560262142083443769480) (lf 9298226494919463764140) (lf 117657945423896)))) (node (node (node (node (lf 1089541) (lf 117658213859356) (lf 1089541) (lf 1089541)) (lf 100617059377319) (lf 7315628109) (lf 8855513644349823500462)) (node (node (lf 112710479093893) (lf 116559507521576) (lf 112710479093893) (lf 112710479093893)) (lf 8707709976289488437388) (lf 1531274456545656852) (lf 141304291885296)) (node (node (lf 47832446984199) (lf 13422649416) (lf 47832446984199) (lf 47832446984199)) (lf 101717040857256) (lf 53332690034775) (lf 3522881)) (node (lf 990895282651824268) (lf 125908377247941) (lf 57731273269289) (lf 3539321))) (node (node (node (lf 13221666949) (lf 109961766567966) (lf 13221666949) (lf 13221666949)) (lf 10920940892388331929636) (lf 7449747535) (lf 8892402629997261095088)) (node (node (lf 114908697043081) (lf 123157382692916) (lf 114908697043081) (lf 114908697043081)) (lf 1450033) (lf 14967038103) (lf 3547567)) (node (node (lf 118209782210711) (lf 123159664394326) (lf 118209782210711) (lf 118209782210711)) (lf 4094009373) (lf 140202833862815) (lf 3260747)) (node (lf 6509813785) (lf 118210990497927) (lf 132506789404873) (lf 10939924496))) (node (node (node (lf 1122313) (lf 12214255651) (lf 1122313) (lf 1122313)) (lf 8560118009301034123400) (lf 53331750412361) (lf 2089143)) (node (node (lf 29139004497941) (lf 15772074038) (lf 29139004497941) (lf 29139004497941)) (lf 132503030833297) (lf 6376104027) (lf 3326241)) (node (node (lf 972878684850651272) (lf 126459138850916) (lf 972878684850651272) (lf 972878684850651272)) (lf 4228309023) (lf 1153045214564942040) (lf 3277149)) (node (lf 303139) (lf 12101424440460528091144) (lf 62129722662957) (lf 139647641436176))) (node (node (node (lf 110511187370119) (lf 15436374118) (lf 110511187370119) (lf 110511187370119)) (lf 1417261) (lf 123709085573265) (lf 140754468700348)) (node (node (lf 117108257235077) (lf 15436636262) (lf 117108257235077) (lf 117108257235077)) (lf 1499191) (lf 139103053766869) (lf 3375413)) (node (node (lf 4093878299) (lf 16912449643) (lf 4093878299) (lf 4093878299)) (lf 1597507) (lf 61029808136231) (lf 3244399)) (node (lf 125905424130181) (lf 1695949) (lf 69826572574799) (lf 10201423896))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 139648178307096) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8412490009117514285188) (lf 1794255) (lf 140203907735783)) (node (node (lf 92919001325701) (lf 983075) (lf 92919001325701) (lf 92919001325701)) (lf 7315234829) (lf 132506252353741) (lf 210015244632158)) (node (node (lf 117110136283269) (lf 983107) (lf 117110136283269) (lf 117110136283269)) (lf 1396149973036613654) (lf 123709890928797) (lf 3408183)) (node (node (lf 86322065875085) (lf 138554572243056) (lf 86322065875085) (lf 86322065875085)) (lf 1613893) (lf 1071984270166769830) (lf 3441009))) (node (node (node (lf 4630683653) (lf 131951865233436) (lf 4630683653) (lf 4630683653)) (lf 127004935774343) (lf 14027432077) (lf 13577312605488510795824)) (node (node (lf 113809185431687) (lf 15771959336) (lf 113809185431687) (lf 113809185431687)) (lf 11879702695) (lf 120960776315028) (lf 3187075)) (node (node (lf 87421443301511) (lf 139651399532616) (lf 87421443301511) (lf 87421443301511)) (lf 1414164371881811994) (lf 69825364451415) (lf 3162439)) (node (lf 122606218076303) (lf 1630279) (lf 66527500738601) (lf 3359103))) (node (node (node (lf 9597689991) (lf 126454441230366) (lf 9597689991) (lf 9597689991)) (lf 97318121824393) (lf 14027448519) (lf 991333)) (node (node (lf 936845489248256136) (lf 12080578612) (lf 936845489248256136) (lf 936845489248256136)) (lf 62125695672361) (lf 123709622509769) (lf 3490067)) (node (node (lf 1261021641035644936) (lf 14362280022) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 103915996946589) (lf 140202699514015) (lf 3211601)) (node (lf 237593) (lf 127008023044231) (lf 128108474212521) (lf 13087408144))) (node (node (node (lf 40134925950981) (lf 13422362659) (lf 40134925950981) (lf 40134925950981)) (lf 10994736881380318609442) (lf 62128917192781) (lf 25233924200)) (node (node (lf 83418980732527781374738436) (lf 13422362691) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1482805) (lf 122060556427418) (lf 3309863)) (node (node (lf 102815008792731) (lf 139653278580836) (lf 102815008792731) (lf 102815008792731)) (lf 96114251522628260181950494) (lf 59930162274341) (lf 3514795)) (node (lf 29140078370853) (lf 128106595147973) (lf 132507057823917) (lf 92369177608216)))) (node (node (node (node (lf 1597573) (lf 92369446043676) (lf 1597573) (lf 1597573)) (lf 56628003282983) (lf 1053962173398220994) (lf 140203907735727)) (node (node (lf 110512261177481) (lf 17046683683) (lf 110512261177481) (lf 110512261177481)) (lf 15906250925) (lf 123709085524113) (lf 141304358887615)) (node (node (lf 47830433718291) (lf 17046683715) (lf 47830433718291) (lf 47830433718291)) (lf 12819292327) (lf 139103053717709) (lf 3522871)) (node (node (lf 121508719730843) (lf 139654889193596) (lf 121508719730843) (lf 121508719730843)) (lf 55530236715013) (lf 57731273498697) (lf 3539313))) (node (node (node (lf 10000343173) (lf 10603487262) (lf 10000343173) (lf 10000343173)) (lf 8486322024707362447522) (lf 15906611405) (lf 141303419363537)) (node (node (lf 96217938911367) (lf 139649252048936) (lf 96217938911367) (lf 96217938911367)) (lf 12819226791) (lf 1761367) (lf 3293443)) (node (node (lf 118207768879239) (lf 126458065109076) (lf 118207768879239) (lf 118207768879239)) (lf 104466222637210) (lf 140202833862875) (lf 3424585)) (node (lf 999903581552459926) (lf 56630687948871) (lf 66527500509225) (lf 3473791))) (node (node (node (lf 10134610055) (lf 10604183582) (lf 10134610055) (lf 10134610055)) (lf 128104984289445) (lf 16040714439) (lf 1024085)) (node (node (lf 1234000593027235859) (lf 13087719478) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 62125695639569) (lf 123709622493337) (lf 3375385)) (node (node (lf 101715094446217) (lf 126458870415456) (lf 101715094446217) (lf 101715094446217)) (lf 851282596235411612) (lf 1585320401457348688) (lf 3424599)) (node (lf 794653) (lf 8486466154191170060422) (lf 1080992019110232232) (lf 123154966773776))) (node (node (node (lf 40134926082057) (lf 14362001443) (lf 40134926082057) (lf 40134926082057)) (lf 1925293) (lf 62128917192721) (lf 1711436585126035516)) (node (node (lf 99516339626131) (lf 14362001475) (lf 99516339626131) (lf 99516339626131)) (lf 101716973625493) (lf 105180088500219139439820828) (lf 3457321)) (node (node (lf 120407194820755) (lf 15436021862) (lf 120407194820755) (lf 120407194820755)) (lf 140200551833759) (lf 129757943210180) (lf 3506535)) (node (lf 55528088969221) (lf 7969930299079227113608) (lf 139104127590573) (lf 13087473688)))) (node (node (node (node (lf 1335443) (lf 13087506460) (lf 1335443) (lf 1335443)) (lf 56628540137479) (lf 7315529805) (lf 131407143362735)) (node (node (lf 95118293082253) (lf 11274838056) (lf 95118293082253) (lf 95118293082253)) (lf 12684992653) (lf 8855378520966094717072) (lf 141304359002337)) (node (node (lf 47832447000599) (lf 123158724870216) (lf 47832447000599) (lf 47832447000599)) (lf 101717107974297) (lf 8265136760400524181660) (lf 3375425)) (node (lf 990878240020267148) (lf 125908377215173) (lf 62129454243881) (lf 3449251))) (node (node (node (lf 11074117765) (lf 100066161770526) (lf 11074117765) (lf 11074117765)) (lf 57727649128487) (lf 1695823) (lf 132506789224625)) (node (node (lf 1187857) (lf 109963242962996) (lf 1187857) (lf 1187857)) (lf 16040583343) (lf 188022327394326) (lf 3482023)) (node (node (lf 118209782145171) (lf 14228062292) (lf 118209782145171) (lf 118209782145171)) (lf 4094074925) (lf 123710025162911) (lf 3162443)) (node (lf 253981) (lf 127007486189767) (lf 132506789404901) (lf 85771570872336))) (node (node (node (lf 13355901063) (lf 11275624488) (lf 13355901063) (lf 13355901063)) (lf 8560118009301034123428) (lf 16040714383) (lf 696373)) (node (node (lf 1220629) (lf 123157516910646) (lf 1220629) (lf 1220629)) (lf 132503030849681) (lf 977398781112287384) (lf 3293467)) (node (node (lf 972878684850667668) (lf 15033368672) (lf 972878684850667668) (lf 972878684850667668)) (lf 4228341815) (lf 141302345441489) (lf 3391835)) (node (lf 794641) (lf 44535120453641) (lf 1958123) (lf 131951059927056))) (node (node (node (lf 92918464454791) (lf 15301640227) (lf 92918464454791) (lf 92918464454791)) (lf 1532067) (lf 132505178595529) (lf 139104127525053)) (node (node (lf 99516339658901) (lf 15301640259) (lf 99516339658901) (lf 99516339658901)) (lf 101167217803412) (lf 123709890978005) (lf 3244331)) (node (node (lf 981886983818403986) (lf 16108052592) (lf 981886983818403986) (lf 981886983818403986)) (lf 516145) (lf 1062977070777794724) (lf 3195245)) (node (lf 125905692598437) (lf 8560262142083443753096) (lf 1957999) (lf 123155503644696)))) (node (node (node (node (lf 1409359877) (lf 123155772080156) (lf 1409359877) (lf 1409359877)) (lf 96218610196615) (lf 100344827939109294114897932) (lf 9372026984762365821102)) (node (node (lf 112711552966797) (lf 117659019165736) (lf 112711552966797) (lf 112711552966797)) (lf 1433647) (lf 121510599237829) (lf 141304291885280)) (node (node (lf 84022336846697872777953286) (lf 15772221512) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 101717040857240) (lf 53332690001999) (lf 3547567)) (node (lf 1302559) (lf 117111747289221) (lf 66528037642341) (lf 3187075))) (node (node (node (lf 13221798021) (lf 116558836432926) (lf 13221798021) (lf 13221798021)) (lf 10920940888539839889416) (lf 7449731143) (lf 9445818464107209818288)) (node (node (lf 792713258540826760) (lf 125356405981236) (lf 792713258540826760) (lf 792713258540826760)) (lf 3288719401) (lf 999917878962077846) (lf 3383707)) (node (node (lf 118209782145159) (lf 125358687682646) (lf 118209782145159) (lf 118209782145159)) (lf 8389107741) (lf 122610245099679) (lf 3293515)) (node (lf 253969) (lf 127007083520135) (lf 132506789404841) (lf 92368640737296))) (node (node (node (lf 22541666164743) (lf 12215148598) (lf 22541666164743) (lf 22541666164743)) (lf 8560118009301034107016) (lf 62127843434569) (lf 1892567)) (node (node (lf 46731190542357) (lf 131953610063926) (lf 46731190542357) (lf 46731190542357)) (lf 132503030800529) (lf 1558297154291458074) (lf 3227941)) (node (node (lf 1269787) (lf 15772450916) (lf 1269787) (lf 1269787)) (lf 8523341879) (lf 1153045214564942032) (lf 3293533)) (node (lf 319523) (lf 12101532526851584983048) (lf 62129722466349) (lf 85772107743256))) (node (node (node (lf 110512261111943) (lf 1925155) (lf 110512261111943) (lf 110512261111943)) (lf 7315267629) (lf 132505178595473) (lf 139104060407996)) (node (node (lf 117110136316053) (lf 1925187) (lf 117110136316053) (lf 117110136316053)) (lf 34638307581975) (lf 121510733455517) (lf 3391797)) (node (node (lf 4093878293) (lf 16913358972) (lf 4093878293) (lf 4093878293)) (lf 565315) (lf 1612349146718330950) (lf 3285391)) (node (lf 99517413499013) (lf 1679555) (lf 69826572574767) (lf 15771828248))))) (node (node (node (node (node (lf 1106053) (lf 86871887822876) (lf 1106053) (lf 1106053)) (lf 8412526040113556504708) (lf 1925327) (lf 132507192058063)) (node (node (lf 110511187370117) (lf 1335416) (lf 110511187370117) (lf 110511187370117)) (lf 11879686309) (lf 123709085556881) (lf 210015244632126)) (node (node (lf 6641530511650192507012) (lf 1597560) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 105015777091751) (lf 139103322218701) (lf 3424567)) (node (node (lf 121506572230805) (lf 139654083887216) (lf 121506572230805) (lf 121506572230805)) (lf 46734412161093) (lf 1908841) (lf 3457393))) (node (node (node (lf 4630814725) (lf 10469965852) (lf 4630814725) (lf 4630814725)) (lf 100617059360903) (lf 14832738501) (lf 13577312605488242360368)) (node (node (lf 96217938927759) (lf 131952670539816) (lf 96217938927759) (lf 96217938927759)) (lf 12819243183) (lf 118761551593620) (lf 3195139)) (node (node (lf 100615985504407) (lf 117661971955796) (lf 100615985504407) (lf 100615985504407)) (lf 12819341499) (lf 69825364418639) (lf 3227975)) (node (lf 122608365592731) (lf 47834058006599) (lf 66528037642313) (lf 3383707))) (node (node (node (lf 10134560903) (lf 10604077086) (lf 10134560903) (lf 10134560903)) (lf 128104984289447) (lf 14966989007) (lf 991317)) (node (node (lf 936845489248239752) (lf 138550545711156) (lf 936845489248239752) (lf 936845489248239752)) (lf 7583703085) (lf 123709622509721) (lf 3178773)) (node (node (lf 101715094462601) (lf 138552827412566) (lf 101715094462601) (lf 101715094462601)) (lf 139100905971885) (lf 9371954918371161194702) (lf 3391829)) (node (lf 6509797401) (lf 8486466157489772093634) (lf 132506789159081) (lf 109960827043856))) (node (node (node (lf 22541666230281) (lf 13423108168) (lf 22541666230281) (lf 22541666230281)) (lf 1433773) (lf 62128917192777) (lf 2072701)) (node (node (lf 86321931657363) (lf 13423370312) (lf 86321931657363) (lf 86321931657363)) (lf 33538661720085) (lf 1810525) (lf 3326247)) (node (node (lf 120407194837147) (lf 15435915366) (lf 120407194837147) (lf 120407194837147)) (lf 105015911309471) (lf 130307766132901) (lf 3359079)) (node (lf 55528357437477) (lf 128107668906181) (lf 139104396091597) (lf 98966247473176)))) (node (node (node (node (lf 1204359) (lf 98966515908636) (lf 1204359) (lf 1204359)) (lf 30239321546759) (lf 1679437) (lf 132507191861423)) (node (node (lf 110512261243017) (lf 17046986878) (lf 110512261243017) (lf 110512261243017)) (lf 12684992677) (lf 132505178546321) (lf 141304358756543)) (node (node (lf 30238650343447) (lf 17047249022) (lf 30238650343447) (lf 30238650343447)) (lf 12282290327) (lf 121510330736797) (lf 3440955)) (node (lf 121506572181645) (lf 97926681115943859833552900) (lf 57731273498665) (lf 3252619))) (node (node (node (lf 11074084997) (lf 10940039198) (lf 11074084997) (lf 11074084997)) (lf 8486285992611741450374) (lf 14832738445) (lf 141303419347121)) (node (node (lf 113810124955783) (lf 100067638165556) (lf 113810124955783) (lf 113810124955783)) (lf 11745419407) (lf 52232641372183) (lf 3326211)) (node (node (lf 118209782161559) (lf 14227955796) (lf 118209782161559) (lf 118209782161559)) (lf 1548349) (lf 123710025195679) (lf 3457353)) (node (lf 999903581552459918) (lf 56630687883271) (lf 108807751488355205487820872) (lf 3506559))) (node (node (node (lf 11208351879) (lf 138549069316126) (lf 11208351879) (lf 11208351879)) (lf 128105521225897) (lf 13893165199) (lf 1024053)) (node (node (lf 10134659219) (lf 109963377180726) (lf 10134659219) (lf 10134659219)) (lf 7583703057) (lf 119311307448473) (lf 3490073)) (node (node (lf 119309428007049) (lf 15033262176) (lf 119309428007049) (lf 119309428007049)) (lf 1135011022429913260) (lf 123710025212121) (lf 3473751)) (node (lf 204817) (lf 8486466157489704943750) (lf 893035) (lf 125353990062096))) (node (node (node (lf 79790579942186610048679940) (lf 14362632278) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1433763) (lf 101553310987325458780586000) (lf 141304224653533)) (node (node (lf 117108525670547) (lf 14362894422) (lf 117108525670547) (lf 117108525670547)) (lf 103915996881045) (lf 105181121531399715726917660) (lf 3506473)) (node (node (lf 120409073901723) (lf 138553901154406) (lf 120409073901723) (lf 120409073901723)) (lf 140200551768223) (lf 129757943210148) (lf 3539303)) (node (lf 88255274414894044026257412) (lf 8560226109437932765320) (lf 8855504637150434525356) (lf 109961363914776)))) (node (node (node (node (lf 1597587) (lf 109961632350236) (lf 1597587) (lf 1597587)) (lf 88859811084653856798556166) (lf 6241755205) (lf 140203773255855)) (node (node (lf 112710479126669) (lf 13087604776) (lf 112710479126669) (lf 112710479126669)) (lf 15906349229) (lf 1744981) (lf 141304358904033)) (node (node (lf 47832446984211) (lf 125357748158536) (lf 47832446984211) (lf 47832446984211)) (lf 101717107875993) (lf 9298167940976811278492) (lf 3408193)) (node (lf 990895282651873428) (lf 117111478853765) (lf 66527500755017) (lf 3473785))) (node (node (node (lf 13221601413) (lf 10603749406) (lf 13221601413) (lf 13221601413)) (lf 57727649128457) (lf 5436465223) (lf 9445818464107210014928)) (node (node (lf 5435957257) (lf 116560312827956) (lf 5435957257) (lf 5435957257)) (lf 16040452239) (lf 1540282755446259734) (lf 3514795)) (node (node (lf 100615985488007) (lf 138552693194836) (lf 100615985488007) (lf 100615985488007)) (lf 4094074909) (lf 140202833862863) (lf 3195211)) (node (lf 6509813789) (lf 113812943986823) (lf 128108608659657) (lf 86871082516496))) (node (node (node (lf 13356032135) (lf 12080021539) (lf 13356032135) (lf 13356032135)) (lf 8560081976655523119240) (lf 8781650092566125265038) (lf 2089191)) (node (node (lf 29138736029715) (lf 125356540198966) (lf 29138736029715) (lf 29138736029715)) (lf 97318390276241) (lf 1008925627905540248) (lf 3522845)) (node (node (lf 7969822186296669536392) (lf 138553498501216) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 8523341883) (lf 9445746397716005191888) (lf 3440987)) (node (lf 10625756948515482959888) (lf 57729259986953) (lf 1941613) (lf 9664659472))) (node (node (node (lf 110510650499207) (lf 15302156388) (lf 110510650499207) (lf 110510650499207)) (lf 1925307) (lf 114912858284177) (lf 140754468831452)) (node (node (lf 117108525703317) (lf 15302418532) (lf 117108525703317) (lf 117108525703317)) (lf 103366241058964) (lf 139103322218715) (lf 3309867)) (node (node (lf 981886983952621714) (lf 983147) (lf 981886983952621714) (lf 981886983952621714)) (lf 499761) (lf 1892455) (lf 3309933)) (node (lf 99517145063557) (lf 745551) (lf 69826572574823) (lf 125354526933016)))) (node (node (node (node (lf 2483101701) (lf 125354795368476) (lf 2483101701) (lf 2483101701)) (lf 127005338443943) (lf 14027432133) (lf 1974385)) (node (node (lf 918828891648401540) (lf 123156577386536) (lf 918828891648401540) (lf 918828891648401540)) (lf 3288719399) (lf 119311307415701) (lf 141304291786976)) (node (node (lf 87421443301523) (lf 131954818023496) (lf 87421443301523) (lf 87421443301523)) (lf 101717040758936) (lf 69825498701911) (lf 3178821)) (node (lf 87421577519247) (lf 125908377182341) (lf 62129454227529) (lf 3219847))) (node (node (node (lf 7231862348606289805445) (lf 117658348077086) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 10920940892388331929608) (lf 5302181903) (lf 9445818464106941382832)) (node (node (lf 936828446616682632) (lf 126455917625396) (lf 936828446616682632) (lf 936828446616682632)) (lf 62125695688745) (lf 123709622509781) (lf 3178761)) (node (node (lf 6715326495144419672198) (lf 126458199326806) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 103916399665309) (lf 140202699612319) (lf 3342667)) (node (lf 6509813777) (lf 127008023109831) (lf 128108608430249) (lf 98965710602256))) (node (node (node (lf 40134925950983) (lf 1597475) (lf 40134925950983) (lf 40134925950983)) (lf 385069) (lf 62128917192783) (lf 1892535)) (node (node (lf 29138736029701) (lf 12214796342) (lf 29138736029701) (lf 29138736029701)) (lf 797232803100295312) (lf 14967087323) (lf 3309861)) (node (node (lf 10404224882845128286226) (lf 131956697071716) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 8523341871) (lf 1153045214564909264) (lf 3318163)) (node (lf 1351843) (lf 12101532530700077023240) (lf 110016824868412175078228012) (lf 86871619387416))) (node (node (node (lf 84122371432581) (lf 1925283) (lf 84122371432581) (lf 84122371432581)) (lf 4094009381) (lf 123709085556937) (lf 1153060608667254972)) (node (node (lf 99516339626117) (lf 1925315) (lf 99516339626117) (lf 99516339626117)) (lf 170428463505446) (lf 139103053766813) (lf 3424565)) (node (node (lf 4093878285) (lf 17046683755) (lf 4093878285) (lf 4093878285)) (lf 581699) (lf 1612349146718330918) (lf 3309935)) (node (lf 125906229502117) (lf 1794253) (lf 110620845065368920025317422) (lf 131951596797976))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12c21f4c3e90925 0xd1417c498f8752 0x1a224c8c0ff03fa 0x15422b499386c6) (w 0xaac0bb85390362 0x1d2a4cac271054e 0x266639489978f4e 0x1d3c35a876b0b01)) (q (w 0x166c10884b70d6b 0x1e9c381499b8752 0x267e18086cd133b 0xe8a4d0c5f70d0d) (w 0x128c25285e10076 0x265c36649a38cee 0x1acc3d58688934b 0x46418049a78e9a))) (q (q (w 0x26ae3d387a49353 0x26b60b180ed0325 0x26be08f81250031 0x14a44d3c9a70965) (w 0xecc25e49b18232 0xe5c25349b38a62 0x22f24dbc105136b 0x26e646188c70bc2)) (q (w 0x24cc49b85e11255 0x248426789349377 0x7e42ba49bd9002 0x134449049bf872a) (w 0x270e40089c192aa 0x27163d287a70f21 0x1c5a4e3c0fd0949 0x178433b49c98f46)))) (q (q (q (w 0x226c266889e9397 0x273e18c88a8939b 0x274648a84cf1251 0x274426884cd1221) (w 0x1bfe3ca86fe93a3 0x189a4e9c6591191 0x1e243a749d58b22 0x1e8c3a349d78ed6)) (q (w 0x27662f0856c8e8f 0x1d943b149db872a 0x27264e486fc8ec7 0x23124eec3910945) (w 0x257413c49df939e 0x27860ef81f103f2 0x1a224f1c3bb0979 0x1a5433d49e586ba))) (q (q (w 0x27a62c5894a93cf 0x2062364c6c90239 0x5424f5c80f01fa 0xe4425549ed81ea) (w 0x27c638182fe93df 0x19f24f9c48b0ac1 0x22d24fac4e70bae 0x1e0a4fbc91101fa)) (q (w 0x27ee3b389f98f4e 0x27f646280fd1269 0x24e24ffc5e10cfd 0x24ca500c8c901fa) (w 0x1cf2501c8c301fa 0x9941fc86f70ebe 0x10fe21f84b0940b 0x1be613286b10df1))))) (q (q (q (q (w 0x19ea503c22100b1 0x3dc45b4a098692 0x12924f5c9eb01ea 0xc5c4574a0b8a22) (w 0xc544494a0d9122 0x2042506ca0d0632 0x1b2a507c80d062e 0xa1c13c46cb8d62)) (q (w 0x1bf63d186fc9423 0x241e44389070031 0x284e28985e70cfd 0x28563ff859d0fed) (w 0x282250bc1630031 0xd241794a198a22 0xc4250ec1031437 0x7e417b4a1f8436))) (q (q (w 0x77c0f082589443 0x1e4e3ca87929447 0x14ac4f14a258e32 0x28a629a84bc944f) (w 0x18da3b3c7a70ecd 0x141c2ab4a2b8bc2 0x1bde37b8264945b 0x1e92517c53b0abd)) (q (w 0x89412d47a593f2 0x142c50449f98b7e 0x5a60b484e49463 0x20be41788390031) (w 0x20e6094812d0246 0x21bc47789af107d 0x26bc41e48399072 0x54a4d7c8eb10d6)))) (q (q (q (w 0x192c3fb4a338116 0x27c635e89f0946b 0x56a51bc35d05fd 0x138c2a34a3981e6) (w 0x6c40d4844b1477 0x12e435d8752947b 0xe542b84a3f8e1a 0x290e0e087de9483)) (q (w 0x1c2c35b87510961 0x29161ae851f05fe 0x1eac523c7950e99 0x12c2525c4b11493) (w 0x1cb2526c6bd0e96 0x1e543834a4f8f2a 0xbfc528c7ab0e0f 0x1eca52ac68914a7))) (q (q (w 0x1e3c3544a5780d6 0x17c252cc0050dea 0x296e2b685710526 0x1baa52ec34704f1) (w 0xd0452e46eb8f2a 0xf64526872894bb 0x1acc3a684b094bf 0x1af4381830294c3)) (q (w 0x298e28f84b08d7b 0x29960b384ff09c9 0x15ba533c5eb0ad9 0xd2c13c4a698bd6) (w 0xcac1b943438686 0x1aba535c1b10356 0xe142b646af8d62 0x29b63b287508d63)))))) (q (q (q (q (q (w 0x3b41794a6f8e16 0x29ce1ae8a5494e3 0x1d4435b870b05fd 0x18fc146863694eb) (w 0x1adc3a884b494ef 0xc0a53cc3050e16 0x1ade3a886b70e16 0x1d4631b8a770be5)) (q (w 0x1bbc398c7650e61 0x29de11f83df0ddf 0x12368c6bb0da1 0x6b2354c6ab0d52) (w 0x1be43c046ab82ca 0x2034036881694f7 0x1bc635d86f094fb 0x9e2386c6bb0e19))) (q (q (w 0x16ac1ef4a7f843e 0x1aec3804a8188ce 0x1c0652c82648d77 0xf6252cc1ff05e1) (w 0x1bd41324a8388ce 0x2a1603683dc8deb 0x9e239cc73907f1 0x1e1a543c345067e)) (q (w 0x59c27247878f12 0xbca545c53f1513 0x1e243974a8d851e 0x2a3e049819a8e5f) (w 0x2a4603680690f79 0xc12549c5ed0add 0x1a8c0024a95821e 0x1adc25a46a38d4a)))) (q (q (q (w 0x1bb63c486ec8d4b 0x29ea54bc35b0609 0x1a2415185ff06ae 0x1eac4f24a7b8d0a) (w 0x12dc359c74d0d66 0xe7c2b8474d8a3e 0x2a6e08584b49533 0x30a54ec163032d)) (q (w 0x24c50b4a9f812a 0x127c24e819b032e 0x285e16d80c2893f 0x34a550c39f0955) (w 0x2a960778aa382c6 0x124a553c2cb1049 0x2aa605e80c5012e 0x124a555c07f017d))) (q (q (w 0x2ab606280bd084a 0x1c0c557c7a70dd1 0x2ac604480c48e07 0x65a559c3631361) (w 0x58c0d44ab582ce 0x2ae606881aa956f 0x2aaa55dc3610d11 0xca41a74aab8126)) (q (w 0x2af615780b2869f 0xd4255fc08f02b5 0xb745584ac1851e 0x1a143d286229563) (w 0x2b1628f89e49587 0xf72563c5350ab1 0x14a455d4ac98dde 0x2b2e036823e9577))))) (q (q (q (q (w 0x140c2514acd8b56 0x2b4623583de959f 0x1a12569c0a70189 0x1e943134ad58bee) (w 0x2b5e3ca87aa8f4b 0x1d2a56cc0950335 0x19c3e3474b955e 0x275c25a4aaf80da)) (q (w 0x81417849d78b06 0x26641ee4adb84d6 0x2b763ca87849333 0x5d256fc7830c4d) (w 0x14bc0ba4ae189c2 0x11fc2b04ae38352 0x1da2573c50715cb 0x1e243b54ad795ae))) (q (q (w 0x1e2623c855e8ed7 0x2ba623c85310abd 0x2bae0ac802d02a9 0xbd417983271581) (w 0x2bb607a82f89583 0xae2396cadd0e59 0x265c3c84add814e 0x2bc60b2832c95df)) (q (w 0xbe2524ca490965 0x65a579c02d005e 0x166448c4af582ca 0x191c49b4af78b5a) (w 0x19e257dc64315f3 0x17dc4964afd8bc2 0xea448f4aff9266 0xa9c5084b019286)))) (q (q (q (w 0x2c0e28c81b09423 0xf82582c0fd094d 0x10c40504b0788d6 0x1abe35780049613) (w 0xf82585c52b0979 0x16944af4b0d80d6 0xea453c4b0f8b52 0x2c4e05381b09623)) (q (w 0xbd258ac0a30189 0x1cb41ef4b178402 0x1cb623585f70c4e 0x188a546ca8d05e9) (w 0x1c7438d4b198bee 0xc4415781b08e37 0xa941884b1b86d6 0x2c7e01a819a963b))) (q (q (w 0x2aea590c3a90b01 0x1ffa591c5291492 0x115a592c7b3059a 0xea44eb4b278152) (w 0x16ec1f949d78bee 0x1e543b44b298916 0x1e5628184a48ed3 0x2b42595c031094d)) (q (w 0x14a45304b2d80d6 0xef45944a618f56 0x2cbe28189c69653 0x174c33b4b31899a) (w 0x16b42d4891e9667 0xd41488204966b 0x2af60278abc966f 0x8b259bc1df166d))))))) (q (q (q (q (q (q (w 0xe0c1e7422d83c2 0x186e2ea861a879f 0xf1a30cc5d50c31 0xe0c1e543c78706) (w 0xf261c183c88797 0xe8a1d0c3810741 0x13144d943a38702 0x8ae0f0822a9367)) (q (w 0x8ba118c1e10461 0xe0c1e6422f83c2 0x18762ea861c879b 0x17c22f7c5d30bdd) (w 0x174c2f945f18ba6 0x8160ef82048be7 0x81a101c1df0405 0x130c582420783be))) (q (q (w 0x28460ef8a109673 0x8622efc5cf0bbd 0x77410b421983ba 0xe3e1be838e842f) (w 0x18021d8c37f0761 0x174430146018ba2 0x17fe2e885fe8c07 0x27e20f7c1db03dd)) (q (w 0x163459049f980fa 0x2a5e08c8a969677 0x268a56dc27515b5 0x149c21f49a38812) (w 0x275e2c989d6887f 0x127a4cac2a91329 0x164c396449f8702 0x1ab635680048e5b)))) (q (q (q (w 0xa2002c6a70009 0x1b1406640298d72 0x9963798264819b 0xfe2192c70f0649) (w 0x1cdc1fc46a78e6a 0x1b1639d83f88d73 0xfe2379c73d07f1 0x1d0420e43f98e7e)) (q (w 0x110e3a18442883b 0x1372387c75509b9 0x1e9c22144dd8eae 0x1c3e3d1870e8887) (w 0x332367c7650d9d 0x1d9420e40cd8eca 0x1b5e38e86d6883b 0x1c92014c71d0051))) (q (q (w 0x1e74353471d8f3a 0x1c963cf87748d4f 0x992002c79f0009 0x1e7c35c42658f3e) (w 0x1b763c786dc8d73 0x1c82371c78f0dc5 0x1e3c39347218f1e 0x1b163be86c48e4f)) (q (w 0x1d7236ac75f0da9 0x1d7c35647358ebe 0x1bce3af86f28d5b 0x1b9a388c7130e21) (w 0x1c4c36146e78e26 0x1b6e38986da8d87 0x62389c8ff0031 0xe0400c44038806))))) (q (q (q (q (w 0x1cde42f80188703 0x621bdc37b0031 0xff400c43838706 0x1026204801887fb) (w 0x6239dc8970031 0x239c00c473d91ee 0x1d0647580188e7f 0x623a1c90b0031)) (q (w 0x240c00c4755921e 0x1d7647780188eaf 0x623afc8cd0031 0x1fb400c476591f6) (w 0x1df647980188eeb 0x623c7c8b30031 0x205400c479d8f8a 0x5e00b840c8033))) (q (q (w 0x10323cfc8630819 0x4c206400d801a 0x103643f879e8027 0x1cda389c87f0e25) (w 0x21841bd473783b2 0x1cee42a873a86f7 0x1cfa39ec8770e79 0x21ac3a0473f90ce)) (q (w 0x1d0e44587428e83 0x1d5a3aac88f0ea9 0x21bc3ae47579106 0x1d7e42e875e8ebb) (w 0x1dd23b2c87b0ec9 0x21cc3be47758fc6 0x1e3e42c878e8efb 0x623cec7bb0f39)))) (q (q (q (w 0xffc4d140199016 0x1e8e00789948f3f 0x1e9e2d685a5122d 0x122c2e0839507e9) (w 0x2a3401782048f77 0x5c48347c585ea 0x1fb64bc800d0026 0x1704245839907e9)) (q (w 0x4ac0908380902b 0x4ac090890690bf 0x225e1ad89a890c7 0x1ec4459c70d0601) (w 0x239e0fc82f4919b 0x23ae29685370025 0x17bc477c2970cf5 0x23de1b189a891e7))) (q (q (w 0x23ee24585c707e5 0x191c47fc6451255 0x22d41d488be9207 0x230c2fb88be9217) (w 0x26560fb82f4921f 0x268e42185a31075 0x2cf62ce85a7122d 0x2cfe49585a31221)) (q (w 0x2d062c5859d12d5 0x258a479c8f30ced 0x2d163218b438c8a 0x14dc5a3c4790aad) (w 0x2d2e32488bc9693 0x10a44794b4d8c8a 0x2d3e28186770946 0x2f25a8c4c1094d)))))) (q (q (q (q (q (w 0xbc25a9c2a70566 0x2b6e56d8b558072 0x83610682130e01 0x15fa380cadb05e5) (w 0x2d5e2fb8adb8422 0x117e22f846507f1 0xbda232c0ed0e81 0x24d259bc19b166e)) (q (w 0x17443114b599206 0x76c11d4b5b8b9e 0x14f45324b5d83ba 0x58c09980d294cb) (w 0x1ddc2ef4b5f81da 0x16844b047778de6 0x19444b045a18b52 0x2d8e5ac890316c3))) (q (q (w 0x2825b2c2870409 0x17dc2bf4b678856 0x2dae01e83a296d3 0x2daa5b6c5110cf5) (w 0x8442c04b6b8852 0x3c4082837a96df 0x2dce32288f496e3 0x24f25bac3b707d9)) (q (w 0x19744b64b778c8a 0x144408184a496f3 0x2df6216867a96f7 0x1fb25bfc50d13b9) (w 0x15f25c0c5410a7a 0x4c3aa4b838bee 0x31a5c2c981001a 0x2c525c3c0930106)))) (q (q (q (w 0x25405e4b1580ee 0x4e44f14b898146 0x2e2e4d5868893c7 0xe8a5c6c0d50949) (w 0x12a42158b8f806e 0x12925c8c1030336 0x150425e4b938982 0x2e1c58a8906972b)) (q (w 0x2e1e32c898a962b 0x26245cbc64b12c1 0x2b761b58adc9733 0x150e4c68543109d) (w 0x1a125cdc06d0479 0xd5c3444b9d8ba2 0x2e8603683de973f 0x1cf25d1c03d0701))) (q (q (w 0x4c39e4ba581e2 0x9025d3c00d002e 0x1d0a030c1ed00c2 0x1e5c3324ba9820a) (w 0x1cc43cc4bab8dda 0x2ebe08184a8975b 0x19925d1c1df1745 0x109c28b4a25944a)) (q (w 0x17a433c4bb1894e 0xfa5dac3471767 0x11f40614bb7884e 0x14443ec4bb98152) (w 0x1a4c33d4bbb8f6a 0x2efe00b8382977b 0xaf615e82c30ded 0x40c5e0c34905ed))))) (q (q (q (q (w 0x2ed63498bb49787 0x5c00680130eb9 0x194449a4bc59282 0x2f264d589e4978f) (w 0x2f2e28984ff0fd9 0x1a125e6c99d0601 0xe9425e4bcf8bea 0x12043f64bd18216)) (q (w 0x109c1d14bd388ea 0x3c45eac4a5094e 0x11f405f4bd78012 0x29745d94bd98152) (w 0x341d14bb384f2 0x2f761ae830097b7 0xbfa5efc70d0edd 0x27c43744be18e1a))) (q (q (w 0x260400b8b8493e3 0x2f8e2228492970b 0x2f9608181050031 0x2efe1d983bb177d) (w 0x25925f3c2d50185 0x2f3438a4be98c96 0x2fb6078838297d7 0x2f925f7c07707e5)) (q (w 0x3c42534be581e2 0x2d565aa82f297e3 0x1dbc5f9c70d146d 0x1d425abc21116ae) (w 0x25c0cd47518c16 0x179c286867697eb 0x2fe605380c297ef 0x2a1c1794bfb85aa)))) (q (q (q (w 0x28c05e4bfd8206 0x30060c580be97ff 0x300e450831311ad 0x3016087835b0601) (w 0xf6a603c4290745 0x10dc2be4c09874a 0xe941ec443b8876 0xdf41ec88e49817)) (q (w 0xac0614c0d86fe 0x46c10b4c0f818a 0x31401580a09823 0x3d41794c138186) (w 0x14e4239855e982b 0x6ac15980b2982f 0x2ce202852f035a 0x28260cc44f079d))) (q (q (w 0xa2c019842f031e 0x56a019c0bf018a 0x19da0c7c08701f2 0x1464258442f8d32) (w 0x307628184aa9837 0x15d2396c3a90e59 0x16744534c1f8bae 0x89c1884c219142)) (q (w 0x308e03f815a844f 0x562612c997131d 0x30a60398c27824a 0x30ae44c85971145) (w 0x30b601e85690409 0x30be0aa804702b5 0xbd4618ca8d0409 0x30d604a80c69867)))))))) (q (q (q (q (q (q (q (w 0x224261bc5ed0cf9 0x7fc2b74c398c92 0x169c4534c3b8bca 0x30fe4cb84b2987b) (w 0x3106079807f02a1 0x110a621c2090621 0x265c2fd83a7087e 0x110e1ca84a2887f)) (q (w 0x1a43964c458996 0x312625f84a4988f 0x1a42625c9970969 0xa941174c4d8556) (w 0xc4402781b0989f 0x2b5e56b868698a3 0x2c5a52cc34514b1 0x77417f4c5381fe))) (q (q (w 0x315e08a84b498ab 0x12441ed80690f85 0x31661be837f08b2 0x129262dc35d1219) (w 0x28e262ec4a30076 0x3441bd4a39810a 0x318628f86b298bf 0xdfc62b4c6394c6)) (q (w 0x319e459875298cb 0x6c2634c60d0d21 0x317a635c691056e 0x13344e34c5f81f6) (w 0x4041cb84aa98db 0xdfc2d38a8298df 0x191c4744a8386fa 0x23d41ca88e498e3)))) (q (q (q (w 0x31d632488b098e7 0x17845b94b7196e2 0x31de27086990cee 0x315c577caef0cc9) (w 0x23a462288e498f3 0x191432385a711ea 0x13346384c7b8cca 0x31fe248855c98fb)) (q (w 0xbda640c48b11c9 0x31a45d94c838402 0x321647e88610d26 0x14441a48a8f06f5) (w 0x75440987c302c6 0x2c40d84c87839a 0xc640fc82f89913 0x317c6438c749917))) (q (q (w 0x190c4844c5f98e2 0x20da62fcc5f190f 0x23c462f8c8d8382 0x323e239855898bf) (w 0x2eb41ee4c918a62 0x19244e388b09927 0x31c462f84cd192b 0x182c29b8690992f)) (q (w 0x242428188e89933 0x325c64dc6430c8e 0x16b41ee4c5f98be 0x199264bc37d06fe) (w 0x16b464b8c9d975a 0xe7c2544c9780da 0x32861ca84a6993f 0x1a42644c5391911))))) (q (q (q (q (w 0x15143484ca38a76 0x19f2653c60b194b 0x265c62b4ca98a22 0x143433d4cab8f22) (w 0x31646404cad8652 0xc7c0fc8b7298b3 0x3441a482f305ee 0x2ecc1b78c849903)) (q (w 0x31ea430c8fd10c2 0x315c64d89970f22 0x12fc6384c7b86fe 0x17dc56b857c990b) (w 0x23b432e88f90b22 0x2902657c37f18f6 0x17842b74cb183f2 0x32d60e288129967))) (q (q (w 0x321c62f87eb1902 0xe7c5b94c8198ea 0xdec2818b710952 0xdee6408c8718e2) (w 0xdec5b8c1d311e1 0x31721bdcc5f0fd6 0xac0a94c5f8a06 0x3192640c0f30336)) (q (w 0x6c2632c11518ce 0x2240a84cb786de 0x129421384a69973 0x2ec65d884a49977) (w 0x320a65ec6090c75 0xd743434cbf81fe 0x330e1ae89a09983 0x2412662c5010955)))) (q (q (q (w 0x10a42f7437b86f6 0x33261e084bc998f 0x5cc0098ccb8272 0x3336007850b0a0e) (w 0x2f72631c37f18c5 0x1acc5314ccf8e1a 0x334628186768d67 0x138c22384850025)) (q (w 0x6c2669c55b0ac2 0x84452a4cd5824a 0xe542b64cd786ba 0x336e1088a4499b3) (w 0x1a9266ecc631219 0xd743454cdf8422 0x2a0c2d38c9c99c3 0x24043498c869507))) (q (q (w 0x327666e88e51506 0x1faa66ec4cf1609 0xe5466e8ce383a6 0x192447a88e91162) (w 0x290266ec6450c8e 0x337464e4ce58b8a 0x2d4264ec8cb120a 0x15040094b51872a)) (q (w 0x339e2608b7e99bb 0x282a674c6471209 0xf045ca4ceb81ee 0x32ec27081730026) (w 0x192445880fd138e 0x191c47484c319d6 0x23b4096800f11fa 0x33be2618cea99db)))))) (q (q (q (q (q (w 0x15244828ced0d39 0x138c66e817299db 0x3c1dd8ce7097a 0x33b266ec12d19d6) (w 0x32744768ce30cb2 0xca45704c9d86f6 0x23f466e8c8695c3 0x2b8433c4cdd8986)) (q (w 0x22c467785e1138e 0x1914324890911ea 0x239454189010c86 0x31c400784c319ba) (w 0x2b8664e890506f6 0x15140ba8cad0025 0x1292656c00f09c6 0x15ac5824cdd89c2))) (q (q (w 0x5d419482f70cf2 0x23d43218909001e 0x22c407e8cdd0c8a 0x190c4848ceb0c92) (w 0xca44304cdd91d2 0x28642f08cad0cf2 0x318c541890d1202 0x242447a88b111fa)) (q (w 0x239432186450c92 0x32344748cdd099e 0xdec57088ed19d2 0x218664e88cb120a) (w 0x2412541c7910cc9 0x21846714ae1990e 0x31dc63d890090c3 0x5d41a68c6d0fd6)))) (q (q (q (w 0x19ec33b8329052e 0x32544824c638a06 0x218447884cd0a06 0x24341ae8c650fd6) (w 0xdec0078c630d2a 0x218447888cb120a 0x1292631c90518e2 0x33a447484cd01ee)) (q (w 0x21844788c630a16 0x1a5462d8c6498f7 0x22c450c88e898b7 0x1fac62d86490c8e) (w 0x232c4828c6318f6 0x5ca631c86111e2 0x6c2632c4e30a6a 0x4c09c832b015e))) (q (q (w 0x1384283817302ea 0x2dca63dc00f18ca 0xf040098c8d8bd6 0xca464284bd0cfa) (w 0x31940b981750272 0x5ce47e8c7b001e 0x31dc1ae8caf1201 0x1fac0b98659121a)) (q (w 0x318c64288ec82e7 0x31de43088f1120a 0x191c4748b7b18e9 0x318c476817318ee) (w 0xdec482886111e2 0x1a6466941739196 0xca4646867c98ef 0x31940bb80130a16))))) (q (q (q (q (w 0x23f427185350a62 0x27ec4ea4177801e 0x1f0c2fb82cf0afa 0x11642438901121a) (w 0x156c2ac8c770d2a 0x23f41bf8ccd0026 0xf1447c85970782 0x131c25e83bb11ca)) (q (w 0x325447443c5825a 0x5dc1e284e10c8e 0x318c4768173098e 0x2184478890506f6) (w 0x5de29a89e282e7 0x316460685a71201 0x321a1bdc8e508b2 0xfb20b9c90502e6))) (q (q (w 0x31c21e2c47f0726 0x14ec2ae44e18996 0x20dc1ae8c5b121a 0x326c60283011212) (w 0x1d4c38681150c86 0x1cbc1bd837f18ae 0x12fc4768c570e9e 0x321426a437b86fe)) (q (w 0x1384465814106f6 0xdec63e87ea86f7 0x138634c89ca86f7 0x12aa3e1c6431212) (w 0x218607e8837872a 0x23f64d98a270025 0x1f0e64d87c316e5 0x20524eac12d1991)))) (q (q (q (w 0xf1447e4815810e 0xf1603d812d0776 0x2c1247ec2990be1 0x27ee1bd8c71072a) (w 0x12aa513c1031969 0x23a41ca8a271936 0xdec4fd87eb0c8e 0x289e29584e493f7)) (q (w 0x23a24fdc9fb16e5 0x321c1bd86470f2a 0x24341ae8cae86f7 0x265c62b88ed0cb2) (w 0x3f43f586650f22 0x31c447285a706fe 0x1f0c48089fb06f6 0xd741bc437b9196))) (q (q (w 0x232e29684e48f87 0xfaa1bdc37b18e9 0x28fc47b49fb876a 0x107c25148f78232) (w 0x2dce08a8bdc947f 0x3036167846b0c4d 0x24122f8c2970be1 0xb2c313437b86f6)) (q (w 0x318e3b3858098b7 0x1f12632c10b0601 0x25c0634c77811e 0xd244ff4c7b8912) (w 0x32161a48afc98fb 0x2392646c4750c7d 0x170c2e08895192e 0x32762c38664992b))))))) (q (q (q (q (q (q (w 0xfaa5b8c37b16e1 0xecc23a85c1072a 0xdec0e688f0995b 0x204e288837b9026) (w 0x321a657c07b02a5 0x241463889051026 0x218626788609027 0x65a643c6491209)) (q (w 0x1fac0b9834901ea 0x321c4588ae116e2 0x12920b9c37b1026 0x5ca1bdc0fd0986) (w 0x122c1fa48138cc2 0x147c32d890c95c3 0x197c47c4b7182e6 0x32d60758ca0990f))) (q (q (w 0x3326095807b02b1 0x19244748b051161 0x18a2666c9050c8e 0x5ca669c67d0bae) (w 0x1a644ff4cdd8cbe 0x1784349867693ff 0x2bbc5b884b099c7 0x23c4476859706fe)) (q (w 0x191c47484cd0986 0x23942678c7095df 0x337447c8ccd15de 0x1a5433b4aef920a) (w 0xbd2638c50316e3 0x326c6364ccd81fa 0xc401d81569937 0x5cc2cb8c8699bb)))) (q (q (q (w 0x33c628c855899db 0x23b263acc9b18e9 0x196c4868a630cc2 0x1e444cb8c7511e2) (w 0x24140b9837f0cca 0x33b42c58c7298eb 0x5cc32f890511f2 0x2a6a577cc7515de)) (q (w 0x3a417a4a9b932e 0x23c0ac4c7383f2 0x55e63b815698eb 0x2bbe5778ce911d1) (w 0x26fa63bc37f1705 0x240447288950bc2 0x161c2c885970b32 0x1a6464a8a2a912b))) (q (q (w 0x31dc478890118b2 0x17d432d890d0a3e 0x1d9c39884b10afa 0x19943c88799132e) (w 0x242447a88e9112a 0xdfc32186450c8e 0x22c44768aef0fd6 0xbca44ac1730c92)) (q (w 0x225464348b18626 0x239a409c81302e6 0x325c3f548958626 0x20c1f648ed95de) (w 0xfec23c87509203 0x5c3a047518d2e 0x24364988013001a 0x2a1c62cc36915e1))))) (q (q (q (q (w 0x31de16d82d504f2 0x321e07480f90e81 0xbc264ac2ab0c39 0xb4c31c4c9783f2) (w 0x326e33f83430c12 0x33a610f82d304b5 0xfd4226804b079d 0x19741e44ced87d6)) (q (w 0xf41014cf38b0a 0xa3e2b6828f19eb 0x1eda593c477164d 0x290a67bc1d50382) (w 0xd0c33e4a4383a6 0x33ee2d3866499f3 0x3400980170ee9 0xa640614cfd8ffa))) (q (q (w 0x3c4069428d851a 0x2ae60678ab899ff 0xd9c52e8c3704f1 0xcac0ba4c3786d6) (w 0x11cc23f80128657 0x165c2d3896a9a03 0x267408a83009a07 0x341e19382789a0b)) (q (w 0x342633d8677052e 0xae01a802b04a5 0x342e01c802d04a5 0x56a195c32b0355) (w 0x134a686c08f099e 0x343e0a881550116 0x186a4eec50113b9 0x12ca15bc2b708aa)))) (q (q (q (w 0x29b4259461b8a3e 0x26a64d481190e16 0x2d72688c9ab1575 0x3e458b4d138596) (w 0x2c860ee8b209a2b 0x2da64408b6910f1 0x161c0ee85c10b6e 0x76c0ee8b9a9a2f)) (q (w 0x16e42e18b689737 0x345c4328b9b10a6 0x1e6c378858703ba 0x26525b4c7910ece) (w 0x190c4424d17820a 0x346e26089b69a33 0x202268ec64510e9 0x347e50e8809839a))) (q (q (w 0x2212690c64710d1 0x347c4344d238c8e 0xc5468c88891a46 0x2da468e4d1f8fc2) (w 0x196c446866516d3 0x347e2c388851a3e 0x2da43f08b311a41 0x221432d888d193a)) (q (w 0x347c4388d191112 0x327644a8d1c96d3 0x96268fc0fd1a41 0x20b2691c1f7005a) (w 0x348c39b81371646 0x2da408580cf061e 0x21b432d888d0626 0x190c444430f8cc2)))))) (q (q (q (q (q (w 0x21f40ec8a5d105b 0x76618982f1110a 0x86c18882a704a9 0xc3c1898b6903b2) (w 0x4460888b2283b3 0x22140ec81f91a39 0x26da0ecc885193a 0x1464259430f899e)) (q (w 0x3276245863a90fb 0x1dea68ec6451109 0x2eac5cd47278e4e 0x21d42f0882c8ef7) (w 0x123c31d8b9b8c8a 0xb242fa88810f72 0x2d742bf82bb0596 0x1e6c3c886f10ece))) (q (q (w 0x21a25d5c88503ba 0x190c323888913b6 0x169443a8b6913b7 0x16a444085ad10ca) (w 0x349644281d910a6 0x21d2693c4910189 0x1344322869d0bc2 0x123c31f863b07e6)) (q (w 0x17dc44082c90f72 0x15fc43283a50bea 0x21b443c8b210b02 0x196c330865f111a) (w 0xaec3c8876716d2 0x1bc411e805b16ba 0x77444286650f36 0x7644298d2503b6)))) (q (q (q (w 0x34ae28f86849a53 0x17d43c889ab10e2 0x123c31d8605111a 0x77411e80670f72) (w 0xb2c44082bb03b6 0x21e43cd86f116ba 0x1dec43286651756 0x34a44428d250fc2)) (q (w 0x18165b481d910a6 0x190430286991059 0x2da41658881091e 0x1dec4328b5d0576) (w 0x34a43f080670f72 0x19943cd86f1047a 0x214c69281db03ba 0x2202302c88503b2))) (q (q (w 0x2d7430282cb1736 0x2214332879b0de2 0x7660ec88531a4a 0x7660ec866110d9) (w 0x2232302c703146d 0x16a468947038cb2 0x20b6281837a8ef7 0x2da643a81f91965)) (q (w 0x1c0a5d5c5870b46 0x15fa381c1dd146e 0x21a2689c7090ed6 0x2cbe4428647165e) (w 0x220444686050ef5 0x34960ee86990d2a 0x17842b782eb15f9 0x22142668d209a53))))) (q (q (q (q (w 0x2eac4404b2f965e 0x26745414bab8b4e 0x34be0ee8d2d946e 0x21d40fc8a411a41) (w 0x34c62ce88651a43 0x214c69785870b4e 0x2214440888d1a4a 0x76442d86990d2a)) (q (w 0xc0c08a886c9a4b 0x2ca2381c1dd0e06 0x21e4440873700fa 0x162c2ce80f110a6) (w 0x346c43a87950b4a 0x1cde26585030886 0x21f6281887d0aad 0x16744298cb110e9))) (q (q (w 0x21f424588810b52 0x132c39b886d022a 0x3494381870b14da 0x76442d8b2f0fc2) (w 0x1cde2c3864710d2 0x21f65d585ad10a5 0x1e44332873710ca 0x2cbc3f08703133a)) (q (w 0x1cde44281d910b6 0x2a4a35bc6b70965 0x8cc18f4b2983fe 0x7641ae885a965f) (w 0x21944ed88749757 0x161c43e85a513b7 0x16a44404cb18cca 0x1c2658c6651962)))) (q (q (q (w 0x180416487810d86 0x16041d6823d16ba 0x7742cc8b210afe 0x98c0ed80030002) (w 0x1e443b3879b0de2 0x123c0ea87b88003 0xc5cd86368007 0x2c842fa88650b8e)) (q (w 0x1e443b381dd0afe 0x161c2c58b688007 0x45400088530006 0x1cdc438865910da) (w 0x1c34181888d0c3e 0x76442d88850f36 0x26fc434400183ba 0x2e6c429886510ea))) (q (q (w 0x161c43e858b0c8e 0x221400086651962 0x21f432289da8003 0x21e2001c6650b0e) (w 0x644680010cae 0x28da0edc0031109 0x76c3cd870d03ba 0x600081d910b6)) (q (w 0x16744328d2110a5 0x161c43e85a903b7 0x221400088810cca 0x43bd888084c7) (w 0x2214131879b0de2 0xeb61a4880884c7 0x322a3dcc73710e2 0x98c42987b91a3e))))))))) (q (q (q (q (q (q (q (q (w 0x1ee668e8875110a 0x202608a865910d9 0x19942c3887d1a61 0x214c381899d0f22) (w 0x216c3dc87e104c6 0x2214000888103b2 0x1e4433288848003 0x325c4294263933a)) (q (w 0x21d43cd86f10ef6 0xeb444286450cca 0x1f821d6c73710e2 0x1dec42983191012) (w 0x2214332879b0de2 0x31541818bab111a 0x216c0ee83ad04c6 0x34b4446426383b2))) (q (q (w 0x98c4408693110a 0x40ec885b03ba 0x2214001869e84c7 0x26743c880010e6e) (w 0x76442d81dd146e 0x169c0ed4003911a 0x1a4c44088850b52 0x413185870006)) (q (w 0xd7452886868003 0x76621483a08007 0x60008d191111 0x32320edc3950951) (w 0x108c2b641dd8c16 0xeb626889f284c7 0x1c0e21882990bdd 0x186a39bc4d1157d)))) (q (q (q (w 0x1ee608a877b98c2 0x2243f0c2d115a5 0x214e26687949013 0x158242dc4470ac1) (w 0x2212432c48b0996 0x42c25948698c92 0x21c61d283f090db 0x157a43ac03d0741)) (q (w 0x16c1f048798922 0x4434885690fb 0x1fae57787ea8003 0x5da42bc43111f9) (w 0x3f46434177898a 0x2206260844290d3 0x1eea442c4cf1969 0xc4c4ca47bb8996))) (q (q (w 0x223634b8b489113 0x28fa47ec58b0b01 0x131464849958842 0x20562688814937f) (w 0x33a24edc6931909 0x130465649f38b7a 0x294618c8c72947f 0x1e523cfc4fb0f3d)) (q (w 0x16245c14abf8996 0xf1626483c495df 0x1e8a3a8c4070ea1 0x1a545a747a3880a) (w 0x173e2e787769643 0x326a21fc527087d 0x163c56d47778b7a 0x10fe22e843e95b7))))) (q (q (q (q (w 0x2d262cc85a512b5 0x2d3e3e7858b0fa1 0x2d76454807d120d 0x30aa5b4c50b18f9) (w 0x295c3f74b8395ee 0x1c0c0cd4a57955e 0x2822557c67f0e07 0x10a433f4b9b89fe)) (q (w 0x5144d28c569757 0x269608a806d0752 0x21d2615c48d0ac1 0x43425a4875884e) (w 0x15a41d14c558752 0xea42be4569807a 0x2936526879098c3 0x2e9a639c1150289))) (q (q (w 0xd1c33f4ba792ba 0x132c2ab4c7d8bd2 0xc6460a4c858916 0x322e1d484b4990f) (w 0xc0a5f6c10517d9 0x1b1c0714c8d822e 0x308a071c0010d46 0x3a40aa4c2381f2)) (q (w 0x30c46664c918246 0xe8c2544c3181fa 0x148c29089489937 0x20fc28f8850995b) (w 0x168c48f4cad995a 0x12ca658cb3d12be 0x201a65ac1190a52 0x1ed2674c7b70396)))) (q (q (q (w 0x6fe67481b7037e 0x38a42dc85b0ab5 0x33a608a81170236 0x157268cc50b0cf9) (w 0x2b3a68ec4850a12 0x9f42e74d1f897e 0xde2690c6210c4e 0x341a5f5c35d17d6)) (q (w 0x6540cb82b3052a 0x2f5a159c1ad0356 0x12f2683c0f111ce 0x1a2a692c0470096) (w 0xe5c48047a58f4a 0x34be29286849203 0x429285271409 0x121c23d800c9a63))) (q (q (w 0x29ee0008a7a9a67 0x1a8a106c0010419 0x400246a38002 0x1abe00086ae800b) (w 0x1ab2354c0010d51 0x437b46ad8002 0x1be600086f88def 0x99237ac0010de9)) (q (w 0x450242658002 0x600082bc940b 0x251215ec3951a3d 0x85a69ac8010986) (w 0x1d6a69bc6ad0dca 0xa1c31d4d398d8a 0x1a8c35f4d3b8526 0x34f623386268d7f)))))) (q (q (q (q (q (w 0x5c00680130ef9 0x120431b4d3f92a2 0x1abc1fc4d418bce 0x2eae2138baa9a87) (w 0x351612d802f04a9 0xa5e14c82970335 0x16140f0c1e114fd 0x1a9c3ac84ec94ff)) (q (w 0x19741e584bc89db 0x351e1d384b08eb3 0xbc2364c0050d91 0x3240714d498626) (w 0x147428d873881c7 0x3e418a8b169a97 0x353e1c38d429a9b 0x3ec6a8c4cf0955))) (q (q (w 0xc4c68b4d53872e 0x35562e986789a2f 0xbca6abc04b0791 0x1b448e4d5981fa) (w 0x357608c8a789ab7 0x357e0ac80cf02b5 0x336254ac2111529 0xe1424d4d618ba6)) (q (w 0x359632389309ac7 0xf626b3c211047d 0xe942c24d698752 0x1af608a86bc9ad7) (w 0x35846b6c645174d 0x101c20086471262 0x191c4bc4d618816 0x33d42b649319262)))) (q (q (q (w 0x3e43894cf58ade 0x1445354d6f81d2 0x190c4be4d7180aa 0x124431b86991ae7) (w 0x25e42e985d51aeb 0x9cc13682df05c2 0x19142b6895c9aef 0x174c20383c907c6)) (q (w 0x35e60e088488793 0x1440d888f71091 0x151c1e4851f00aa 0x260446d83731282) (w 0xe9432b865f0cba 0x25e4205840704ee 0x1566bb895104e6 0x13c0e081b11091))) (q (q (w 0xdcc115854700a6 0x161432b865f0cba 0x102c20382770baa 0x13e1398d7712a2) (w 0xe0a029c2731ae1 0x28cc1e4c03b01a2 0xfd43a6810b035a 0x123c0e987fd0116)) (q (w 0x824424805319e6 0x12b452281c10a8e 0x102c203887f0baa 0xb7c1708d7712a2) (w 0x13c02a83a504da 0x9dc1b988db1302 0x19744a0404f84e6 0x1924460404f809e))))) (q (q (q (q (w 0x195c32f804e80a7 0x15618a8c30809f 0x2572205c5050ab9 0x23de4bc887f8c8a) (w 0x9b4170804f0b6a 0x16e447b404f84e6 0x27842b74a45809e 0x174c13b827312ba)) (q (w 0x2fce5f9879a93c3 0x192432289e11181 0x29144bc804f1863 0x29165f0879a809f) (w 0x1f4c16e89a112e9 0x25a44a881d517c3 0x26844b44cf3809e 0xd744d5804f1aef))) (q (q (w 0x25f419c88c09af7 0x208c3fe8d19190e 0xb743e981c9039e 0xcbc6798d7b12ea) (w 0xaec2e9835d0f86 0xce63cd871b1356 0x26ac0278be112d1 0xc5c093831097c3)) (q (w 0x30c66188978990f 0xfca4e4c9c906f1 0xd844244cf38116 0x35f61088a369af7) (w 0x25426bfc79b0e1a 0xb7c2e985d51aea 0x30c4139826d05c2 0x42c30d4d7592f2)))) (q (q (q (w 0x360e6b089789b03 0x236a679c4c919e5 0x1e6c38686611afa 0x25a445285990cca) (w 0x35f64bc8c31009e 0x263a6c2c1e90481 0x265c6be89410a3e 0x360c48e86650f22)) (q (w 0x25a44bc85991aea 0x35d661888a5009e 0x26026bcc36d1af1 0x25726becd750cb6) (w 0x19642b789411676 0xd4c17f495d8ba6 0x78c4ae4d8391b6 0x84437887670476))) (q (q (w 0x199446d879b0f22 0x22942cc82bb1afa 0x35d44c0804f12d2 0x1afc038495d9862) (w 0xebc08d84b48d7f 0x25746b0891c9863 0x35864c7894092bb 0x360a6bac95d12f1)) (q (w 0x25a46bc88db0422 0x19943cd870d009e 0x196428c8d609af3 0x35e46b0c5d50d22) (w 0x25e43328791132e 0x35d42c3804f12d2 0x24742e088f69af3 0x9b411982e11af2))))))) (q (q (q (q (q (q (w 0x21fa47bcd7504e6 0x35d447b88a50b8a 0x13c6b089689af3 0x35863328791132e) (w 0x3554314866912f9 0x1f4c16e897508ce 0xd4c1bc832f03aa 0x1e5c38d87871ac2)) (q (w 0x35e448e86650f36 0x23dc45285870576 0x1c4a334c9791aea 0x23de6af8c291472) (w 0x28e6073811f1971 0x6140d4868f0355 0x28c09280bf02a2 0x64c33986a08d1f))) (q (q (w 0x3cc65c819f032a 0x1a3c3898aab0126 0x208c47b83e91472 0x7040e687fd1092) (w 0x1524203840103a6 0xb8c1708251049e 0x19a4319826d04e6 0x133461743e99aea)) (q (w 0x10041d0871301fa 0x19a62668d648803 0x35cc4bc468f82b6 0x23de1f489510d2a) (w 0x294407c84010ae5 0x100634780530ba6 0x19dc28581c51045 0x10043fe8d730ba6)))) (q (q (q (w 0x944126824f0b8a 0xfa44a888f71aea 0x359c32d88da849b 0x13c4b482bb00da) (w 0x4644cd42518de2 0x146429d88db1092 0x25042ea86910cb6 0x19a451744018cb2)) (q (w 0x196c13b827306e2 0x9de02789690802 0x944200c79b0cc9 0x170448e82770ffa) (w 0x93445282e10c6a 0x35d42c3827304da 0x21fc1f4895111ee 0x26ac4d0424d92f2))) (q (q (w 0x9de19787c284a3 0x9344c083390f21 0x25e46ba85870cca 0x35d42c38d2c8673) (w 0x8444bc824d1302 0x13c4b48339114a 0xfa603682408673 0xce619c866111b5)) (q (w 0xcbc17980fd1ac9 0x1a3e4bc82bb06f2 0x1a3a47bc7930cc9 0x25e46ba8587144a) (w 0x9042e08d5a8d1f 0x229417081e3040a 0xcbc5f082f116aa 0x1c6c3788379039e))))) (q (q (q (q (w 0x1ff4332879b0f22 0x9b418883530d1e 0x35d42c382bb04e6 0x28e6126898112f2) (w 0x208c1a48c531689 0x4c43898b55038a 0x1ff40888849026e 0x2504126898112f2)) (q (w 0x35ea389ca390672 0x2604389868f024e 0x2472347ca39049a 0x102c4328519131e) (w 0x13c4b489310a0a 0x19943c889970c6a 0x18cc0e288230b0e 0x25043fe8d7505c2))) (q (q (w 0x9cc13689790672 0xce40e989508673 0x1a3c12783150ffa 0x93e4bc80531aea) (w 0xb843328be10f21 0x9b413982e3016a 0x26044bc8d750b0e 0x93c46d835d049a)) (q (w 0x21fa05ac24d1302 0x2d44bc8d750b86 0xb8e6bf8664816b 0x93c46d80b5114a) (w 0x13c4b48d750b0e 0x2d6126898112f2 0x9160248245045d 0x1994126cc630f21)))) (q (q (q (w 0xea42cb80b50412 0x2d41048c62849f 0x13c4b483a90b2e 0x165c32c89411506) (w 0xce60278969123a 0x13c4b4824f1239 0x82451b88da849f 0x19843cd870d016a)) (q (w 0x25a448e85970cca 0x250419c8981009e 0xe5443f424f849e 0xb7c247824507da) (w 0x8bc02b826d05c2 0x13c05a8273049e 0x9160e987fc809f 0x13c26584cf12a2))) (q (q (w 0x91c4ae404f849e 0x2472027c0b5009e 0x131c26889410752 0x25e40278d64816b) (w 0x4545248d2a809f 0x1d9c63042478a3e 0x1d342bd8a54849f 0x4541ae82470a3e)) (q (w 0x119c28f854c848f 0x9ce46689e484db 0x2b5219cc35d022a 0xf2a205c3a91496) (w 0x2784452463580a2 0x1abc391838e8d1f 0x14d425f85588e27 0x79c16182408e47)))))) (q (q (q (q (q (w 0x1d360988aa483cf 0x21fe10983af11f9 0x14a47eccd11ac9 0x25e42e98d190692) (w 0x25761ab86869263 0x25440e289311045 0x131456347fd8ffa 0x10de21b84b09263)) (q (w 0x27862e983491a31 0x28e633e85031ac9 0x1ff64bc87fd1ae5 0x1562524c06d07c1) (w 0x9143fe4a4b891a 0x1ff61658628848b 0x23f2563c2cb06f1 0x23f64bc85d30d2a))) (q (q (w 0x1bd2599c5031665 0xe942584be18bfa 0x156c24684d498a7 0x104c3144c638aba) (w 0xd7c1ab86f699a3 0x33246b781549a57 0xc541d480b5123a 0x1d9c54140b5848a)) (q (w 0x25e42fb85831a5b 0x154455e81b09aab 0x1a64217863d0922 0x250405a8d5512ea) (w 0x197c330820912d2 0xd8442481270622 0x174c20385d506a6 0x2d61228315009e)))) (q (q (q (w 0x1e444d5865f1aed 0x2d605a89790cca 0x18f424881c90fa5 0x175405a89750d32) (w 0x2784411804f0ba6 0xde41978a38816b 0x562203c9790ba6 0x22418c89790cd2)) (q (w 0x22943e98c65048a 0x1c3420382cb059e 0x25e2122c97d0e36 0x236c1ae82450802) (w 0x359205ac97d016a 0x2d44ba86991666 0x25e4321897d12f2 0x2d64bc895100a6))) (q (q (w 0x35ca122c1011541 0x2d44c0895111fa 0xdc0cd40b592f2 0x16b42d1868e8803) (w 0x3272203c58712f2 0x254402785d30baa 0x1a3a027c0b50b0e 0x13c4ba859d0b52)) (q (w 0x161c4bc8407123a 0x13e4bc8053016a 0x542029cbc90f21 0x26ac56a40b58f8a) (w 0xd246548d64880f 0x25e42e981cd1046 0x25e46b988c1009e 0xe82027c9790c92))))) (q (q (q (q (w 0x44c0a245518062 0x10e4313405d80ba 0x5f41bc41138882 0x9fe13f86f682fb) (w 0x25ba2e9c6991461 0x17564a688211462 0x19a646b865b12c9 0x1a3e1fc8525173d)) (q (w 0x13be362875b09dd 0x1f4e1a4850b166d 0x279a411c69916d1 0x15ec18248498692) (w 0x230632d88c8914b 0x1a5451848db915e 0x20143ee880311fb 0x1d0a48ec7e70fea))) (q (q (w 0x1704320494180f6 0xc5450d49518bc2 0x196c46a496981ea 0x25e60f7823a92eb) (w 0x2d6a4bec4d11465 0x8c12049818596 0xc5447049e1803a 0x1cc02c4a399006)) (q (w 0x23f44084aa18146 0xcd417448fd91aa 0x9f41204abd83ca 0x2cce051805884fb) (w 0xb1616282bf0de9 0x15d22efc41b0bbd 0x86259bc5e10b82 0xe9c1d483f90dce)))) (q (q (q (w 0x2da633a8572874f 0x178464ec5c10ad9 0x356e20c86289aab 0x136c277841b19a1) (w 0x356c1fc41138226 0x45c25a445f88be 0xeac02f83dc99a3 0x357e10885829ab7)) (q (w 0xc026b0c5b50ad9 0x8411e4d65822e 0x35be64686af004e 0x230a6b9c5ed0405) (w 0x22f445f89b91ac2 0x9e602782789373 0x2a1a1a1c04f0685 0x13c52d4a87809e))) (q (q (w 0x28460278a1094b7 0x3252ec04f14b9 0x13c009400d809e 0x5e02780168027) (w 0x2eca475c04f11d5 0x13c5ed4bb3809e 0x2ff60278bfc97b7 0xf125dfc04f177d)) (q (w 0x13c61b43c5809e 0x34260278d08986f 0x31da3bbc04f0eed 0x13c6804c77809e) (w 0x33e60278cf89a03 0xaca699c04f1a65 0x13c53f42b3809e 0x13e02781e094ff)))))))) (q (q (q (q (q (q (q (w 0x7863f580c90d91 0x188430182bf0c51 0x1b2608f8742857f 0x8f26bac10b1915) (w 0x25d44ac4c439886 0x35de006878e92eb 0x20aa6bcc1370621 0xbca6bdc8110cb6)) (q (w 0x8ea6bec8d5062a 0xa5c2f74d8385fa 0x66c5de867d0862 0x361e00b8742852f) (w 0x1d9214bc349052d 0x362600680170026 0x35da6c5c0f5052d 0xbd26bbc0170026))) (q (q (w 0x5c39d4d8d83be 0x10643104d8f801a 0x31a61b78c689b23 0x36561798d9394ba) (w 0x6c26cbc36f04f1 0x494057832b8656 0x3666049803e815f 0x361a6cdc5b90ae1)) (q (w 0x1bda6c3c00d0026 0x1cf26cec331066a 0x17842ba4d9f8262 0x1a4c6ca4da18b86) (w 0x36961d584b49b47 0xda434882b70361 0x31aa15bc2790cae 0x17b433c4c6b86de)))) (q (q (q (w 0x1a546358a5d056e 0x36a61b786909b4f 0x19f404a80970bdd 0x21c425a4dab8336) (w 0x1d7a438c10b0296 0x1d7a6d6c0150016 0x5940b182790132 0x36b66d6819b032e)) (q (w 0x18846d7c5f50d21 0xade63582b69b63 0x2ef26d2c11b1b49 0x29726d9c6931b26) (w 0x7e46cd4db598d6 0xd0c16880bc9b6f 0x24c0ca819b033e 0x36ee05380bc9b73))) (q (q (w 0x9e26dec3430cf5 0x36b216cc2d305b2 0x9e26d6c85d0686 0x66c0cb809502ca) (w 0x13445254dbf8686 0x370e32d88929b83 0x9e26e2c1f91a91 0x29726e3c36b06ce)) (q (w 0x350433c86410556 0x22426a0c5e70902 0x3726449880d12d2 0x372e10e80ad00b1) (w 0x3400b80130031 0x373e0b182b29b9b 0xf826cac53b1b29 0x29443ce4dd188b2))))) (q (q (q (q (w 0x1e404480850f9e 0x374e26881588f9f 0x375624585c70c7d 0x36566c686951b29) (w 0x9e26c7c0131b1d 0x35e257ac34315ea 0xd4c0d84d798442 0x29746e38a1e9baf)) (q (w 0x4940a84dd9868e 0x47c6e74ddb80f2 0x37762688cc89b9f 0x353a657c4d1195d) (w 0x4dc3be4d4f8716 0x4c43ba4ddf8262 0x29746e38d79143e 0x200c44488b1151a))) (q (q (w 0x373a6f0c7df0fc6 0x371c6434dcf802a 0x35240f88dc6990f 0x37961b58a1e9bc7) (w 0x379e52e82a704a5 0x37a611285b904b1 0x374a6f1ca5d1bc5 0x7e42b84dd3811e)) (q (w 0x87c1128dac9bd7 0x37b623c855c9b5b 0x1aac13c4def8d32 0x17f43114df19b8e) (w 0xea44cc84b09be7 0x37d614086289333 0x5526fbc0790e7d 0x4c44834df9824e)))) (q (q (q (w 0x3744004131826e 0x215c01f40dd904e 0x2c8c4264dfb8aea 0x12c26fec10b024e) (w 0xbbc6f34dff9216 0x1c09581089bcf 0x29745604e01819e 0x298455d4ac185e6)) (q (w 0x260c62387d694c3 0x170c15d82d112da 0x4246918d0b0cbe 0x22546fe80cf1002) (w 0xea453041098436 0x37644b6884d14c3 0x29741a481090cbe 0xc42084c8871b8a))) (q (q (w 0x9641538b5d019e 0x8cc2e28d2304aa 0x2d7610d81f9112a 0x424685c65b1315) (w 0x371452e8b5d1242 0x1944443898912c2 0x42624b86470c9a 0x2312549c1f51525)) (q (w 0x2312084c6470212 0x42632381090626 0x2d7608f8125120d 0x1fb2691c4f90fd9) (w 0x9e26ecc47b090e 0x1e1c3a74c5998b2 0x380e35a8c569bfb 0x20044e1818f16b9)))))) (q (q (q (q (q (w 0x2132702c9210a92 0x121c0504e07836e 0x87c06280bd0056 0x29741a380a705a2) (w 0x24847028dd29c13 0x382e29c87ec9c0b 0x37ba706c5d31311 0x108c2ae4e0f8a72)) (q (w 0x1a5429d88f30cee 0x384e0b680b29c23 0x1fb2702c1411c09 0x28244134e158a7e) (w 0x94a70bc4e709d2 0x7e43eb87cf05a2 0x2144834e1992c2 0x2e226edcddb02a2))) (q (q (w 0x275c4b64b8980ea 0x1f5c70c8e090412 0x275e702888714ba 0x38162f085c30add) (w 0x23ac1298de71899 0x19dc52e85eb043a 0x23ae34a81f913ce 0x6c2576c34915d9)) (q (w 0x372c6f383c70896 0x313652e821d015a 0xbc26f3c2a70361 0x241c03c8de9189a) (w 0x221c6e98ddb01f2 0x275a626c1f914a2 0xbe470289830392 0x42c5ae80f9010a)))) (q (q (q (w 0x2bb441384ad189a 0x21324ebc96103f2 0x275e4eb8c4d9566 0x141c1d08b6905e1) (w 0x3e4483807911d6 0x125c4eb898b11ce 0x258452881f911be 0x297464b48eb910e)) (q (w 0x275e12c825d054a 0x2da60fc808f0b8a 0x2d746e9c07902b1 0x381c5288d15120e) (w 0x2da4475895509a6 0x221c24b8aed104e 0x23ae4b081f9095a 0xd2468ac1c5104d))) (q (q (w 0x26241788ddb9002 0x19444b081f90c9a 0x6d44134de98c8e 0x74c4004e079462) (w 0x386632b896c9c13 0x37a270dc1d312a9 0x1944326898911d6 0x1d7a475c1090c8e)) (q (w 0x1e43a14de9823e 0x7642b74e1d810a 0x3d454382f89c3f 0x7e451189d69c43) (w 0x388e155858493af 0x1a1c03185fd1a6d 0x1d243868b7280c7 0x1d2628f840a8bfb))))) (q (q (q (q (w 0x15c42b7803b03b1 0xebc10a8a788077 0x29e616b8b8883b3 0x2e2627c8509002d) (w 0x23ac69bc6471189 0x38963238b6091d7 0x372713c58512d9 0x38a606a8bc19782)) (q (w 0xe82715c1f90c8e 0x121c1a4803b0802 0x156441385b91bd6 0x1a40e2896d0fae) (w 0x1b3c53681451916 0x45428c83010e16 0x25544c481f91002 0x125c25683d109aa))) (q (q (w 0xd24413440189ce 0x269c4c581c513ce 0x4542738e2b0802 0x191c4aa89891002) (w 0x5141e98c569c5b 0x1d1c3678a6d0936 0x38ac18087050e16 0x262440081151c5a)) (q (w 0x28c468a4e2b8c8e 0x38b61ae898b0d2a 0x25544c488011c56 0x7e47144e2b8c8e) (w 0x1fb40b48b149c53 0xe943eb8b27091a 0x315c15d82cf0bea 0x1e1c53681130c42)))) (q (q (q (w 0x104c18087090e16 0x2134277840f0836 0x260c4c589b10a4e 0x5e41a489ff13ce) (w 0x191c4aa8989022a 0x345426d851909ce 0x191c71589211002 0x45463384b282d3)) (q (w 0x126c1c28dea881f 0x45418087050e8e 0x38a4207816909b7 0x24842e289891002) (w 0x255471686471c56 0x74c32389891002 0x237c4008e250c9a 0x23ac4ef810902e6))) (q (q (w 0x191c46282330c8e 0x5a607489068213 0x3812207c4591815 0x26c65b088eb83f2) (w 0x1fb24efc5091a45 0x2bf2691c52d0a6e 0x151470a4e2594ba 0x319e6338c8a9c2b)) (q (w 0x1d5a715c6550211 0xb046f94e2d80f2 0x1b2609286c89be7 0xfc41fa8445079d) (w 0x38c62fa85849c5f 0x307a719c3a915dd 0x58c4834c1f870a 0x37a60928de89c6b))))))) (q (q (q (q (q (q (w 0x8c22bfcad70afd 0xd6c4d44231854a 0x215c0cd49a98a42 0x1aae1b486aa95af) (w 0x158271bc4790fd9 0xe941f74e39890a 0x14ec2ad4e3b80b6 0x38fe0b381949c7b)) (q (w 0x38c2720c5f718c1 0xb5c1294e31874a 0x94e0448c8703ea 0x237a643c5eb0fd9) (w 0x141c3f64e438cbe 0x11641ec4e4589ee 0x305c27b87ec9c8f 0x24844e18ae70ab6))) (q (q (w 0x8541d786a49c93 0x24844e18ae6842b 0x14bc3f643af92aa 0x39244aa4ae7982e) (w 0x39241d78ae69c93 0xebe4aa89211386 0x21746f480f31b71 0xb3c3964ae78112)) (q (w 0x77c70288828e5b 0x83c1d586a49b73 0x114422a8a6a9bd3 0x1ac58344518c2a) (w 0x2c1e1be8d4e88ab 0x1f826a7c6070b09 0x2b413c4e05811a 0x46c10786b69c93)))) (q (q (q (w 0x15b46b985709c97 0x393608c884c9ae7 0x393e1cc82010ae1 0x21542d28cb310ed) (w 0x3082728c58703be 0x2cd444c4b0f961e 0x22b42d489869843 0x219c0478a229ca7)) (q (w 0x228c2d4896a9447 0xe640fd8d9a9cab 0x395e1d7884c9b37 0x25c3f684771629) (w 0x65c0cd816702c6 0x344e68983029cb3 0x220a4a8c48b12a1 0x39462d482331ca2))) (q (q (w 0x5c00680130e7d 0x257c2c8895a9cb7 0x353e1da8d4e9cbb 0x19ea533c39314cd) (w 0x284c30387ed09fe 0x39861b482789cbf 0x2b4a731c5bb1241 0x182467c4e6585aa)) (q (w 0x2743f64e678c56 0x2f2c0cb819b02ce 0x39ae32a88c49cd3 0x18da736caf104f1) (w 0x71440e4e6f8c1e 0x39ce27f867c9ce3 0x365a718c2091c61 0xea466d4d9786d2))))) (q (q (q (q (w 0x39de28589e69ceb 0x2fa73cc5b50add 0x175c5614e7b88ee 0x14e42ab4ac38cfe) (w 0x82c3568d9c9cfb 0x17b46e38e6c9cff 0x151472d4e6d8cfa 0x1d2c11c4e818a7e)) (q (w 0x3a0e29f8d888e97 0x3a1633b842311e5 0x117421f85fb15bd 0x2b7e2858dbc8bf7) (w 0x144c24180970865 0x30aa743c5eb0726 0x270c41387d70a16 0x24840dc81b5037a))) (q (q (w 0x7543eb49c392aa 0x3a2e70a8e871d13 0xba2079c0f3151d 0xe842b949c99392) (w 0x26604e82910132 0x2d9a04ec073120d 0x12fc62f4291806e 0x2d9e2dd8d4e951f)) (q (w 0x25424c0c5a91301 0x164458c49518d32 0x353e2cc8d6698bf 0x38a35fc7eb0d7d) (w 0x199c4dc40e38fd6 0x31665438c589373 0x2da26b3c00f1c25 0x16ac22a4b698632)))) (q (q (q (w 0x2be00780ae88ab 0x11426f0c3131bc1 0xc5c12944518c22 0x76608d81d884a7) (w 0xe9a308cd8d1581 0x10e421b43a78756 0x88e1118dac886f 0x29ea21cc53b1b4d)) (q (w 0xdf422f4a7b973a 0x44e5ad811286fb 0x318222fc14710e1 0x1014057458d8b1a) (w 0x39e0738dce815f 0x2b9a1bfc37f074d 0xd0c73643a7824e 0xdf65ad837c90e3))) (q (q (w 0x3052560c06d18e5 0xda45d94ae78692 0x31861ad8d5c982b 0x155e29784f70aad) (w 0x357603f80730e7d 0x350e23180651a85 0x369e2d5859b12d5 0x1fb2676cced0c6d)) (q (w 0x14bc7054dad8c2e 0x382e6348dbc9b9f 0xfcc2c284490c39 0xef411280591b96) (w 0x372e32f896c8c3b 0x209a709ce0912a9 0x3a364b48e6d839a 0x237c4aa8e091cd6)))))) (q (q (q (q (q (w 0x38363338e0c9d1f 0x3a4640081c5104e 0x3892749c07b07e5 0x17842e086370556) (w 0x122c328896112a2 0x3a3c34c8e6b110e 0x3a467488e6a9c4b 0x284458e4e959d1e)) (q (w 0x15cc23c860f0c7a 0x141c27b83a10fda 0x2bf452e83411396 0x3a5418a8d4d10c6) (w 0x389432889610bc2 0x39ac44384970d32 0x37c2307ce8f11be 0x15ca589cdc71626))) (q (q (w 0x7fc2f68b2907ce 0x373c2ac88871626 0xf9e285848d1d0e 0xd241f38cbf0261) (w 0x7140e788270fae 0x237c73581b9109a 0x19444b088011d1e 0x260c2058dca87cf)) (q (w 0x248446f898b0c1e 0x6ba58ec3e70c1f 0x59c61b8871014e 0x156423d84870fda) (w 0x1f5c2858b1d0a32 0x7140e7884d104e 0x25841f384d50372 0x125c25688010ca2)))) (q (q (q (w 0x3a3c46f8e6b110e 0x2bac664816887cf 0x134418a81271bf2 0x2c760da884c82d3) (w 0x25a44138e8f02d2 0x183c73588df07ce 0x7fc6e38c508c1f 0x3a4483865112c2)) (q (w 0x297417882f316aa 0x14a442681271636 0xf9c18a860f0a32 0x262c735888711be) (w 0x200419c898a87cf 0x3a444aa433987ce 0x20044c581150ef6 0x8a4711460f87ce))) (q (q (w 0x2ca448382e1077a 0x344a61bc5b71c9e 0x25b410885f70b2a 0x209c5388b15186e) (w 0x73c3eb81c5091a 0x213417d88a9063e 0x25843bd89550372 0x183c4c18ddb0ca2)) (q (w 0x200408a8e6b1316 0x37f43124c3787ce 0x16141d885f518ae 0x241c15d82430082) (w 0x1c7417b80ed162a 0x366c6db877107c6 0x8cc1e8896d0b66 0x258464b81f90b8a))))) (q (q (q (q (w 0x454459878c87c7 0x39640768b148b67 0x17dc2d986250576 0x13bc209841b07c6) (w 0x142c26d848d0ab2 0x7140e788270fae 0x376c61b8e2b0b8a 0x19444b0860f1306)) (q (w 0xce428c85270a4a 0x6e43bd884d12aa 0x25dc3338801022a 0xf9c1ae8e6b120a) (w 0x1c9c2ff43e39316 0x32bc71a819689b7 0x3d428583491902 0xa9c57144ef89a2))) (q (q (w 0xa2c1708dc104e2 0x28c0628033017e 0x123407480f9120e 0xa2e268808b1466) (w 0x2d9c3eb8e870fd9 0x824108896d03aa 0xd741a48e7314aa 0x221c7358b691152)) (q (w 0x25842f083e707c6 0x39b44c5851f0ca2 0x1a641d78c4c8b67 0xf444c585b312aa) (w 0x16ce1f383e30282 0x2e6c74384510fd9 0x16dc1d288270b0a 0x291c4b684b1039a)))) (q (q (q (w 0x29543d582090422 0x75408587d713ca 0x255434f851f0ef6 0x16cc559884d06ba) (w 0x19444b08b691152 0xbec1f188871cd6 0x32307c3e71316 0x6840b3809b191e)) (q (w 0x13bc0cd819716ba 0x134407a850b0692 0x13be0e487d68137 0x209c4438b690516) (w 0x16dc4b6428b8136 0x29b43d8845f1342 0xe640c7870b0e1a 0xa2c0858b5d0602))) (q (q (w 0x2acc426860f09a2 0x19444b085b31306 0xf9c1ae8e6b07c6 0x2f2c733428b9316) (w 0xd242c284511cbe 0xe944b688270b6a 0x291c258898f039a 0x29544b087ab0412)) (q (w 0x2134085865113ca 0x39ac4438ab30ef6 0x24841f3835d05f6 0x262c4aa851f0516) (w 0x1d8c70b826c87c7 0x147c73589e50f5e 0x25541f189830d3e 0x262c145892107ce)))))))))) (q (q (q (q (q (w 0x275c534855087c7 0x297222fc1f91b6e 0x12145d586370c12 0x39e42b682010742) (w 0x15462f086990b6a 0xbfc2d9cbdf0b01 0xea42cd860f8422 0x23ac2a888a912da)) (q (w 0x125c4c1865112c2 0xf9c1ae8e6b110e 0xf8c14589211316 0x904191827e8c4b) (w 0x2c1c1e9870f0d5a 0x241a13fc4990716 0x66c0b180931542 0x1f5c41380f5032e))) (q (q (w 0x126c22a84e70302 0x12c419783a504fe 0x1d1c5238a4f06f2 0x824105871b0de2) (w 0x45c3d887a90f56 0x392c4f28a550216 0x24144bb8339134e 0x2acc426835d1cd6)) (q (w 0x16ac16585fb07ce 0x262c14589210c4a 0xde40c0811284ff 0x1e1c38a81138936) (w 0x1c14384899d0e8e 0xf646a183dc8717 0x1e2c08943d38b56 0x1cac398871b0e8e)))) (q (q (q (w 0x12bc58383d30e66 0xb2c2d581170236 0x5ec19181608227 0xde436280cd0da6) (w 0xe2c38a8387160e 0xc046f4870b133a 0x17ec13f85250226 0x25dc33385ab0596)) (q (w 0xf8c2a4835d120a 0x24841f386251566 0x126a066c98b0516 0x200419c84010bfa) (w 0xe8401889d7139e 0x25b46db8a69070a 0x38ac0fc85870b26 0x19444b080cd1152))) (q (q (w 0x25dc24b86670c4a 0x262c1f3835d1cd6 0xf8c2a4828b1242 0x15bc1778da2819b) (w 0x25842f08afd1a52 0x385432b896d0b1e 0x221c34985871a82 0x196c4d488de8227)) (q (w 0x139c6b14161819a 0x1c146718d550e8e 0x8442c78a9712c2 0x44c426865712da) (w 0x39ac066865b11be 0x385463441139242 0x170457e8d4114ba 0x2d8413fc693110e))))) (q (q (q (q (w 0x584177c84d0517 0x248473580cd1306 0x46408a8e5682c3 0xce629d8db28647) (w 0x225c4b0827f1099 0x12cc3a9870d0ca2 0x237c34981610646 0x39ac06689830cb6)) (q (w 0x46417741619242 0x2484735865b11be 0x365c348427f819a 0x1484689884d0bea) (w 0x196c46f8bb5110e 0x146432b896d1cd6 0x2482177c0cd0d26 0x270c426428b8516))) (q (q (w 0x9fc177828b070f 0x58432b896d0422 0x196c46f86930226 0x44e73580cd1306) (w 0x263a0b0c59b1c31 0x25b41d482110d6a 0x196c46f81610cae 0x364c57e4161819a)) (q (w 0x19446308961109a 0x195c4b683a90422 0x221c08981610a32 0x260c32d88df0d26) (w 0x22a2089ce6b019a 0x39ac4c181131362 0x5865be86788227 0x9fe066865b11bd)))) (q (q (q (w 0xa2e4aa86950645 0x1fb462c80b1196d 0x19f421881670bda 0xd24745819b032e) (w 0x139c274882701ea 0x165470c42ef910e 0x25847458e6c8647 0x33408c884d0ca2)) (q (w 0x11dc60081aa8717 0xf8e0458bcb0152 0x17b417082a9196d 0x1f5c1f1867d1cb2) (w 0x209c07a834903aa 0x19444b0838b039a 0x2134085861f1cd6 0xa2c08a88010232))) (w 0x44c066892104fe 0x517 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1819512527466668073),(1,170982581846071),(2,1769950938648330244),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(20,130868728892618215167950853),(21,6789194545579405975685),(25,8154397711225463095432),(29,8560320691077555454101),(39,1040433780048076967),(41,207266465431607),(42,68916630855267512113897604),(46,10330568516986596392967),(48,89464348029139843910148101),(49,34894767842419992852672233953620146715634396372998),(76,71335072920921964058747021),(77,626465669372162098575539642488),(78,5645361291824506896504),(87,8191286701271551254663),(89,68010157743384189075587206),(90,68915560935096889872924820),(102,9372085466126713790484),(110,702645112807268373),(113,15717068780757343856017412),(115,8191345248066774179987),(121,8117414155484079988869),(132,6235476935654773530676),(136,69824827088921),(137,9334592994830807900180),(152,824246153117728888),(171,564565947324812474808181899412),(176,140754468577468),(180,68009493768698770599649400),(185,1491011),(187,1013428127148531847),(190,1441185968840482837),(199,7969898764534845481093),(223,86871888756833),(236,463918594536169479),(237,1031445275242733716),(238,77380661380308926490812592),(240,16321605477540953281576964),(243,10920940921525658525704),(247,10773348927599370608644),(257,810742502202318980),(258,1026915284316102788),(259,1026919682631049348),(262,2150190453584585897409895756611588),(266,463918594066137095),(267,10847144907794660253702),(268,10847144912193109417990),(273,5132021624519178293435735890624566),(275,7010591510958125006983),(277,819750800968704134),(278,1035927981531660455),(279,1035923583082487942),(280,1035927981732978822),(290,8449599696438547423365),(291,4685936918815998140441),(294,1697914241036107814),(295,15237506058024617959497),(296,1860056472676524094),(297,567031852584698718711627063441),(305,1044961021658767556),(306,1769972931565568044),(310,106390158108042179981795401),(313,572008833883758614),(315,1441255793130659888),(316,102266259734690),(318,89464532510089730620424200),(319,9334592981086778081300),(325,626448439190436671116244344852),(326,1067467472507117710),(327,71335183677941553137254565),(328,108313439338637),(331,77078356079875580388155540),(345,549711874340248885204465402004),(347,633902377990552182424973074582),(350,9335083949321189236937),(351,61151911480016112704235382378603331625),(354,14610330271413866733609),(364,1085469776657326242),(369,4686017987458655248425),(375,2843689416621207032126734530508711039089746005),(391,959377233696465029),(401,1148483883261304873),(402,1891545932383084570),(405,67103426485186169287098510),(412,631425893485978639896442847391),(417,1139514621251829917),(423,1135011022027194523),(445,990910129817165977),(446,8276134276314787336632057165553712),(447,2150158273491089243907087965470759),(448,887298196832829572),(449,896305396087570564),(451,9445872463314487607368),(455,11953940565911115702276),(464,954875284611965060),(465,1026932878649892996),(467,5131994374424140835062396730089526),(470,9445818456959310438553),(471,77380587223975882106929176),(472,12027736546106405347334),(482,8449622213886123122823),(483,1035945575865450695),(484,7342691439533838475398),(485,1035941177416278150),(486,1035945575462789254),(487,1035945575865442438),(489,3657476037802967013552518815928230494878187526),(500,89464347903039054343864345),(508,15053020595190753755202),(510,923326993851793540),(513,932334193106534532),(515,1860056472676524126),(516,986377388634980484),(517,4685981958111276752969),(518,119860593524899),(519,12102005474083973177412),(526,129661279064764051601522700),(535,1139543212715417820),(539,188022327484495),(540,5172640919135053159598590325416086),(541,1612345848116158543),(543,15237582624165011775561),(545,1031445275444158665),(552,8818584112558756847766),(554,12101573059248096878609),(559,5132024103726016680109886097760425),(562,64079746868077093224218708),(591,4401810305995681375456423547379846),(621,12064675088394053337134),(622,1891563526716874778),(624,1139543212245655772),(630,2150173130585465956269840052797468),(631,9664659485),(673,9298163434072474353694),(680,5132046386646723875508227581321378),(683,77380587521267891393134751),(692,1049450876786745509),(703,4685968447862754230310),(710,13208364209366677250121),(720,125351909728297),(729,1400676665629655078),(743,307042076661112988414421516332),(745,1139543211976859805),(746,77379738772829882695811100),(751,13429788191944442880044),(759,1080994217999302828),(760,1135039063399170237),(761,1135037413527748780),(765,38387564205347329960124464),(767,13503521126143398363182),(768,13503584177088541343790),(769,13503584176538181550126),(770,163286000001062),(775,3837386676580274069545),(776,7047484998005965422740),(780,1144046262788341934),(781,1540300898059345942),(782,345766766337638047989723710908615548272775),(794,1035941177416278159),(820,125352782102582),(839,8276168942867201437864657812996155),(849,1751936540138848260),(850,391851654179504150),(851,14352044320389790793794),(852,1787965337157812228),(853,9408839379524156366998),(854,1823994134176776196),(855,1842008532686258180),(856,129757943210053),(857,4685909895568966598711),(859,423386197419933718),(860,14499618272979467206722),(861,3547445),(862,1860034478551121945),(863,21761550277852453192908804),(865,3350793),(866,14794766178158820032578),(868,9297875169613139968124),(869,3350807),(871,3514649),(872,3547417),(874,3318043),(875,3547421),(877,3350817),(878,3252517),(881,3252519),(883,3350823),(885,3449129),(886,3481897),(887,2695465),(888,3547433),(889,14942340130748496445506),(890,1783483730447679532),(891,1819512527466643500),(892,1842030525603495980),(894,3416373),(895,3449141),(896,8412562077158187901096),(897,72544293960510362747117716),(899,3449143),(902,3547447),(904,3350847),(905,247613398103503846055725809668),(909,3547457),(910,3187015),(912,3252549),(913,8302025743299115614367),(914,3219821),(918,38387564200843729929641992),(919,3481929),(920,3514697),(922,3318109),(923,8301940157860812103828),(924,14610298737421724516418),(925,756685010740740136),(926,1026900988382969956),(927,900800198816596040),(928,954843394345042004),(929,1134987379439861884),(931,3416405),(932,4685981958111478079561),(933,12654682629889404993544),(934,959367336615452819),(936,77078319244940828349309135),(938,1143994578694602878),(939,1080944183911415920),(940,67103352950438944727810182),(942,963850593599782998),(943,819735405523927094),(945,3514721),(946,1035908187637710950),(947,3383655),(948,3449191),(949,3481959),(954,684627416702812184),(955,5192923329041194566386265514852509),(957,572010484828921878),(958,1008886589873487968),(963,3481969),(964,9445818456959444779215),(967,810728206269186100),(969,3449209),(970,1139534415280119956),(974,657604719426961424),(975,77380587593325485431103688),(977,68009752131199995640766599),(978,314470926191642825358326612016),(979,1026930674324283433),(988,572010484828921881),(989,8892362091552025682056),(993,1441221703773904944),(994,8412544059460069523593),(999,6678482547141717557264),(1001,76472970819332340091953300),(1008,7674633757517367353480),(1013,548888),(1014,119860593524856),(1022,13577312604388730732585),(1028,7674633757517367419025),(1033,991299),(1034,8892362091551219982469),(1041,9335137994716411764893),(1046,9335065929424987136153),(1047,711649014467035166),(1051,8449599696438547783828),(1052,689133764974657566),(1060,9408979012007419617437),(1065,1139534415078301844),(1067,138554573168781),(1069,1153045214430691535),(1071,7268841412844082880644),(1072,8449599694788474871961),(1073,824242854582845560),(1074,9445818456959310536905),(1076,815235655193903188),(1078,188026622558295),(1080,626466878998967003451604852893),(1082,995412079304810661),(1084,9445818456959444779153),(1086,12101681162682389569604),(1087,108203325431501441642864647),(1088,1031445275377049801),(1090,1031441426146336915),(1092,824258248953725061),(1094,9408924968811891458255),(1098,1031424932129874068),(1099,170430141227039),(1106,93695846661227923003334678),(1112,846777347407683732),(1120,100617394569268),(1125,1148541614803345562),(1126,210560637919254),(1133,98964502659124),(1139,1031425481885687956),(1141,1139543212245295273),(1142,66525352976425),(1143,1153060608734363821),(1145,9445872508401713119436),(1147,28253823080),(1149,72846082639502610793832584),(1150,77078355872688551347273756),(1151,125358553636948),(1152,65289853509024612403519621),(1153,15302557817),(1155,80273342496888),(1157,8486403092793753395252),(1158,981901280825409620),(1159,8855473082259450224692),(1166,45943830283361617287807000),(1176,8302025743298780012703),(1184,76169742915970285777748092),(1192,9335137994716411928752),(1198,210015244632123),(1204,1139511323186667673),(1210,123153758814262),(1212,49187358565167906820731697376048496644),(1214,8301940140817106763921),(1216,1657391190910001193),(1223,1540287703718486089),(1224,828761848849604741),(1225,1720444882952577055),(1226,118761551700173),(1227,3383639),(1228,31435871762645741338132488),(1229,31133308234815862091358230),(1230,3383607),(1231,154485544902678),(1232,1720444884228038718),(1233,8412616104406569263134),(1234,31133049917338538830143508),(1235,572008835561537558),(1236,53332152868895),(1237,3383679),(1238,6936791010669057171596),(1239,7822108621017824526366),(1240,9335137968324374102101),(1241,1013428127551529110),(1242,972894630990479493),(1243,972894630990749829),(1244,76471790025011701868167220),(1245,8744711522236567945300),(1246,977347095474798616),(1247,1013430876867518665),(1248,977365239832772680),(1250,3137913),(1251,990910679572979865),(1252,2287666510257906286612),(1253,1153060609002873052),(1254,8006643616846426308648),(1255,833265447134494760),(1256,977365238222061640),(1257,118209580613684),(1258,8191327264457945718919),(1259,76473118411300978417803400),(1260,1139543212447015108),(1261,9408979020804116619421),(1262,1013428677710029001),(1263,1013431426018943096),(1264,10920940892388331790341),(1265,8191327264457543114887),(1266,210015244501047),(1267,1148557008301686972),(1268,8412724170455587283040),(1269,689132662241525788),(1270,6789217056979600720008),(1271,8117540287063462060180),(1272,163281637924902),(1273,8892371076208741654664),(1274,139100838273117),(1275,7379386762146062336052),(1276,8523301086745796616327),(1277,70126220906302428560302276),(1278,689132664657707060),(1279,9335137994716412084412),(1280,9371635122109512581172),(1281,8855126288044705611828),(1282,262470492037476332793191841836),(1283,59848580340445931772117127),(1284,1153060607593193629),(1285,1139529467276009620),(1286,833250047327371304),(1287,6825997952930667626524),(1288,105015844151461),(1289,9445872508949925167261),(1290,8855464059666629992472),(1291,8892267487367984693388),(1292,1153060607123431581),(1293,1139511872942481556),(1294,1139527816062607517),(1295,7010591510958125162646),(1296,1031427680908943508),(1297,8560118005452340666440),(1298,21542936680),(1299,1013430877136019610),(1300,8302007728899599098006),(1301,77380587593335931865440464),(1302,77380587521269540660576461),(1303,9445881507353825247391),(1304,1153060607928737949),(1305,7969898747490334834833),(1306,125354527137816),(1307,170432825581606),(1308,9297992278594801811480),(1309,9371954918370892693659),(1310,628941247698974383220349649038),(1311,8892362086054467592393),(1312,1044961021927170212),(1313,10604445793),(1314,207262103035942),(1315,3449175),(1316,99135754491495030840434713),(1317,8302034753247350694033),(1318,207264250781766),(1319,3449161),(1320,1031423831812808851),(1321,210560637919270),(1322,572008833883758630),(1323,900803498021822473),(1324,1031425481885720733),(1325,9298240004618901356740),(1326,1139514621721690274),(1327,31435539689723368883929156),(1328,572013783363952671),(1329,1540300898059345990),(1330,1139531116677685405),(1331,1139538264443166921),(1332,1139538264443166884),(1333,76774980719648479999344782),(1334,3514711),(1335,2810167),(1336,846777897163399315),(1337,69825297047590),(1338,188570405363750),(1339,257515709381291302889053274120),(1340,6383334645262242160775),(1341,115457101750651048077934636),(1342,7379454319985005109257),(1343,71939646596761015184359593),(1344,99136086609449551411879944),(1345,27649843304),(1346,99135754459968184181399577),(1347,851279847053607069),(1348,999920078253449373),(1349,1148538865956675741),(1350,101167217877140),(1351,1139534415213011077),(1352,756683907134595081),(1353,1139538264442904745),(1354,93695551328666361425813529),(1355,1396163716931960863),(1356,1044961021926867077),(1357,227059285286982),(1358,8117414156583860076691),(1359,7674638263315883761806),(1361,716158662482231443),(1362,959354142341644435),(1363,1080949675764555804),(1364,4868332964281059952613237246247048),(1365,7674552683927042113669),(1366,594278926303840326245927731336),(1367,633901773527669423098173825172),(1368,8892267485169498333326),(1369,69824827285535),(1370,8117553784115361456276),(1371,7010478906672111837326),(1372,999886538451083406),(1373,210015244443679),(1374,1387137825308483604),(1375,1139534415078695060),(1376,84628017435285879810891796),(1377,42540427859497473290610255070610833456),(1378,1720444883154165815),(1379,1441214007326769193),(1380,10957834394281592782856),(1381,89464347903039054343880729),(1382,89464679944432381115809817),(1383,1139534415280120004),(1384,99136086640974748803276808),(1385,7674638264415529607304),(1386,1720444884228038750),(1387,76171182140351089174880404),(1388,8117414164280441471121),(1389,13208364209366676987945),(1390,71937838568131166416920721),(1391,9445872500151751557277),(1392,72846340934460285912645768),(1394,9445746396616225038537),(1395,1139511872942481561),(1396,9445818456959042117839),(1397,972878684850667653),(1398,9334881263145278742681),(1399,13208440776058035019846),(1400,855787295844065437),(1401,846777897163235461),(1402,626464157218722869561510830228),(1403,1035937873579024425),(1404,138552693194873),(1405,16913170553),(1406,1153060609002873020),(1407,8855473099851636269140),(1408,8855401035659521876039),(1409,855771350442295391),(1410,972894630655205529),(1411,262470492295739760873408970758),(1412,1067447680156934276),(1413,8302021240249378193558),(1414,99135754491495030840434705),(1415,1080989266169765993),(1416,31133049917342388060471318),(1417,549700692145365843257385468049),(1419,1031425481885515909),(1420,111225861386506744800010288),(1421,8191183131675536384150),(1422,10604183581),(1423,8117414159882394960005),(1424,77078356133923176916386005),(1425,69824827088918),(1426,8855121781692070961176),(1427,71939277553794800009076881),(1428,1139538264442970285),(1429,972894627433619589),(1430,99136086640974748803473425),(1431,101717040627753),(1432,1139534415078531225),(1433,59847953106111429574983815),(1434,1080973869852729385),(1435,9335137994714801275044),(1436,968391031027835033),(1437,13208332683068834390054),(1438,1026930674324349033),(1439,8412670170691841892436),(1440,1080990362527146085),(1441,138553766936697),(1442,16913301625),(1443,77380144799411771899838671),(1444,1035953266741813289),(1445,125356406153316),(1446,15302295673),(1447,8486529173794392449040),(1448,1031442526463664276),(1449,860283745827127432),(1450,103366442524805),(1451,4685981958661636284457),(1452,15302557780),(1453,1657386792460812336),(1454,716156463525953656),(1455,968373436358566035),(1456,15301804117),(1457,1867988),(1458,1026918033095172228),(1459,1085494517682479270),(1460,76473007604734096521314457),(1461,1067478469435760805),(1462,1153060607123488925),(1463,13208337187766832390185),(1464,1148557009039925468),(1465,1396185709312139289),(1466,65289669037080275546341511),(1467,125358687854678),(1468,14429388902),(1469,1139529467276206237),(1471,1139529467276402889),(1472,1004420928095117432),(1473,1035937876733272169),(1474,1144034165945630846),(1475,14429438072),(1476,1013431426018943123),(1477,227057674731582),(1478,120960776314901),(1479,1026932878649893005),(1480,68916889244802979571605661),(1481,990910129817329812),(1482,7969961827575153287318),(1483,15301845112),(1484,16913301624),(1485,1153060607526084765),(1486,210015244607582),(1487,210015244501051),(1488,99135754491495030974652441),(1489,108312969494662),(1490,68916630846242718391238756),(1491,1026940575633997924),(1492,76170185763930494244798588),(1494,3088713),(1495,990909029164687517),(1496,76170591758970140203647124),(1497,77380587593307341140115618),(1498,1148557009375109293),(1499,66800715437450194964250757),(1500,8892262985418564313228),(1501,8154420226473410658320),(1502,1148557009375428796),(1503,65894390187793823386845316),(1504,626452369822956665761119772693),(1505,1139527815861141661),(1506,981902380337037398),(1507,14228062309),(1508,227057674731575),(1509,1139532215585316984),(1510,227053312335894),(1511,210022760964190),(1512,999917878961037335),(1513,1085487370991116408),(1514,8412688192242478907524),(1515,8412688192242479177875),(1516,8892262976071775912072),(1517,8412697195593711812805),(1518,170432825581590),(1519,2941239),(1520,119688342123810798424244268),(1521,8855446076609772716231),(1522,959366236432547868),(1523,8892267488467496321164),(1524,139653278580861),(1525,571990141716267030),(1526,7859209291242790887558),(1527,70125667467947571359654023),(1528,972894630655205523),(1529,207266465112102),(1530,8117490733720443977873),(1531,1153060609002741965),(1532,7674638264415529607308),(1533,8892267488468435869836),(1534,7859141737249185743005),(1535,6493970066010503446663),(1537,8412548563055132721192),(1538,170427993546777),(1539,1067478469435760772),(1540,12101960372664677203976),(1541,12101960385859286540356),(1542,13577312605488242302993),(1543,936845489248256133),(1544,727939573918184966781059522583),(1545,62871669684270893469147278),(1546,5192928284428313454026564494966943),(1547,9445746394416597770399),(1548,1035945575395221638),(1549,188031454339142),(1550,9335065929974743072916),(1551,1044961018638082117),(1552,8855337967673156640840),(1553,7969822201690033627269),(1554,1860043277261791305),(1555,7969822189595405648007),(1556,7969822189595405721735),(1557,9445746396616225005713),(1558,1049447026616762533),(1559,972878684850651271),(1560,1540287703248461831),(1561,8412544059460069523588),(1562,7674638263315883761800),(1564,98967321780264),(1565,1085495068914524333),(1566,8855193826645483528232),(1567,227055460081686),(1568,6789108968389319204997),(1569,6004063715513162776193889242218504),(1570,1031448024491663561),(1571,314470925933311835585707712529),(1572,1013430876867567764),(1573,227054990180374),(1575,1035925232349929606),(1577,188029843783767),(1578,12618036865012607426579),(1579,1540278906014588953),(1580,77075699505508196780597405),(1581,13577312605488242360361),(1582,120960776315013),(1583,111225861422538290866479152),(1584,391851654179504159),(1585,633893310382813301946463748241),(1586,170434436251703),(1587,3800421132488084480022),(1588,9445881516150320652447),(1589,9445881505701805940886),(1590,1013430876733087897),(1591,8117540287063193264261),(1592,1148557009039925461),(1593,10330568524683177787400),(1594,7969898764534040174742),(1595,631422264494694302494345109649),(1596,4464580488032411901977),(1597,8892253978219175354504),(1598,9445872508950931742893),(1599,9445818456959444811921),(1601,1031427680908771461),(1602,77380144799411771899814089),(1603,9335119980317432725624),(1604,8301967182757513912470),(1605,1540287703248609302),(1606,1396163716931960851),(1608,7969961814929628668051),(1609,13909313446075121041416),(1610,1144046262788145329),(1612,9445881516150522241214),(1613,68916889244805179399897220),(1614,1085497267937943748),(1615,1031445275242299525),(1616,1031443076219478164),(1617,9445881514501254660255),(1618,9445881514500046700703),(1619,9445881516149314142367),(1620,1139540462392541341),(1621,1697904892972556313),(1622,1144031963700273247),(1623,8301940140817106763911),(1624,1080989268317249641),(1625,1139543212447015076),(1626,1540300897387995167),(1628,6789163011584847675537),(1629,118761551667348),(1630,72846488539946319787458735),(1632,210015244632119),(1633,1720444884228038711),(1634,8302007727800557535380),(1635,1080994217999245484),(1637,8191327264457945768071),(1638,959367887847719065),(1639,238052790689814),(1640,1540278906014588947),(1641,911200341589544638912590905392),(1642,8191210140077684539527),(1643,572013783833567273),(1644,1062977070777934025),(1645,38387195238940657773371433),(1646,7969880750134456926341),(1647,3800421130838347161622),(1648,1720444884026638391),(1649,1148557009375502556),(1650,1031441426146468004),(1651,1139528917520589001),(1652,215421516141055859897210675204),(1653,1139529467276009625),(1654,42540184510209612712206304548660781252),(1655,1139528917520195737),(1656,1013430876934635615),(1657,70125630574459423940616337),(1658,8707908163810620702888),(1659,10604380257),(1660,9335115471767049879709),(1661,206716307120201),(1662,981897982155882520),(1663,959366236768223379),(1664,1013429776953188487),(1665,1080990362527146057),(1666,1860034479021023257),(1667,65289853472986468395065491),(1668,9445872497404113436834),(1669,12281954424),(1670,7859218300091782865044),(1671,554661822953447979522647556241),(1672,227057674674207),(1673,4058752127205888016406),(1674,10469965849),(1675,959367338091946117),(1676,1139540463197847709),(1677,968391031363379333),(1678,9445818456959444689053),(1679,1139534415213011140),(1680,500916249433740747871160036878566971506754),(1681,1148541615004549240),(1682,999917878961578119),(1683,8892344050210917433480),(1685,1819524075560099884),(1686,24093073512),(1687,1720444884026613847),(1688,2576128491667288936085707345477676),(1689,1013429776952729733),(1690,977398225181523992),(1691,12080291892),(1692,12876304794493026664514),(1693,8892402627796626940069),(1694,111225344864159682557190192),(1695,1008926177124515936),(1696,633901773564580917398637813922),(1698,8560118009301034123397),(1699,1540282755446333513),(1700,846777347407683748),(1701,119687567288493311217205314),(1702,1031424932129742981),(1703,89464975227449398050234376),(1704,8117526769666905809044),(1705,990909029500002437),(1707,963883583378350217),(1708,959370087072440473),(1709,99135754523020228232028167),(1710,7379386760500889067592),(1711,108202919607636518030991401),(1712,1085497268072390852),(1714,1396163717401862163),(1715,8302021208908934307984),(1716,99135754595085519656919108),(1717,1071984270166507591),(1718,1026940575633997945),(1719,556753465871342752221904209435695251767302),(1720,76774980796214072717860999),(1721,76473118411307575420452996),(1722,1540314092601532489),(1723,981897982156111924),(1724,7010591510957722427527),(1725,85770363125788),(1726,67706782689426603701436470),(1727,1697926885419704361),(1728,1540314094212227159),(1729,732891937652792580756763607063),(1730,89464347812967061796225029),(1731,1135026966690889852),(1732,1035947774888738918),(1733,77078356079875580388155545),(1734,101167217795220),(1735,981897982156013608),(1736,111225344864159681416372293),(1738,631425893485978620105233522836),(1739,1148522919883980959),(1740,59243416400319521383055493),(1742,1819512527668027438),(1743,68915523942520203527618660),(1744,9335137994714465509540),(1746,1540278906215915527),(1747,1080990361453142057),(1748,9445881514501053210783),(1749,626470203840285489743646589073),(1750,9408915957763271942264),(1751,1153061707239112815),(1752,7464560636521141041260732609265744),(1753,631425893485965129097560735903),(1754,5192928284427612468744563471933590),(1755,1040457421158785193),(1756,1139536611148849264),(1757,6494042131301458346120),(1758,9445872497402972487837),(1759,626464157218677831915835392145),(1760,8302034753246343667857),(1761,140199007273000),(1762,1031427681043259561),(1763,860288145685758111),(1764,76470756885714495001133084),(1765,12281905254),(1766,981897982155915292),(1767,1013432525396369528),(1768,12102005421855090442248),(1769,7969822195092963901575),(1770,77380144857960215047700649),(1771,999886538518151231),(1772,1013429776952729720),(1774,8301940157861751627911),(1775,8264965591174996852832),(1776,453140764507470868012605882392),(1777,626455392838612595821153370271),(1778,6789226074075533926550),(1779,8191151602079024464014),(1781,1044961020786155689),(1782,9445818456959444811983),(1783,9335137992517187502287),(1785,13577375657532561621039),(1786,111225344837124887364870181),(1787,60452526669359389095264328),(1788,7969822202789947973780),(1789,5111761501465224958596606862622853),(1791,103371643980143588660666420),(1792,7822243731756700311687),(1793,31435871731111196889497625),(1794,7674750854406885073041),(1795,9445872500152220975135),(1796,10201530465),(1797,5192928284428313593659592614863005),(1798,9335137992514435522680),(1799,9335137992517053178015),(1800,77078356133923176916418719),(1801,15033630840),(1802,1148540514217484408),(1804,17113743462),(1805,15033368601),(1806,9297920205609078169724),(1807,70126147101307336494710916),(1808,55617266207344130883035289),(1811,8781695123062088728678),(1812,626466877560057903210029555733),(1813,761166618121920597),(1814,72541784865505680842326128),(1815,574473699433001609407595872390),(1816,1044962114592628775),(1817,108203546837467422882717769),(1818,5866771765802279403640),(1819,8892344073304957091960),(1820,9445818456959310561485),(1821,8560226109437797523465),(1822,9445881507354093748383),(1823,8117553768172308562060),(1824,108203546837467972772749385),(1825,15503130678),(1826,1139534415615606904),(1827,12102005421855090458692),(1828,6862963503626974257287),(1830,711634717661126679),(1831,1044961021121699973),(1832,1139500324043431977),(1833,9372026945722454581353),(1834,8855473075661977755750),(1836,4462627821525167708099084052209784),(1837,981897982156275784),(1838,8855473108647326589028),(1840,9408699760789754757279),(1841,1085495618804056136),(1842,8892267488468435869832),(1844,626459926494867554373492441208),(1845,12080578645),(1846,10469965921),(1847,77380144848956864553672879),(1848,123155772080153),(1849,1139540462795194525),(1850,38387195238940657974698025),(1851,1148557008301424797),(1852,1085497268072390820),(1853,7637857349764979458184),(1854,77379554481080115717071007),(1855,17613609734229285804599059595764219908),(1856,9408843892472384053320),(1857,77077507507122496574054502),(1858,9445872508401713119441),(1859,9335083938325132976273),(1860,9664659553),(1861,5172640915810285686630989559693409),(1862,9334876759544912871521),(1865,70125667467947571359719559)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2745295,get4 s2745295 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2745295 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d741a480f51905 0xbbe27482ef104e 0x33435b82111c31 0xf8e2ca823a8717) (w 0x7c36181d500e1 0x126c11f823b06fa 0x1c243a386ed0f0e 0x84418182150e0a)) (q (w 0xc8c177865712da 0x74c400865112c2 0x148428e851b109a 0x24840668e6b0716) (w 0xa2c08988a90596 0x7141d7407184fe 0x255434a8a31104e 0x39ac0668071042b))) (q (q (w 0xbbe0dc88008517 0x255434a828b070d 0x2d82038c0cd00e2 0x2da4704428b96d2) (w 0x2484443865112c2 0x33410a80711cd6 0x221c14542159cd6 0x1c410a884d05de)) (q (w 0x332038ce6b1242 0x38540d542158cb6 0x26b40b180970172 0x54c039807f120e) (w 0x209c3eb834901ea 0x134c05cc1cd03aa 0xf4424b84ad0a92 0x200408c884d0216)))) (q (q (q (w 0x10e45b0428b822a 0x464426828b12aa 0x221c085821511be 0x44c30f80cd1cd6) (w 0xd244fa421580e2 0x1d8441387fd0a9a 0x1d3c4cb81cd0f0e 0xc8e23385ab0966)) (q (w 0x3d417b820116c1 0x2e44138b5d0692 0xc8c290884d039a 0x152426981d31002) (w 0x3347358497095a 0x854089807107a2 0x266c70c40b99152 0x9fc454821500e2))) (q (q (w 0x269470c4215819a 0x33413f88a900e2 0x15bc33a855a8647 0x2c5c100814b05ee) (w 0x195c5ae85cd01f2 0xf444438b610872 0x844630437d8d2a 0x213432b896d0752)) (q (w 0x1464191880106fa 0x9fc05c8955042a 0x187c0668e6b1152 0x386205cc0710226) (w 0x1c405c8e2b0b26 0x1c606689770226 0x164c4b0845f12d9 0x2e61e885870b3e))))) (q (q (q (q (w 0x3360e681d30fb9 0x82453182bb0e95 0x11445b383b10c76 0x1dc43f6871d086a) (w 0x158c2bb85af14ce 0x17041e885e10c3e 0x294c345411397a6 0x25b41088cdb0af2)) (q (w 0x269c08d810b0226 0x2acc426851f06ba 0x44e2f08e7311be 0x1fb45b3820914a9) (w 0x17041ae851f14ce 0x8f210ac5e11ce6 0x8544b682110c0a 0x38c011801d0226))) (q (q (w 0x50403881790692 0xd744d3811b05ca 0x8e74688df0a3e 0xe84289842b0335) (w 0x39d44b685b50ada 0x125c2f080231242 0x6c413834901aa 0xb940a081cd01c6)) (q (w 0xd744d380710236 0x8e746851f11be 0x28f40d480591c69 0x25417082a7054a) (w 0x2a423b80bf018a 0x44e0458e870fda 0x16ac1f086ef13c1 0x1f5c089892108ce)))) (q (q (q (w 0x1a7c16581d51736 0x9400e80231306 0x73441380e30036 0x42c08d884d16c2) (w 0x237c1ae89a71566 0x50473582e51d1a 0x25544c5851f1c12 0x8e03884ad1152)) (q (w 0x1c02012c5f515b5 0xc7c17940e38682 0x35406e83490cb6 0x44e0118e6b00e2) (w 0x145415384df0d21 0x17842e08d410c72 0x297430689db1396 0x54a10ac69315fa))) (q (q (w 0x195c011427f80fe 0x2540548e7a8647 0x8046cc43879cd2 0x29c0d88b5d0732) (w 0x22c1c38c5906de 0x221c74581d50fae 0x237c4d4884d0692 0x1c406a8e6b0cb6)) (q (w 0xea414586a4870f 0xe1c490428b8422 0x237c191896d0516 0x22a45b081130cb6) (w 0x255473680231cd6 0x44e58383d28047 0xa2e10883a91c05 0x2c42191c47b0ab9)))))) (q (q (q (q (q (w 0xa9c31f43878422 0x1c0c68c438b9a12 0x1a641a4850b07a7 0x49c05a43e79462) (w 0x379c53540b5862a 0x39146e787888803 0x12146e744318a0e 0x10c621885610ab6)) (q (w 0x231221ccdcf0ab9 0x374070850b1412 0x38601180711002 0x365433c814b1b69) (w 0x153c58d445f8a76 0x218c1798a5d09c2 0x126644383151a9a 0x237c10885b3146d))) (q (q (w 0xea422f898b0932 0x1544218896d0b36 0x35424b8e6b0bc2 0x2d84454888700e2) (w 0x8c2a483af07a2 0xdf2218c0e10282 0x1fb21bec0230a76 0x17ac04f843908f6)) (q (w 0xbdc33f819b0402 0x2b7c1a48b9b04ce 0x102a22fc8870a16 0x25b458d84998a32) (w 0x49c179865f14ba 0x44a24dc887062a 0xc043448525095e 0x265c4d58a4f1b4a)))) (q (q (q (w 0x5f438a8719133a 0x44e24d88df06ba 0x17ec22f882701b2 0x16ac735837d1316) (w 0xebc21889830596 0x8c2a4807101aa 0x2d84454890512ee 0x1a42070c0e10282)) (q (w 0x381c011437d854e 0x38673580e1109a 0x3a1c72c87a30fd9 0x9e468081cf0fae) (w 0x59c0b18165120e 0xd242858887032e 0x6c424c896c875f 0x221c0988dc70cbe))) (q (q (w 0x10c45b988de8863 0x90405686e9133a 0x1b42d5890704f2 0x65c490816302ca) (w 0x8040dc884d075e 0xd2417b81e303fe 0x35440080dd0a16 0x262c5b0888700e2)) (q (w 0x260c45482cb0d2a 0x39ac01180e10d32 0x27845c586e8875f 0x10c62d589a719d2) (w 0x1c2204cc5ed0131 0x175c18087fd0f0e 0x33a43eb857308d6 0x6c1008093006e))))) (q (q (q (q (w 0x16ac0bc82e5120a 0x7456489e088bf 0x32467484af160e 0x1640a78ae68933) (w 0x1f5c3978b2c8937 0x12c25a80c50e9e 0x16ac2aa849b074a 0x27a24dc6991306)) (q (w 0x54c2ac80bb084a 0x335415384990936 0x241c02080ad0452 0x26413c845f16ba) (w 0x66c5b08887092e 0xd240cb816502c6 0x16ac2fd850b01aa 0x248421885250a32))) (q (q (w 0xd74559884d0136 0x5e41d7896911be 0x260c1658e6b05ca 0x25dc48288a90d32) (w 0x38434a898b00e2 0x12641c340998046 0x149404c896d03b2 0x24842d585fb0862)) (q (w 0x2acc1ae884d0136 0x1c40bc896911be 0x1a544c5890512ee 0x1a644c188a90596) (w 0x39ac172802301c2 0x2c41154099875e 0x11441da84570b0a 0x241c6b3801708e6)))) (q (q (q (w 0x2d746e7897d195e 0x5a42db8e4f14ce 0x2ee4d0896c8137 0x5f438a89ab0136) (w 0x3540b488df06ba 0x44a04dc8a90596 0x26c49085ab0bf6 0x2d84482897701aa)) (q (w 0x22a416586951316 0x8c07086991306 0x209c06c83af1cd6 0x209c58e80710132) (w 0x123c70240238132 0x77412482f68133 0x262c5de86931796 0x37446f87b90692))) (q (q (w 0x3544e783131002 0x38ac2c3823300e2 0x24844aa89770046 0x239c5b0409b9cd6) (w 0x8c03880d50136 0x195c4c5409b9cd6 0xc4c46f87b901b3 0x25b411989cf1002)) (q (w 0x8c71589610b12 0xb0437c40e192ee 0x28840704113858e 0x3544e780dd0692) (w 0x386011823300e2 0x39b20b4ca5d05e5 0x26c4c180e11436 0x255403880d51cd6))))))) (q (q (q (q (q (q (w 0x23144d880228137 0x273c5e040e18caa 0x258473580b903f2 0x26c07089830b3e) (w 0x8cc03880d5092e 0x26e4bb80231c56 0x142c7068e2907a5 0x37404d834901aa)) (q (w 0x8c1198e6b139e 0x35450d417d80e2 0x7660be8e6b00e2 0x260c05c87371241) (w 0x5f40ec80dd01c2 0x125c715809b1cd6 0x25dc011807101aa 0x1c63d388988047))) (q (q (w 0x2d24450858b1145 0x227c2cc894c8137 0x16442cc88a68173 0x227c2d4895281bb) (w 0x1c42d188a081c3 0x30f461040718f4e 0x394442a417d966a 0x2fcc718868a83b3)) (q (w 0x26ac4cb851f14c6 0x155c5d341dd8f22 0x297430686368493 0x1a4c10a8afd0916) (w 0x6844be42158bc2 0x65c0cd809f1b82 0x27e07a83490a16 0x772011c6470045)))) (q (q (q (w 0xa3c73c41a186ba 0xb061de8382851f 0x1dda1c3c9e91299 0x187c6dc85e10a16) (w 0x162c3fc43af8d32 0x27cc0b443d38fee 0x297433d4431811e 0x168c2c5891888bf)) (q (w 0x245c2cb895a8933 0x71441544998932 0x134e32b888e8937 0x18244f98d5714fd) (w 0x2d0472e44e984e2 0x207c2ce88248a2b 0x230c2c888be8a9f 0x24622abc6490aa3))) (q (q (w 0x25822bcc91f0b22 0x167e462858f8ca6 0x132c6b980391839 0x16be2db83951482) (w 0x16d42f0828f13fd 0x17f623d85588b67 0x2c7a302c6090c7d 0xe545208d730072)) (q (w 0x22ba312c5110b6e 0x23bc33b46a58c92 0x22dc1ca88b48d6b 0x19143248b4d1372) (w 0x202c28887408d87 0x1b4e00a800b0022 0x1b0a377c649116d 0x1cf2361c6650b52))))) (q (q (q (q (w 0x197c35246f98ca6 0x16b436147019c86 0x19243f346c38cca 0x1a6434989588e0b) (w 0x1b0e3618c388e1f 0x66a38ec4cb1855 0x2fa393c0930202 0x67e0b3819f1a66)) (q (w 0x1cae29c80a90361 0x141e27b85071219 0x312397c5b71481 0x2a40d88733888e) (w 0x17ac1cd85728e6f 0x351414982068e8f 0x14343f6420784aa 0xa9c13c425589f6))) (q (q (w 0x1d2e2dc858e8527 0x37323a7c4630c41 0x20723b0c4fb0a1a 0x2a623b8c51103a6) (w 0x142c40c478b83f6 0x1244302478d8a06 0x1ea634c8dbd05ba 0x1bda0cfc093033d)) (q (w 0x107237bc3330676 0xe262ec838908c6 0x1d3a20ec52509b9 0x176669783f90bb2) (w 0x13723a7c41f0745 0x1bcc69884f302be 0x367423186d50e6a 0x19f42eb8df30c52)))) (q (q (q (w 0xcbc19a833106ee 0x13920afc0230cce 0x1d459943318a5e 0xcbc1bb8cd2866b) (w 0x137632f87e886ef 0xc146b2806318e5 0x1c3436889ab0756 0x33ec3cd87911956)) (q (w 0x18e08a82fb02e6 0x73c40787a90f7d 0x1e342de8859038a 0x230c0e981c51176) (w 0x8c324835d00c6 0x2322182c2330aee 0x13ce32483ab8cae 0x12341fa4305860a))) (q (q (w 0x2d343df84cb072a 0x74c02d81cf1176 0x16fc68286cd18e6 0x192445b88b506ba) (w 0x1c04011830509e6 0x13ce077878e860b 0x1b362468cf11791 0x22ec3c688c90996)) (q (w 0x22dc0e981c50cae 0x19c45a87bf0046 0x31cc32488911582 0x1b0c3cd87910da2) (w 0x1c042bb8023060a 0xc160778a9c80cf 0x89457a80ef120d 0x2a4c3c58585043e)))))) (q (q (q (q (q (w 0x12d44b085f5074a 0x221c28186530d0e 0x1ec43a58827109a 0xd74385870d14da) (w 0x19c5ee81b9038a 0x243225ac701022a 0x12d449a46c388f6 0x30fa25ac02300ce)) (q (w 0x12d470d46d5822a 0x195c49c44b580ce 0x19c25a80d88e6b 0x25842dc8256896b) (w 0x23123a5c65303c6 0x163a25ac067096a 0x1b3c56089210b5e 0x22a401189350e16))) (q (q (w 0x16bc5ee80d88b5f 0x12d43808e1b022a 0x19c46244b580ce 0x2b144024067896a) (w 0x1f9c3248800896b 0x28da033c0670b5f 0x233a367cbdd1822 0x197c40847a98cbe)) (q (w 0x20de26588369123 0x224a459c64912a9 0x5c1c048ef8cbe 0xe7c1cd840d0026) (w 0x266e5ed84a892fb 0x24d24d2c65f11a9 0xb4c10349a78c92 0x24c0b18740840f)))) (q (q (q (w 0x2d324d4c1970336 0x2a224d8c50309c2 0x35ac62b49b98a22 0x30c04b87ed0c2a) (w 0x2a4c57a82d1014e 0x1444443858f0b72 0x213428c89b91bb2 0x1ec43858a6d1576)) (q (w 0x24d44138bdd0e1a 0x4540e787d70046 0x1f5c6df821f12aa 0x1ec455d884d039e) (w 0x144408a8bdd0e1a 0x221c4138023126a 0x2f743858a6d0966 0x1c2c536861b022a))) (q (q (w 0x185608a864917ba 0x50c11c820f1cfd 0x1c245f586ed05ce 0x260c4548bdd0596) (w 0x35430a864912ee 0x36c17d8173022a 0x81a06bc0d701be 0xebc6de8777043e)) (q (w 0x186a06fc5bd0d32 0x16cc2c74143822a 0x29b40a1895501be 0x209c2888bdd0e16) (w 0x35c3248887126a 0x35e08a802301b6 0xd7467d8d050f21 0x74c55f88ba81b7))))) (q (q (q (q (w 0x22dc06a80db116a 0x138206dc8c30046 0x50c45d80df8a06 0x2d34180870b14da) (w 0xd7401188b7022a 0xc7406b88c501b6 0x19e38082fb00ce 0x262a06bc5111b55)) (q (w 0x36e03386570c92 0xae2103c6571055 0x87c16880a706de 0xeaa107cdbf0c26) (w 0x35da033c0db00ce 0xd3211cc4fb0a1a 0xc405f42b98652 0xd361d1831d806e))) (q (q (w 0x1b3a1d5c2810b9d 0x3921d7c6f50dc6 0x3963f586a30d8e 0x18a431385dd17c1) (w 0xb1639c82c508c6 0x16ba00ec01d01c9 0x78425940e580ce 0x16be288820e83c3)) (q (w 0x15842eb84590ff9 0x133425245b38cee 0x49c55d88408bbb 0x12541d283348c27) (w 0x156422c841f07b2 0x18561c283d1015e 0x1872363c0a3017d 0xaec3a5461d8b7e)))) (q (q (q (w 0x1c6c35d837905d2 0x12541688d708d9f 0x2bc2ac858504ae 0x14642fa85b90e8e) (w 0x194c4f2868712c2 0x133428182e903c6 0x262c1ae86cf0f62 0xcc2371c8df044a)) (q (w 0x3141928dd902ba 0x1b843eb82650146 0x85c15d82cf058e 0x1c5c51b8379053e) (w 0x1bec37e86ff133a 0x8cc28185770dc6 0xd74020898312ee 0x213430e898b11be))) (q (q (w 0xcdc3678753196a 0x237c413822506ba 0x534324898b120e 0x35407580fb01ee) (w 0x1e5418d80e5099a 0x57607284cd0cbe 0x1d1c05784950ab1 0x27944b0807b0a32)) (q (w 0x78c61481591356 0x272442687150ca6 0x22a416581b506f2 0x209c1ae83371ba6) (w 0x262c4c188df120e 0x3ac07d80f70c92 0x1e54266850301aa 0x394266865f02ba)))))))) (q (q (q (q (q (q (q (w 0x133430a84a282bb 0xa7e19a83a51836 0xa7c163c1c90f7d 0x1e443cc89970e62) (w 0x187445a8cfb0b4e 0xc6c11288c3099a 0x3ec3c780f7029a 0x22bc559883301d6)) (q (w 0xb1a0a6c8c9118a 0x1334281814d1852 0x3ec3c7802313d6 0x2acc41980e501d6) (w 0x197c0ae88c9115e 0x53607284cd0f2a 0x209a0aec649120d 0x5740928649163a))) (q (q (w 0x1e5407580fb01ee 0xa7e0a680e5099a 0x3074163c39f1699 0x47c092878f01f6) (w 0x22bc2668ab31066 0x53414f88c9118a 0x22ea0a6c65f01ca 0x2b3a0a6c14d1166)) (q (w 0x3400b840d0702 0x216c3cf84850026 0x133428183ad0ac2 0x3940a6829f8d32) (w 0xa7c07243259166 0x5360a683251176 0x8c0a686ef1269 0x3dc2888aae864b)))) (q (q (q (w 0xed42db83f08663 0x205c26783950116 0x19ec273876104da 0x128a1d6cb6d0f6a) (w 0x182c31c461589f6 0x338c2f085c30ec2 0x17842da828e8c3b 0x1f442348918851f)) (q (w 0x6a451d81b08c73 0x329a367c0a70e6e 0x267444b436986d2 0x1f5c03489208dc3) (w 0x99c13583708dc7 0x1bb61b78d0886e3 0x2b6a37ec3a919bd 0x172c1c546ff97be))) (q (q (w 0x182c26586570d22 0x11e4281888d0a6e 0x172e1088b3a8717 0x2554380c6451295) (w 0x1c5e2a28c688e13 0x259239bc47d0f99 0xf4666474b8c8a 0x1dde32d87e88ea7)) (q (w 0xc5402a87531839 0xbd23a9c0fd099a 0x1e5426584a916d6 0x35b23cfcc710a06) (w 0xce41c581711196 0xe2e5fb85031432 0xe2c446c64510ed 0xc7c071879f01e2))))) (q (q (q (q (w 0x38e17d874b0282 0x19a21c5c31f0f3d 0x1e7e07186698c8a 0x34fa459c6491175) (w 0x326a4e1c4fb0a1a 0x232c0b8800901e2 0x28645fb83391ada 0x1d2c281845f04e2)) (q (w 0x3754306874a8013 0x140c22f82d30012 0x1d2c29b8dee8013 0x2e3c0ca460d8a06) (w 0x133c5bf49c98952 0x31b467582b8939f 0x133428189e71196 0x276e266885a8573))) (q (q (w 0x257a2bccd030af1 0x33c08349e98c8a 0x27d623c8e7c93e7 0x19ea51dc5031395) (w 0x165448c4a538a06 0x228a54ccda7123e 0x2a6445388990b26 0x2a7632d88d09533)) (q (w 0x3982550c59b0515 0x3a0a557cca70e2e 0xda46c44abb8a8a 0x36cc63484fb1766) (w 0x2fdc43d88bf1576 0x99c16a8c1286d3 0x2d607e80b49577 0x22f450c81cd103d)))) (q (q (q (w 0x2b2632486451296 0x304a571c4cf0949 0x1c5c60a4ae78152 0x133c7494b07994e) (w 0x10f426d83b09623 0xbfc531857b0542 0x186c1ae811b0d16 0x3dc57142ff8a3e)) (q (w 0x7864f081e08763 0x10f607b851115c5 0x74c0e687f7103e 0x265c4d582fe89b7) (w 0xa54609468b933a 0x2c1c403499d8186 0x20ac40786d30ec2 0x278628881c1039a))) (q (q (w 0x2c423e82d51339 0x1d844038bbb14ba 0x7340ea880f0da6 0x144401186670382) (w 0x272c3248afd0a1a 0xb5413c46d39592 0x298e4e58ac8933b 0x7243e6847d1575)) (q (w 0x29740da88410162 0x14344e1881d1166 0x1b4c4398a630a22 0x1eca058cac915fa) (w 0x230a369c7dd0396 0xb2c4f44a638c92 0x2c1e1d48a4c9593 0x195c57188a31132)))))) (q (q (q (q (q (w 0x22b440687e501ee 0x2b8c2e58816962b 0x195c07e8d7b1042 0x286440f882b0fba) (w 0x19943c88767169a 0x175c6d84b1d961e 0x19dc37685190a96 0x229c4568831162a)) (q (w 0x7040e68b1d10aa 0x19943cb878703a6 0x208258ac0b1161e 0x1a4432b85f515b6) (w 0x35ec165837906a6 0x20ac40388250a8a 0x7343b0880d103e 0x1c6c58a85110382))) (q (q (w 0x19943c887670f36 0x2b6e19780b1161e 0x2c564068a191871 0x2d44034b1d839a) (w 0x2d3450c88110fba 0x2c744f482cb0f86 0x2b6c0e981c1039a 0x19943cd871b065e)) (q (w 0x228256dc0b1161e 0xcc44124b1f8c8a 0x116414643318ffe 0x1ff42f788070152) (w 0x10b42888bbb0ec2 0xcc433c867b0bae 0x74c0e081cd03aa 0x19943cb87870cce)))) (q (q (q (w 0x54a146cb1f161e 0x133c04580331b02 0x205c3ee80a908b2 0x1d84136854d100e) (w 0xcc627385111776 0xa360588adb0519 0xfb2216c6571041 0x22c1fa45ef8116)) (q (w 0x133c2514adb899e 0x185c6d44b2d872a 0x2864531461794ba 0x39525a0c1cd104a) (w 0x2da606e8b498cae 0x344a5a0c0b11681 0x309445a4b6b8422 0x144432b8ae3117e))) (q (q (w 0x192446489eb101e 0x16a433287910046 0x20ac288867696db 0x18a42fa85d70d22) (w 0x2db428c854b18b6 0xd4c3cb8787039a 0x19943cd871b06f2 0x1c1419782cb0b52)) (q (w 0x119c6fa4b6d83a6 0x7c35486bf0dea 0x353c618823b191a 0x195c1aa88210422) (w 0x202c13c8d7b053a 0x28641a383411056 0x1fac0ea81cd16da 0x265c378870d03a6))))) (q (q (q (q (w 0x1e6c38d83790f22 0x1e5c3c38b5b065e 0x2d6e2d482cb0cca 0x22d469e865f121d) (w 0x22bc4f5851115c6 0x1e1c0118649101e 0x1c6c5ad87c30f2e 0xb2c2d486650f36)) (q (w 0x2c419781cd162a 0x101c4104b6d9682 0x2db450c88110cbe 0x2d6c3e1851f0f22) (w 0x16a4332879b0e36 0xcbc0e68b150596 0x2b543fc4b6d9682 0x2db43ee8a1901ca))) (q (q (w 0x1e444d58b5b0a3e 0x73458a85a90cca 0x328256acb4103a6 0x7344124b15899e) (w 0x23725a0c67b0a22 0x28643124b5b8cbe 0x2b540588b408c4b 0xb84155837c9683)) (q (w 0xdf60e6880c85c3 0x304a5b6c67b0a22 0x17b417087fd08b2 0x2a433c85450bae) (w 0x1d845dd882b100e 0x19ec33385110a1a 0x2db40e081cd03aa 0x2c433287970f0e)))) (q (q (q (w 0xb865a08ad5051a 0x2c41708b691ca5 0x20841d8891885c3 0x18943fc43ad875a) (w 0x119c1d687ef0fba 0x2b0c2eb85f70ffa 0xb2c3cb87870cfe 0x19943cc876303aa)) (q (w 0x7340e9851f0b52 0x18964368152875b 0x74c0e683310759 0x265c3b181c103aa) (w 0x16a433287910f32 0x2d04170851f163a 0xa36333828d15aa 0x84412642e18e02))) (q (q (w 0x24544a686650752 0x235445988610cae 0x227c0e287f50cb6 0x256417080b101c2) (w 0x28644594331851a 0xa3419883ad903a 0x151430b88b28663 0x270c40e81b51082)) (q (w 0x21cc4ac83310a22 0xa344594331851a 0x1464205894c8c2f 0x49c0d889150cbe) (w 0x1fd43e680a710c2 0xd840e281c91082 0x1f0c1bc88d506a6 0x1c0430b8a5d144a))))))) (q (q (q (q (q (q (w 0xcc419780e110e6 0x227c05889530596 0x2b0e14683ad051a 0x253428c840b13a1) (w 0xc5432f81b102aa 0x1f3405480fd024e 0x7140e488410fea 0xde446a835306c2)) (q (w 0x207430b8a250f86 0xb2c56185111386 0x227c011832f0662 0x2c4146895301c2) (w 0xd4c65288408663 0x7ba1b0c379036a 0x1bd411d86dd003e 0x7be2fc82111a9e))) (q (q (w 0xccc0f786571299 0x196c46a83610676 0x1bc43c386230bea 0x253c3cd87970e36) (w 0xb842b186650596 0x254c070889f0c92 0x270c33c85d70162 0x256433d8511103a)) (q (w 0x2daa0f7c28d0662 0x35456043618bee 0x16dc2b3891505ee 0x12dc10483a50b0a) (w 0x3412181c1150606 0x188c2fa83030d06 0x1e6c368870d0bae 0x1e5c3c38791132e)))) (q (q (q (w 0x4541b0894d0cca 0xe541da85ee8607 0x2814231891513a2 0x7240bd87cd083a) (w 0x1c6c1bc833b0666 0x253c478879b0f26 0x25343328459086a 0xb2c6f987fd18be)) (q (w 0xd8447b878486c3 0xb2c1ae83030fea 0x3f46be43038bae 0xd840e287f486c3) (w 0x139c4e186790606 0x8c32488bb0cf6 0x254c0f7833101c2 0xb84146889f0162))) (q (q (w 0x312058c28d075a 0x25c039801308fa 0x66c18281670e76 0x38607b819701e6) (w 0x3ce2888103052d 0x2b8a0f7cd3909e1 0x542146c9251402 0x1c0c654429780e6)) (q (w 0xd3425442e18a22 0x36fc5fd80a7012e 0x21443ed851101ee 0x266a181c82b111e) (w 0x1f6c181848908fa 0x14440e081d515c6 0x22d2181c82b01ee 0x2e744bf433195c6))))) (q (q (q (q (w 0x59c57189c8869b 0x704181885107fe 0xc0e41580f70a22 0x2aea1b0c98112e5) (w 0xb5465e43ad814e 0x7ac5e188c8896f 0x25a45a541eb83c6 0x259428f89e511ae)) (q (w 0x207c2a480b10d26 0x1e444d58645039a 0x136c3d344f18cca 0x13c63228b1f09e2) (w 0x191427881d30fed 0x207c0798b4a89e3 0x1524058869f039a 0x35ca278c64509e2))) (q (q (w 0x159e1ca88611aa6 0x2a041ec8065071d 0x97c2e745ef88ce 0x17bc1d482bf0c06) (w 0x1a9c35c871f0ef2 0x97e2338d210ba2 0x97a15fc39515b5 0x1e1c3cc873111da)) (q (w 0x12aa12fc6650f2e 0x19bc2b345ef81ee 0x161c0be83950ada 0x175c0f185728bf3) (w 0x2c343148241070a 0x1c7a166c2cd00d6 0x14442f746178d46 0x20ac2f7c395099e)))) (q (q (q (w 0x78c73c4683924a 0x1a9e32b896a8d47 0x3dc6df85b5096d 0x223c42887db12e2) (w 0x22d236ec5e11056 0x195c45146f58c92 0x49439f47038752 0x10f4412471f8362)) (q (w 0x21861ca8c9c8f4f 0xd24147898f1145 0x265c27882d501c2 0x2b8c44c86650f22) (w 0x144407b8dbf014e 0x20c40e6880d10aa 0x25ce0ea87bd0382 0x25cc34f87031499))) (q (q (w 0x144407b8ae31132 0x19942a480b1101a 0x351c0f74703839a 0x16d40d0889083df) (w 0x22461d4882b1042 0x16d40d0865f1069 0x1b3a4b9c851108a 0x21c46e3897f85aa)) (q (w 0xa3c18d887b0fa2 0x1784654834b0692 0x12cc085815112e6 0xea402d889101ee) (w 0x7bc20b83d907c2 0x8c25686670a9a 0x1e643b18731132e 0x1fac0ea81cd0382)))))) (q (q (q (q (q (w 0x1a4c1a684f103a6 0x1e444d585490162 0x1a8c120428f8cca 0x12c41d483d51042) (w 0x1bc44158b9f0002 0x26ac1a689970f36 0xdfa20bc6650f22 0x36fc14e85ff19c2)) (q (w 0x39e443d8639108a 0x411f824103c6 0xea41ea86dd173e 0xd342f0879b0de2) (w 0x116433287911356 0x3dc3bf846108b6 0x118437984170962 0x7044cb828f08b6))) (q (q (w 0x74c3f581d5039a 0xd3427885e10e06 0x26ac2a480b10d26 0x2242000c6650f22) (w 0x1e444cb84b1039a 0x11f45c2428f8cca 0xdfe36e87db0912 0x39e446c89691215)) (q (w 0x1b9c10c823b03c6 0x7842ff8abd0f02 0x279453d835f06ea 0x1bc414786890d0a) (w 0x74c4d5879b0d76 0x263c1fb85e10382 0x265c25884b30086 0xdfc021c6650f22)))) (q (q (q (w 0x13c400084d9131e 0x7043328791132e 0x1a4c38181d5039a 0x105a000c5490162) (w 0x10d423080430de6 0x14443b0854d1056 0x1e643b1800109ce 0x1c0c0e987eb039a)) (q (w 0x1a4c1a684f10bc2 0x1e444d585490162 0x357436740018cca 0xb540938aa51b8e) (w 0x3dc6df88cf04ce 0x20ec3e3868b0a22 0x4492881710ce 0x7043328791095a))) (q (q (w 0x2c434981d5039a 0x13c42f088610a92 0x293458086a68003 0x12b4000869f0f4e) (w 0x73433285490162 0xa046c183648003 0x1c9438885df04c2 0x263c30187790f02)) (q (w 0xde41fb82a30966 0x139c20d837703de 0x119c69e854d0ffa 0x7340e080230cce) (w 0x10e16581d30fd6 0x1bd20f0cb2d102d 0x175c0f7c67d0692 0x1e1c4c080430ffa))))) (q (q (q (q (w 0x265c3cc87630f2e 0x1e6c38d86f10f22 0x3a0438f42618cca 0x7bc33885eb060a) (w 0xdbc13084591556 0x20ec3e38dbf014e 0x10c0ea81c110ce 0x152430f869f0d02)) (q (w 0x1d8c3cb87871302 0x1bc43c889970f32 0x158c332879b0e36 0xe546a841ef81ee) (w 0x78407b81ef04c3 0x1a7c3408043039a 0x26042a480b10c3e 0x1e5c3c387030002))) (q (q (w 0x1e444cb87990ec6 0x19943cd871b0de2 0x32820f0c4f10ac6 0x11dc04584cf0066) (w 0x2eec40388170152 0x10c0f085110ec2 0x187c4c0869f0d02 0x2c433387030002)) (q (w 0x1c6c27885630a92 0x1e444cb879b0de2 0x1e5c3c387990ec6 0x7540e681c10cca) (w 0x78608187048003 0x12b41e884d71416 0x74c0e687dd0a92 0x7bc43087ee83df)))) (q (q (q (w 0x76a0f7c1d30bc2 0x10c3f781e10a22 0x7bc34f87ff0d02 0x43f287fb0fba) (w 0x13c42b185490162 0x265c3cd86f10e36 0x1e1c3cc87630f22 0x7340e986650f2e)) (q (w 0x314318856c8003 0xf7c1ec805b070a 0x36fc1d480a705aa 0x26e428880f706fe) (w 0x1a0c415888f0fb6 0x12b434985e1195a 0x10b2021c51f0a32 0x97c20c83d90752))) (q (q (w 0x158c40688250ffa 0x1e5c3c387990e62 0x146c28e851f0cca 0x6c46ba88a283c3) (w 0x36fc053836f0cae 0x144442a88310f7a 0x35d44b541ef81ee 0x29c1b786570362)) (q (w 0x220c42587d51b7e 0xd242e68cf484bf 0x32a432b834b051f 0x7bc12f87fd0bae) (w 0xf440f0851101ee 0x1e444cb80230cce 0x1a7c28c87970f0e 0x754000854b0086))))))))) (q (q (q (q (q (q (q (q (w 0x1e6439881c1039a 0x152405884f10cca 0x84464686be83c3 0x6c4108c311a9e) (w 0x2bc20183b51022 0x17d43b08b270cb6 0xb2c62d8885165a 0x201c41288170f6a)) (q (w 0x1bc4386880d1016 0x1e1c3c889970f36 0x32a200dc6650f2e 0x175c1338657051e) (w 0x20ec3e387fd1b7e 0x2cb444c891f10ce 0x78400d851101ee 0x152405880430d3e))) (q (q (w 0x1e1c3cc873109e2 0x7040e986650f2e 0x152c28c81d5039a 0xd24382401b8002) (w 0x1ffc3fe85d71952 0x1f943ee88050d26 0x428f854b0036 0x1e5c3c381d3039a)) (q (w 0x62a480b10cca 0x16b40e68cd9102d 0x1784000858706fa 0x19246e4401b89e2) (w 0x382021c1791566 0x29c16a8cf50692 0x7543de8dbf04ce 0x76445680431062)))) (q (q (q (w 0x3dc2a480b10d26 0x161c2f0801b0a22 0x396a021c4f10002 0x18ec1a4847d1ce6) (w 0x99c16a860919ea 0x75441d87c71b7e 0xe6c02185ad0382 0x3dc1308b830ada)) (q (w 0x13c42f0801b0a22 0x17e400081d90b0e 0x427885490162 0x392021c0cd0037) (w 0x12b45c184d716f6 0x15242f0804319b2 0x6c000858709e2 0x3745a4869e8037))) (q (q (w 0x42a480b10036 0x235c32f895a8003 0x10e32b83688037 0x22d44338e811b65) (w 0x3860e68302819b 0x20cc0e68a19100d 0x784583804283c3 0x19943c886e101c2)) (q (w 0x1a4c07040438c92 0x2646df40438086 0x20ac3ed851101ee 0x1b840e681d510a2) (w 0x266349888f124a 0x33419883191a19 0x2fdc0e689e113d6 0x3360f080010046))))) (q (q (q (q (w 0x1b8406689e10519 0x8c02180990c92 0x10e33287910002 0x33607b88091b7d) (w 0x10c070c0530cc9 0x3094322801a8087 0x6e02186650f22 0x78641d83b1100d)) (q (w 0x7be408843d119d 0x1f1c40b80f71971 0x97c2678c7484bf 0x7be0f78317024e) (w 0x7bc403851103c1 0x6c0e081cd03aa 0x205a00dc0010086 0x10e43387c7019a))) (q (q (w 0x245a066c86d02a1 0x19244f5425f8c8a 0xa3e0938cb8851b 0x39c20181250565) (w 0x2f422380930312 0x1f8405382d11552 0x1f540448dbf01ae 0x212c0ea851101ee)) (q (w 0x35e2a48883104a 0x242c10789e51191 0x2164419880f0f7e 0x109401580a08547) (w 0x87c04480bd018a 0x208413380a705a2 0x286c0b487b5100e 0x192415183191b1a)))) (q (q (q (w 0x1e444d58a4d0752 0x35c233854d09ce 0x6c1e881c1039a 0x19943cc87630002) (w 0x3f45a6402b83aa 0xa3c403402b8056 0x332147c8110f6a 0x1e444cb8cf70112)) (q (w 0xa8e1d38cb8819b 0xa8c3e0865f0fa1 0x1534273828f019a 0x7543cc876308ce) (w 0x3343248a0c819b 0x41198a4d0752 0x4ac6298334819b 0x20443da88070442))) (q (q (w 0x3ec07580f70032 0x73406b81d5019a 0x41e881c10056 0x6c3328791132e) (w 0x133c04786248037 0x734146800104be 0x19943c889970046 0x29fc4b8401b8036)) (q (w 0x272c1d283a90c5a 0x99c13887e1149a 0x1f6c07b80891b7e 0x170c67188511056) (w 0x18fa015c61f1b72 0x11f430582dd0d26 0x14443b08bbb1056 0xae2e186670056)))))) (q (q (q (q (q (w 0xd7432481dd1bfd 0x23ac0e081d50056 0x1e444cb80010b86 0x7341e8801b0cca) (w 0x33618c8a1a8057 0x275a06bc8251186 0xa3604483190b72 0xb563da880f1042)) (q (w 0x83c2dc81a11191 0x216441987bf1216 0x29341d482d5019a 0x35c233854d09ce) (w 0x7040ea864913d6 0x401181cd0056 0x6c33287990ec6 0x197c45f402b87a2))) (q (q (w 0x265c4c78649115e 0x447586650f22 0x1f420d0c02b0036 0xa8c3e043038546) (w 0x3dc151434d906a 0x212c3ea83170a22 0x62151c8dd104a 0x94c07d80eb0442)) (q (w 0x283c40387b5051e 0x94e11988111016 0x161416882b50d9d 0x16bc0448dbf074e) (w 0x23643e085b90446 0x88e07b885d106a 0xc5c32f83031089 0x29341d283a90446)))) (q (q (q (w 0x1534273825301ee 0x7040ea82a308ce 0x12b401581cd0342 0x1e643b180010a92) (w 0xfd2015c01b0cca 0xe54267808f0b8a 0x2eec16e861c8343 0x1a0c04c8ce30a22)) (q (w 0x199c30f81d505fe 0x6c01581cd0002 0x1c343c889971356 0x68204cc6650f36) (w 0x14442a6881708b2 0x11dc6e6422389ce 0x133c0d084830c2a 0x94e40b87b5072a))) (q (q (w 0x100c092821d0669 0x111c222809301ce 0x29c1688aa9017a 0x10c3e380891b7e) (w 0x94c07b826110ce 0x70411181e103aa 0x42a481cd0132 0x6c33287990ec6)) (q (w 0x7bc0f040438056 0x7040e681d50446 0x1d8c00d802b0086 0x6e00086650f32) (w 0x233a015ca1d103d 0x16344b34043912a 0x191442140998ba2 0xae18c802a83c3))))) (q (q (q (q (w 0xbd20f7c6ed0d21 0x191446b42238632 0xc6450e880684c3 0x2872151c833039a) (w 0xac45e42ff8632 0x432481cd0c8a 0x1b0466880048057 0xf641ef802100de)) (q (w 0x863f583a91862 0x21643df820f117d 0x8416a8511019a 0x1e443cc89970e62) (w 0x7340ea89eb0cca 0x8c01586490546 0x14840a080010466 0x20aa015c01b0a96))) (q (q (w 0xc6450e806f839a 0x401586491192 0xd32015c01b0a3e 0xa3c2888a1d1182) (w 0x28340e681d513d6 0x8cc011802b0c92 0x6c290851f0002 0xc6421e880e8037)) (q (w 0xbfc40b402b9a1a 0x27ac01580cd916a 0x40118649039a 0xea4655401b8036) (w 0x83e3498e0a8057 0x3cc08183491441 0x74c0e687e70fba 0x12d400d80010c92)))) (q (q (q (w 0x6c33287911356 0xe541f740f383a6 0x17144eb42a38b8a 0xbfe32287f685ab) (w 0xc0e079801b0eed 0x1fba18bc0f10ee9 0xe141ca805b1332 0x7e42e18da113ae)) (q (w 0x1f9c18986450fee 0x3cc3f480010c92 0x1fe21a6c01b0ffe 0x1fa41a683658cbe) (w 0xbfa1a6c01b01e6 0x7543d9808d05aa 0xd94189840b0fde 0x1f9c1818805069a))) (q (q (w 0x6c3f480010c92 0x6c38242d581e6 0x37846bc83168607 0xdb418183131a2e) (w 0x147c29088050fbe 0x1fa4000866705aa 0x287200dc0f30036 0x192445f40f38626)) (q (w 0xc0e6e38d7885ab 0xfc200dc1d30035 0x23c44283950582 0x1cbc0ef878b099e) (w 0x3f451184308583 0xd363708790862f 0xc5a1b2c64512b5 0x1ffa18bc31907a2))))))) (q (q (q (q (q (q (w 0x275a1b4c7f90b22 0x1ffc18c8a511c5a 0x29446fb89d686db 0xdb42d387ef0632) (w 0x14460c43778b0e 0x23c2478ab107e6 0x12641e98b4f099e 0x17bc37a40518b0e)) (q (w 0x165c382800104a6 0x75402881cd05aa 0x12b4000801b03a6 0x4256805111d6) (w 0x1460ea81d30036 0x182453f83a50d65 0x147c2888cf904e2 0x2a4c32488c9101e))) (q (q (w 0x2d3432b85e11b72 0x187c00d85870002 0x94e02886a5039a 0x287406685a3103d) (w 0xb942c38319062e 0x94c47582ff11d6 0x40e981cd00a2 0x273c00940cd8036)) (q (w 0x18541f88445079e 0xe54267808f0342 0x205c2d388248343 0x15e40d0836884a7) (w 0x1e9a18bc5870a2a 0x73465884db0b3a 0x35c2d3833086d3 0x94c28880f70c92)))) (q (q (q (w 0xda43c582c106ee 0x74c18b81cd0b0e 0x12b4000801b019a 0x1e2c397837681af) (w 0x35c0728a1503f2 0x12b406681d3062e 0x33600d85870002 0x35e22f82d30c09)) (q (w 0x287c169cd791b3d 0xc4c63e845f1b8e 0x8845d281688663 0x86e68b83130436) (w 0x88645f85971169 0x146066865f00a1 0x15e41ca8deb0aad 0x6c2c380010a2a))) (q (q (w 0x6066865f00a2 0x1cbc16081f901c9 0x2354171870e8037 0x2534058889f00a3) (w 0x172c3fb40cd8002 0x1fbc3f287e90ff2 0x224c01588988583 0x714410402b9146)) (q (w 0x9843328d7f06d3 0x2cc4160879f0056 0x286433287910ece 0x2d3404d80cd0d32) (w 0x26e00087008057 0x33632289f50491 0x926281869910c9 0x142015c02b0136))))) (q (q (q (q (w 0x2534058889f0172 0xea454240518002 0x144281842e86ff 0x3612015c02b0bc2) (w 0x1c84238838f0592 0x104435c87390e8a 0x149c29283dd07be 0xe9e00088b280a3)) (q (w 0xe146168e470c75 0xc4425482a50562 0x17846e3867314ba 0x184c05a8a8d05e6) (w 0x21cc18a80fd199a 0x1cc43c889ab0e1e 0x405886650f32 0xec60818e708563))) (q (q (w 0xec425581c50ee1 0x135c03683dd070a 0x1cc442082b10fea 0xea43c887991a22) (w 0x227c25689150cca 0xe9c00080b10e1e 0xec62f088608563 0x1bda1e7c0010e02)) (q (w 0xf3c15843d38d5a 0xac000894d0172 0x146028898e8057 0xbfa158c9b10055) (w 0xf3e01582b11662 0x10ec10686af0d1d 0x2cec04c81e7071a 0x207a04cc41110fe)))) (q (q (q (w 0x2e8404c81e7838a 0xea40368c5506fe 0x265c3cd86f111da 0x1cc43c889ab0ece) (w 0x97c106c6650f32 0x2c7c1e7879f06ca 0xac15886991432 0xac28184e11706)) (q (w 0xe542e08cec8563 0x132c5bf438d8bc2 0x33408881e0879f 0x2cc41e782ff0f3e) (w 0x132c245838d169a 0xac28186990562 0xea45b7402b895a 0x1e443b3800112ea))) (q (q (w 0x245434f86810cca 0x44a680b1113e 0x93a066c02b02fa 0x19943c8824f8bee) (w 0x38cc32d88048563 0x1fdc3ff87ef0582 0x83414586688583 0x1d9c160825f041b)) (q (w 0x2c7c59886650f22 0xac0be8b4d1432 0x140c2d942c1819a 0x13342d98a62871b) (w 0x19943cb87870a06 0xf3e0be8c390e0a 0x22b21eaccab1b85 0x229c1ea83f79c82)))))) (q (q (q (q (q (w 0xf561d487910ece 0x237432d8051130d 0x1461d480231186 0x236c10981e90e25) (w 0xb2c1588acd0482 0xdfc5d0841100a2 0xd84476828b00da 0x8c1d48c5507aa)) (q (w 0x1e6c37885630002 0x1e643988791132e 0xf3c33287970f0e 0xac0be80cd0582) (w 0x31b43f241e98dea 0x31b43ff42b18a06 0x14ec3ef43cf8a06 0x17d41a981b50d22))) (q (q (w 0x175c197862306f2 0x1f744028c7113ce 0x1c6c50c85031662 0xb2c3cb87870f36) (w 0x106e22c855c882f 0x17dc2058c5b0a32 0x140c15883cf082e 0xac633287970f0e)) (q (w 0x317c1208d2f0755 0x35ec165845d0bee 0x2e8420881c5104a 0x23b4145806d06fe) (w 0x1cc43c382b107aa 0x1e643cb86f11356 0xea4332879b0f22 0xa2e50c85630cce)))) (q (q (q (w 0x205c59881c50fdd 0xb040f48a190516 0x7a6066802b02fa 0x229c4508aef1159) (w 0xdfc04c8ba08517 0x2d43ff8c5500da 0x172c68888dd1096 0x1e6c378895f130e)) (q (w 0x1e6439889ab132e 0x1e443b3828b11da 0x90204cc3a90cca 0x2014036820d03d6) (w 0x25942e588e30ea6 0x264165879b0de2 0x1e443b3828b169a 0x1a541d4817d0cca))) (q (q (w 0x2d601580cd03d2 0x1d4c14083e90fed 0x34bc46b84150b9e 0x38cc21f8c5f18b6) (w 0xb2c05a8d7f0bee 0x1e1c14588ed0132 0x1e5c37887671356 0xea4332879b0f22)) (q (w 0x1a54015817d0cce 0x97c5a680cd03d2 0x1d9c1fb88a68133 0xf642eb86b0816b) (w 0x9c38941eb8ffa 0x2b3412084630426 0x3154036837f1742 0x33c44c7420d8752))))) (q (q (q (q (w 0x201426681eb08b2 0x8c4c382cb041a 0x1bc41d485630a06 0x1cc43c889970f36) (w 0x19943cb87870f32 0xc546fc41eb91da 0x1ffc2668a6301fa 0x2092145c8dd1096)) (q (w 0xe1402881c5175e 0x4145806d06fe 0x1e6c37885630a06 0xd843cc8731132e) (w 0x7ac6bf8d1111da 0x1e443cb8787016a 0x1460be86650d2a 0x324065818303ad))) (q (q (w 0xa0c142811d09d6 0x173c36586db0eb6 0x105410983f90d8a 0x312c2c18d2f18b6) (w 0x17dc62f820d181a 0x35fc02882cb087e 0xd8447681eb1a22 0x26ac3988787016a)) (q (w 0x1bc436b89970ece 0x1e6c3c887990f2e 0x8c33383a90cca 0x158c34a817d0002) (w 0x11bc05b824080a3 0x1ae42e787450502 0x317c62d8415086e 0x265c4d587871a5e)))) (q (q (q (w 0x1e6c3c887970de2 0x2d62fb82cb0cca 0x239448f891b124a 0x2642b180511132) (w 0x433381e90d2a 0x33401585cd02fa 0x211204cc36500a3 0x11640dc855d0a76)) (q (w 0x175c26687fd0ff2 0x140c63886950b66 0x31b402882d4816f 0x33402885030ff2) (w 0x1ff460f8a488193 0xc44698886c8197 0x4761a9835706be 0xb9c0a2810d02bd))) (q (q (w 0x236408e8379066e 0xc8445f81e516e6 0xb2c2fd896711f2 0x476451806d0282) (w 0x118c08e8bc306d1 0x90410481e30196 0x3240368111159a 0x1e1c04c80b712e2)) (q (w 0x1b4437889970e62 0x1e5c3c9871b0e1a 0x19943cd87910f32 0x228c4b589190596) (w 0x1734066850300a2 0x146015800102fa 0x227c2818c45163d 0x22ca04cc0510002)))))))) (q (q (q (q (q (w 0x133c04d8395160a 0x2de00080510fea 0x71440e810303b5 0x432488bb0193) (w 0x32c2888e708197 0x14400080b70136 0x192463688bc816f 0x32e28186450fee)) (q (w 0x3361fa804b07d5 0x41423f839107fa 0x194c46188f301e2 0x1e54281888312be) (w 0x1e1c265838d0996 0x27a208ec6650f2e 0x2d44b2415f8056 0x1a540af864511ea))) (q (q (w 0x1e5c3c38361023a 0x433385c90cca 0xac06e805107a2 0x2012015c0b70132) (w 0x140c62240999402 0x140c622802a816b 0xd94015c051016e 0xac4a68503188a)) (q (w 0x22015c00100a2 0x2d34004c6990c1a 0x2de2948bc880a3 0x3762818c6d1699) (w 0x1a1a065c0cb0135 0x4541ae8cab114a 0x1e444d5879b0e1a 0x287c0788168823b)))) (q (q (q (w 0x345c6bc8ddf0efa 0x320afc8730626 0x378a0c1c4750902 0x21cc0af81e986d6) (w 0x191443b805082bf 0xcc2028c02b0136 0x235c5a588771a2e 0x44408e86451086)) (q (w 0x26c281869900a2 0x146065802b0cca 0x1441c382490931 0x28640f340518002) (w 0x259434a8649117a 0x32c00086451296 0x8360e2882483d7 0x92646e88c301e6))) (q (q (w 0x86c0f482d30621 0x192445e8c031a2e 0x191443b884311ae 0x19940f58111023a) (w 0x8cc06580510a2a 0x17140d040518056 0xae44be8ace83d3 0x140c34a84cd13b6)) (q (w 0x160a0f5cc710bda 0x86e3b38c4b05fa 0x37c48a81a10fe9 0x6862c383170b2e) (w 0x22ec0fc80fd0445 0xac02886490fea 0x2643ca42238002 0xc640aa4281899a))))) (q (q (q (w 0x42c72088c31406 0x31b445a42839916 0x265c3b38282850b 0xa0414286650f22) (w 0x8c26681e903d6 0x12b400081a10c92 0x14411180df0a06 0x106c31041e98056)) (q (w 0xdbc29d86910bea 0x1e5c3c381b50fbe 0x175c22f87ff19f6 0x201448e8c710d2a) (w 0x1f8c28180010cce 0x1e4412782818fce 0x31143f787ff0cca 0x88c28180df03d2))) (w 0x425681a10c92 0xd0c0510056 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1139527811834060887),(1,170982581846071),(2,1769950938648330244),(4,42041723991981112383770017666431959161),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(13,626467786099367271071049130071),(14,25388475337673277540737030),(16,465560778405296640293640415946263891214352),(17,16979255381),(18,13208945173718607781929),(20,130868728892618215167950853),(21,9335088446320591970391),(25,8154397711225463095432),(29,8560320691077555454101),(33,69218382685811455291883574),(39,1040433780048076967),(40,76473044619837022843756631),(41,207266465431607),(42,68916630855267512113897604),(46,10330568516986596392967),(48,89464348029139843910148101),(49,172883549261437837569455026645606103982100),(51,9335092931777203462169),(55,139648446742625),(56,1026930677478531177),(76,9371617095063800545304),(77,9335079445171671081047),(78,5645361291824506896504),(79,42041399413999077335795134928254083204),(87,8191286701271551254663),(88,77380587516760990008942679),(89,68010157743384189075587206),(90,1139536614907355337),(91,1860056470931300383),(92,8486511172590022500448),(93,14094348370055435001918),(100,567044245956129354803481149465),(101,9335079439118182834200),(102,8560262142083443753095),(107,42540427911504256962016693910248956066),(108,15503179896),(109,76473081297118850762317849),(110,9335079445721427157113),(111,1139543212245655765),(112,572023680109625399),(113,2854839791214862071389219782879190292202184729),(114,1139537711398584407),(115,8191345248066774179987),(121,9335011868635125063837),(132,6235476935654773530676),(136,69824827088921),(137,1842034377115516977),(142,13909417045360365723673),(152,824246153117728888),(161,12618144956902162227225),(166,76776124638478873618284631),(171,564565947324812474808181899412),(174,80273342496821),(175,626465367583438071981963206752),(176,140754468577468),(180,9334881263145949872276),(185,1491011),(187,1013428127148531847),(190,1080973873006977129),(193,1085487370991116421),(199,7969898764534845481093),(207,557121078272726585324201902213),(208,76473044552232449690230808),(223,86871888756833),(236,1139503075641204841),(237,1031445275242733716),(238,933476915841682148304714448951),(240,125354929758238),(243,125354795368473),(245,9408979014206778679449),(247,633902378470239613427142377631),(257,810742502202318980),(258,1026915284316102788),(259,127004063023132),(262,131951865233433),(263,631425893485965129096285642909),(266,5172640919437395312998133433540770),(267,10847144907794660253702),(268,10847144912193109417990),(269,1022571721747150195295640870967),(272,8486403092796035375156),(275,7010591510958125006983),(277,819750800968704134),(278,1035927981531660455),(279,1035923583082487942),(280,1035927981732978822),(284,9335047913926496256052),(290,8449599696438547423365),(291,4685936918815998140441),(292,626470203286653442163009290265),(294,1697914241036107814),(295,124826276857169123924959305),(296,1860056472676524094),(297,8855337961076086874140),(298,1139532216055480440),(303,125357748330568),(304,125356540370998),(305,1044961021658767556),(306,1769972931565568044),(310,106390158108042179981795401),(313,572008833883758614),(315,1441255793130659888),(316,102266259734690),(318,89464532510089730620424200),(319,7969682573058819367045),(320,2821370976075225839397387502986978983848345624),(326,76473081517811180925821073),(327,3732381837958938151758736755228688),(328,108313439338637),(329,860289795288826018),(331,6789090952341408063623),(335,1139543211977121945),(337,69218862422772157221511304),(345,549711874340248885204465402004),(347,633902377990552182424973074582),(350,9335083949321189236937),(351,70126147105815334436937873),(354,4416048466056957611287766147088211074752135209),(355,959375034605936761),(358,61151141169385846331024818736820723729),(362,126455917781094),(364,1085469776657326242),(368,76473413554718501531525268),(369,4686017987458655248425),(375,10201530399),(383,125354527105048),(385,55617339985315975245586567),(386,8117526762517597233299),(391,959377233696465029),(398,936857034120347781),(401,9445746397716005118097),(402,9372085527155850346583),(405,67103426485186169287098510),(410,59848063818106017361830023),(412,631425893485978639896442847391),(417,1139514621251829917),(422,207263780757535),(423,1135011022027194523),(432,1657456612388724777),(434,126459139006566),(438,5132043911068876561469307408482328),(440,105015575683230),(443,42041703712039831843652078579980509208),(445,990910129817165977),(446,92369446510632),(447,812120101642940573180854870041),(448,887298196832829572),(449,896305396087570564),(452,129661463572743782413180940),(453,42374274379842585172045566995617480852),(455,11953940565911115702276),(464,954875284611965060),(465,1026932878649892996),(467,9335061424723633053783),(470,72845455396146612872118417),(471,51510160965159272984061864052852621352),(472,1139543212245557449),(482,8449622213886123122823),(483,1035945575865450695),(484,7342691439533838475398),(485,1035941177416278150),(486,1035945575462789254),(489,262463237855234218179547938820),(497,89464680079540369936924708),(499,9335079445719279706260),(500,89464347903039054343864345),(508,15053020595190753755202),(510,923326993851793540),(512,76774980719650129266786446),(513,932334193106534532),(515,1860056472676524126),(516,986377388634980484),(517,4685981958111276752969),(518,119860593524899),(519,12102005474083973177412),(523,513188349744647087334231051564763461263384),(526,15495837029652341907482),(535,1139543212715417820),(540,77379554481075717401731192),(542,1139527817203261593),(543,15237582624165011775561),(545,1031445275444158665),(552,8818584112558756847766),(554,12101573059248096878609),(559,9445872497403442348194),(562,64079746868077093224218708),(589,139648446742553),(591,4401810305995681375456423547379846),(603,72846488539946319787450513),(617,15503483006),(622,127003793997848),(624,1139543212245655772),(628,40047699464041621140919992578110488745),(630,2150173130585465956269840052797468),(631,9664659485),(633,64381941429492603098791988),(643,9335065932723455115348),(673,9298163434072474353694),(679,8855464061865653248028),(680,8855473082259047522356),(691,626467786025539762379564581017),(692,1049450876786745509),(700,1080990367828877417),(703,4685968447862754230310),(711,15301804085),(719,15302295672),(720,125351909728297),(741,108202661339699891323461673),(743,307042076661112988414421516332),(745,1139543211976859805),(746,77379738772829882695811100),(748,37272551695187691657453164375678201947836954255426),(750,1013430876732858516),(760,1135039063399170237),(761,1135037413527748780),(766,8302034753247350743185),(768,13503584177088541343790),(775,3837386676580274069545),(776,7047484998005965422740),(778,1139531116745236676),(779,1463706163987136516),(780,1144046262788341934),(781,1540300898059345942),(794,1035941177416278159),(852,1787965337157812228),(853,9408839379524156366998),(854,1823994134176776196),(855,1842008532686258180),(858,140754468700333),(859,423386197419933718),(862,1860034478551121945),(863,21761550277852453192908804),(865,68010121088617062100770900),(867,7674561686727914750087),(868,9297875169613139968124),(870,1022606482644617710420118986807),(871,42207532655818064223487422192606650504),(872,3547417),(873,702645114417979416),(874,1860038328989442073),(880,227054990057503),(881,900799098364567561),(883,3350823),(885,3449129),(887,116560313131092),(888,3547433),(889,14942340130748496445506),(891,1819512527667970077),(892,1026900988382969909),(894,3800421132487614603286),(895,11474370266437979136041),(896,125359358943328),(899,3449143),(900,15302656096),(902,3547447),(903,1157564208629399648),(907,9445881516149314019487),(909,3547457),(910,9445746396616023679121),(913,8302025743299115614367),(915,8117526762517462917253),(917,8301967182756440096913),(918,38387564200843729929641992),(919,1040457422299799716),(920,3514697),(921,8228180198764080906376),(922,127007821119572),(923,8892339564757392293904),(925,756685010740740136),(926,1026900988382969956),(927,900800198816596040),(928,954843394345042004),(929,1134987379439861884),(931,1139536614101983396),(932,4685981958111478079561),(933,139653278580857),(934,959367336615452819),(935,1026935627428962436),(936,77078319244940828349309135),(938,1143994578694602878),(939,1080944183911415920),(940,67103352950438944727810182),(942,963850593599782998),(943,819735405523927094),(945,3514721),(946,1035908187637710950),(947,3383655),(948,3449191),(949,3481959),(954,684627416702812184),(957,572010484828921878),(958,1008886589873487968),(963,3481969),(964,9445818456959444779215),(965,1044961021926908037),(966,1139534415614607388),(967,810728206269186100),(969,3449209),(970,1139534415280119956),(974,657604719426961424),(977,68009752131199995640766599),(978,314470926191642825358326612016),(980,127007015370806),(988,572010484828921881),(989,8892362091552025682056),(993,1441221703773904944),(994,8412544059460069523593),(999,6678482547141717557264),(1001,76472970819332340091953300),(1008,7674633757517367353480),(1014,119860593524856),(1022,13577312604388730732585),(1033,991299),(1034,8892362091551219982469),(1041,9335137994716411764893),(1046,9335065929424987136153),(1047,711649014467035166),(1051,8449622216635707891860),(1052,689133764974657566),(1060,9408979012007419617437),(1065,1139534415078301844),(1067,138554573168781),(1069,1153045214430691535),(1071,7268841412844082880644),(1073,824242854582845560),(1074,9445818456959310536905),(1076,815235655193903188),(1082,995412079304810661),(1084,9445818456959444779153),(1086,12101681162682389569604),(1088,1031445275377049801),(1090,1031441426146336915),(1092,824258248953725061),(1094,15302156409),(1098,1031424932129874068),(1099,170430141227039),(1112,846777347407683732),(1113,123157382897760),(1125,1148541614803345562),(1126,210560637919254),(1133,98964502659124),(1139,1031425481885687956),(1141,1139543212245295273),(1143,127004867739688),(1145,9445872508401713119436),(1147,28253823080),(1149,72846082639502610793832584),(1150,77078355872688551347273756),(1151,125358553636948),(1152,65289853509024612403519621),(1153,15302557817),(1155,80273342496888),(1158,981901280825409620),(1159,8855473082259450224692),(1176,8302025743298780012703),(1184,76169742915970285777748092),(1192,9335137994716411928752),(1198,210015244632123),(1204,1139511323186667673),(1212,49187358565167906820731697376048496644),(1214,1031444175731146949),(1215,42207877481547381159018756632776679560),(1223,1540287703718486089),(1224,828761848849604741),(1225,1720444882952577055),(1226,118761551700173),(1227,3383639),(1230,8892168410377017901201),(1231,154485544902678),(1232,1720444884228038718),(1233,8412616104406569263134),(1234,127008626180150),(1235,14227767349),(1236,4462655056205404788154478449705044),(1237,3383679),(1238,6936791010669057171596),(1239,7822108621017824526366),(1241,1013428127551529110),(1242,972894630990479493),(1243,972894630990749829),(1244,9335052420825128099997),(1245,8744711522236567945300),(1246,977347095474798616),(1247,1013430876867518665),(1248,977365239832772680),(1249,9335061429123894853728),(1250,3137913),(1251,990910679572979865),(1253,1153060609002873052),(1254,8006643616846426308648),(1256,977365238222061640),(1257,118209580613684),(1258,8191327264457945718919),(1259,76473118411300978417803400),(1260,1139543212447015108),(1262,1013428677710029001),(1263,1013431426018943096),(1265,8191327264457543114887),(1266,210015244501047),(1267,1148557008301686972),(1268,131956697145456),(1269,689132662241525788),(1270,6789217056979600720008),(1271,8117540287063462060180),(1272,163281637924902),(1273,6641530511650326749316),(1275,7379386762146062336052),(1276,8523301086745796616327),(1277,70126220906302428560302276),(1278,689132664657707060),(1279,9335137994716412084412),(1282,262470492037476332793191841836),(1283,59848580340445931772117127),(1284,1153060607593193629),(1288,105015844151461),(1289,9445872508949925167261),(1291,8892267487367984693388),(1292,1153060607123431581),(1293,1139511872942481556),(1294,1139527816062607517),(1299,1013430877136019610),(1300,8302007728899599098006),(1301,77380587593335931865440464),(1302,77380587521269540660576461),(1303,9445881507353825247391),(1304,1153060607928737949),(1305,7969898747490334834833),(1306,125354527137816),(1307,170432825581606),(1308,9297992278594801811480),(1309,9445872508951536083157),(1310,628941247698974383220349649038),(1311,8892362086054467592393),(1312,1044961021927170212),(1313,10604445793),(1314,207262103035942),(1315,3449175),(1317,8302034753247350694033),(1318,207264250781766),(1319,3449161),(1320,1031423831812808851),(1321,1153060607929000124),(1322,572008833883758630),(1323,900803498021822473),(1324,1031425481885720733),(1325,9298240004618901356740),(1326,1139514621721690274),(1327,31435539689723368883929156),(1328,572013783363952671),(1330,1139531116677685405),(1331,1139538264443166921),(1332,1139538264443166884),(1333,76774980719648479999344782),(1334,3514711),(1335,2810167),(1336,846777897163399315),(1337,69825297047590),(1338,188570405363750),(1339,257515709381291302889053274120),(1340,6383334645262242160775),(1342,7379454319985005109257),(1345,27649843304),(1347,851279847053607069),(1348,999920078253449373),(1349,1148538865956675741),(1350,101167217877140),(1351,1139534415213011077),(1352,756683907134595081),(1353,1139538264442904745),(1354,93695551328666361425813529),(1355,1396163716931960863),(1356,1080990367829262441),(1357,227059285286982),(1358,140201960308790),(1359,7674638263315883761806),(1360,3800421132487614603289),(1361,716158662482231443),(1363,1080949675764555804),(1365,7674552683927042113669),(1366,594278926303840326245927731336),(1367,77380661380295180246335647),(1369,69824827285535),(1370,8117553784115361456276),(1371,7010478906672111837326),(1372,999886538451083406),(1375,1139534415078695060),(1376,84628017435285879810891796),(1378,1720444883154165815),(1379,1441214007326769193),(1380,1080989263015059497),(1381,89464347903039054343880729),(1382,89464679944432381115809817),(1384,99136086640974748803276808),(1385,7674638264415529607304),(1387,76171182140351089174880404),(1388,8117414164280441471121),(1390,71937838568131166416920721),(1391,9445872500151751557277),(1392,72846340934460285912645768),(1393,990909029500002452),(1394,9445746396616225038537),(1395,515045625780947561594412564625),(1396,9445818456959042117839),(1397,972878684850667653),(1398,9334881263145278742681),(1400,855787295844065437),(1401,846777897163235461),(1402,626464157218722869561510830228),(1403,1035937873579024425),(1404,138552693194873),(1405,16913170553),(1406,1153060609002873020),(1407,8855473099851636269140),(1409,855771350442295391),(1410,972894630655205529),(1412,1067447680156934276),(1413,8302021240249378193558),(1415,1080989266169765993),(1416,70125556787483129102409863),(1417,549700692145365843257385468049),(1418,1031441426146336916),(1419,1031425481885515909),(1420,111225861386506744800010288),(1421,8191183131675536384150),(1424,77078356133923176916386005),(1425,69824827088918),(1426,8855121781692070961176),(1428,1139538264442970285),(1429,972894627433619589),(1430,1031445275242733721),(1431,101717040627753),(1432,1139534415078531225),(1433,59847953106111429574983815),(1434,1080973869852729385),(1435,9335137994714801275044),(1436,968391031027835033),(1438,1026930674324349033),(1439,8412670170691841892436),(1441,138553766936697),(1442,16913301625),(1443,77380144799411771899838671),(1446,15302295673),(1448,1031442526463664276),(1449,860283745827127432),(1450,103366442524805),(1451,4685981958661636284457),(1452,15302557780),(1453,131956898398262),(1454,716156463525953656),(1455,968373436358566035),(1456,15301804117),(1457,1867988),(1458,1026918033095172228),(1459,1085494517682479270),(1464,1148557009039925468),(1466,65289669037080275546341511),(1467,125358687854678),(1468,14429388902),(1469,1139529467276206237),(1471,1139529467276402889),(1472,1004420928095117432),(1473,1035937876733272169),(1475,14429438072),(1476,1013431426018943123),(1478,120960776314901),(1480,68916889244802979571605661),(1481,990910129817329812),(1482,7969961827575153287318),(1483,15301845112),(1484,16913301624),(1485,1153060607526084765),(1489,108312969494662),(1492,76170185763930494244798588),(1494,3088713),(1496,76170591758970140203647124),(1497,77380587593307341140115618),(1498,1148557009375109293),(1499,66800715437450194964250757),(1500,8892262985418564313228),(1503,65894390187793823386845316),(1506,981902380337037398),(1507,14228062309),(1510,227053312335894),(1511,210022760964190),(1512,999917878961037335),(1513,1085487370991116408),(1514,8412688192242478907524),(1515,8412688192242479177875),(1516,8892262976071775912072),(1518,170432825581590),(1521,8855446076609772716231),(1522,959366236432547868),(1523,8892267488467496321164),(1524,139653278580861),(1525,571990141716267030),(1526,7859209291242790887558),(1527,70125667467947571359654023),(1528,972894630655205523),(1529,207266465112102),(1530,8117490733720443977873),(1531,1153060609002741965),(1532,7674638264415529607308),(1533,8892267488468435869836),(1534,7859141737249185743005),(1535,6493970066010503446663),(1538,170427993546777),(1539,1067478469435760772),(1540,12101960372664677203976),(1541,12101960385859286540356),(1542,13577312605488242302993),(1543,936845489248256133),(1545,62871669684270893469147278),(1547,9445746394416597770399),(1553,7969822201690033627269),(1554,1860043277261791305),(1555,7969822189595405648007),(1556,7969822189595405721735),(1558,1049447026616762533),(1559,972878684850651271),(1560,1540287703248461831),(1561,8412544059460069523588),(1562,7674638263315883761800),(1565,1085495068914524333),(1568,6789108968389319204997),(1569,6004063715513162776193889242218504),(1570,1031448024491663561),(1571,314470925933311835585707712529),(1572,1013430876867567764),(1573,227054990180374),(1575,1035925232349929606),(1578,12618036865012607426579),(1579,1540278906014588953),(1580,77075699505508196780597405),(1581,13577312605488242360361),(1582,120960776315013),(1583,111225861422538290866479152),(1585,633893310382813301946463748241),(1586,170434436251703),(1587,3800421132488084480022),(1588,9445881516150320652447),(1589,9445881505701805940886),(1590,1013430876733087897),(1591,8117540287063193264261),(1592,1148557009039925461),(1593,10330568524683177787400),(1595,631422264494694302494345109649),(1596,4464580488032411901977),(1597,8892253978219175354504),(1598,9445872508950931742893),(1599,9445818456959444811921),(1602,77380144799411771899814089),(1603,9335119980317432725624),(1604,8301967182757513912470),(1605,1540287703248609302),(1606,1396163716931960851),(1608,7969961814929628668051),(1609,13909313446075121041416),(1610,1144046262788145329),(1612,9445881516150522241214),(1615,1031445275242299525),(1616,1031443076219478164),(1617,9445881514501254660255),(1620,1139540462392541341),(1621,1697904892972556313),(1624,1080989268317249641),(1625,1139543212447015076),(1626,1540300897387995167),(1628,6789163011584847675537),(1629,118761551667348),(1630,72846488539946319787458735),(1632,210015244632119),(1633,1720444884228038711),(1634,8302007727800557535380),(1635,1080994217999245484),(1637,8191327264457945768071),(1638,959367887847719065),(1639,238052790689814),(1642,8191210140077684539527),(1643,572013783833567273),(1645,38387195238940657773371433),(1646,7969880750134456926341),(1649,1148557009375502556),(1650,1031441426146468004),(1651,1139528917520589001),(1655,1139528917520195737),(1657,70125630574459423940616337),(1659,10604380257),(1661,206716307120201),(1662,981897982155882520),(1663,959366236768223379),(1664,1013429776953188487),(1665,1080990362527146057),(1666,1860034479021023257),(1667,65289853472986468395065491),(1669,12281954424),(1670,7859218300091782865044),(1671,554661822953447979522647556241),(1674,10469965849),(1675,959367338091946117),(1677,968391031363379333),(1678,9445818456959444689053),(1679,1139534415213011140),(1680,500916249433740747871160036878566971506754),(1681,1148541615004549240),(1682,999917878961578119),(1683,8892344050210917433480),(1685,1819524075560099884),(1686,24093073512),(1687,1720444884026613847),(1689,1013429776952729733),(1690,977398225181523992),(1691,12080291892),(1693,8892402627796626940069),(1695,1008926177124515936),(1700,846777347407683748),(1701,119687567288493311217205314),(1702,1031424932129742981),(1703,89464975227449398050234376),(1705,990909029500002437),(1707,963883583378350217),(1708,959370087072440473),(1709,99135754523020228232028167),(1711,108202919607636518030991401),(1712,1085497268072390852),(1714,1396163717401862163),(1716,99135754595085519656919108),(1719,556753465871342752221904209435695251767302),(1723,981897982156111924),(1724,7010591510957722427527),(1725,85770363125788),(1727,1697926885419704361),(1731,1135026966690889852),(1733,77078356079875580388155545),(1735,981897982156013608),(1736,111225344864159681416372293),(1739,1148522919883980959),(1740,59243416400319521383055493),(1744,9335137994714465509540),(1750,9408915957763271942264),(1751,1153061707239112815),(1753,631425893485965129097560735903),(1755,1040457421158785193),(1756,1139536611148849264),(1757,6494042131301458346120),(1759,626464157218677831915835392145),(1762,1031427681043259561),(1763,860288145685758111),(1765,12281905254),(1767,1013432525396369528),(1768,12102005421855090442248),(1771,999886538518151231),(1772,1013429776952729720),(1774,8301940157861751627911),(1778,6789226074075533926550),(1782,9445818456959444811983),(1785,13577375657532561621039),(1788,7969822202789947973780),(1789,5111761501465224958596606862622853),(1792,7822243731756700311687),(1796,10201530465),(1799,9335137992517053178015),(1800,77078356133923176916418719),(1801,15033630840),(1802,1148540514217484408),(1804,17113743462),(1805,15033368601),(1806,9297920205609078169724),(1807,70126147101307336494710916),(1808,55617266207344130883035289),(1811,8781695123062088728678),(1815,574473699433001609407595872390),(1817,108203546837467422882717769),(1818,5866771765802279403640),(1819,8892344073304957091960),(1820,9445818456959310561485),(1821,8560226109437797523465),(1822,9445881507354093748383),(1823,8117553768172308562060),(1824,108203546837467972772749385),(1826,1139534415615606904),(1828,6862963503626974257287),(1830,711634717661126679),(1831,1044961021121699973),(1841,1085495618804056136),(1842,8892267488468435869832),(1846,10469965921),(1847,77380144848956864553672879),(1849,1139540462795194525),(1850,38387195238940657974698025),(1851,1148557008301424797),(1852,1085497268072390820),(1858,9445872508401713119441),(1859,9335083938325132976273),(1860,9664659553)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2745295 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24520f4c3a918f1 0x196c46a81e919ca 0x432488bb03f2 0x21040af88d483d3) (w 0x2564088811d02bf 0x199432488bb03d2 0x7e445941e98002 0x254c48a83951b42)) (q (w 0x40f485910b2e 0x265c08a8c8a83d3 0x3cc47e88e28447 0x88c46d81c51af6) (w 0xa0e33287910002 0x22d44928849102d 0xa0c28181c5188a 0x10c45a428383d2))) (q (q (w 0x12341514043906e 0x205a142c8b50f7e 0x73c1428103188a 0x7140a283a500b6) (w 0x101a142c0d51896 0x10c142857d095e 0x47412485f7049e 0x1b443b386490506)) (q (w 0x140c332879b0f22 0xac02881e901be 0x31142bc40438342 0x140c06f8043023b) (w 0xac02881a103d2 0x22fa028c3650087 0x140c3fc864918da 0x6860008043129a)))) (q (q (q (w 0x3c40f883030ec9 0x379452e81691a92 0x45446c8d170626 0x17520b4c87b0216) (w 0x1a5432488bf038a 0x44a6866712e2 0x23620f4c1a10086 0x71441080f317ba)) (q (w 0x211432488bf02d2 0x1e6c38681e90222 0x10c01581a10cca 0x14406f811c8057) (w 0x10c4a685030056 0x32f452e402b8002 0xd7468240518ce2 0xc9432b802a81e7))) (q (q (w 0x26a08ec02b0002 0x38c40240dd81ba 0xbfa071c09b0d32 0xe2c071835d1a0a) (w 0x374332879105f6 0x2042071cb4d0136 0x6863f48169838a 0x7a60d0865f0055)) (q (w 0x37434c8a1901c6 0x31ca071cb4d0136 0x1b4417f81c514fa 0x286406e86650f36) (w 0x3545a6809b0d32 0x197c0d040e381c6 0xac34c8a1901c6 0x38e04d80dd169a))))) (q (q (q (q (w 0x81a0f8c6571159 0x105a124ca1d038a 0x5a2141c8050d2a 0x71440642858cbe) (w 0x207a151c7d30517 0xd24158c1c50c8a 0xb060e288168573 0x1bc40368ac90481)) (q (w 0xf9c16086650f36 0xa8c15c82f703c6 0x38c04d8b4d0196 0x1f9414187fe8547) (w 0xae656082c08507 0x7c415c81c51af5 0x1e6c368802b0506 0x7b401441f18cca))) (q (q (w 0x1aa41058d6f00ca 0xe241628a0507f2 0x6040bd817f083a 0x1f0c6b2833b0666) (w 0x1c6c3c9879906ba 0x1e1c3cd86f10e1a 0x10426e82cb0f2e 0x1ffc3ba87dd087e)) (q (w 0x1f943fb87fb0fde 0xa2a014c6650f22 0xa8410c417f8206 0x1ab435786e50bb2) (w 0xb2c21f80611596 0x714086881f104a 0x26ac378806d028a 0x1e5c3c383610f22)))) (q (q (q (w 0x19943cd86d100ba 0xa40bf82b90f52 0x3c4082810303e2 0x204c07182a301aa) (w 0x1b445a6802b0aee 0x26c06e86650f36 0x1ed436682068053 0xaa02ec1c5039e)) (q (w 0x40c02e8103050a 0xbfc3328791157e 0x3745a685030056 0xa604d80290996) (w 0x18613a827108bd 0xac01484d30011 0x35a004c09b169a 0x3762df86990916))) (q (q (w 0x13a46ab82eb04ad 0xb6430484790b0a 0x1f8c06bc45f01ae 0x13c2de867b1662) (w 0x1a642818c7d00c2 0x13c2de80d681c7 0x18634c8c7d00c2 0x19ea06bc65f10b9)) (q (w 0x3cc06b806180c2 0x2407186650f22 0x140c01584ad0d32 0x260148b4d0136) (w 0x43612b82eb04b5 0x20aa0f6c65710a1 0x6e40f681c51c22 0x279c3a541ed8692)))))) (q (q (q (q (q (w 0x26c281802b03da 0x3cc0658009169a 0x2606586650f22 0x9820f6c3490509) (w 0xac00481ed1162 0x260658029169a 0x32c00481030561 0xbb412b4009969a)) (q (w 0x11cc5908c9513f2 0x89403e83f30b0a 0x1f8c3ba80dd077a 0x2afc07e80f1020a) (w 0x32e26585bf0a06 0x2afc081805d0509 0x132c06586650f22 0xac5a680290012))) (q (q (w 0x472004c09b0a06 0x26c01584ad01c6 0xa600480711962 0x18443b85a310cd) (w 0x1c4014814100ce 0xac2568cb10d32 0xa6004809b0a06 0xa942c283bd17d9)) (q (w 0x117c3048abf0c7e 0x76458786990916 0x37202ec5870a06 0x2d3402e8503111a) (w 0xac04d80290012 0x1840e2854e80c3 0x1740658abf0206 0x26c5a680290012)))) (q (q (q (w 0x15ac17b40098056 0x21f405e40298cfa 0x297402880a708b2 0xaec16487cd0cfa) (w 0xf4a028c89f10e6 0xde402ec20b00ca 0x356c028823b0482 0x35940f183850522)) (q (w 0x2ca42b7856d1082 0x16d42f08cb506ba 0x23c401580090e1e 0x1c6c1d380b1129e) (w 0x265c3cd86f10e1a 0x19943cc87310f22 0x5e4000889f0b5a 0x18632b869e80a3))) (q (q (w 0x2454058802b00a2 0x178465440518002 0x440e83490012 0xe9c4d2805100c2) (w 0x146000802b0162 0x1f0c11d805d0481 0x1cdc31d405d8b5a 0x356c02e82bb0592)) (q (w 0x15b40f18d65070a 0x16d43038e7906ba 0x1c6c4a788f10e1e 0x1cc43cd86f10e1a) (w 0x1842d686650f32 0x14444e1866f103a 0xac00489a500a2 0x448a889f0162))))) (q (q (q (q (w 0x275c03c877c80a3 0x57a030c31914a2 0x195c4ac811101e6 0x1843fa86650f22) (w 0xe9c47589530b4e 0x245402885b90f16 0x14601580090002 0x532030c39f0ae5)) (q (w 0xac00080e503d6 0xa2c3f240678012 0x2cc417d831f143a 0x1f0a038c05100ce) (w 0x26e14087ff0596 0x9240e28aa70f85 0x1e6c38d80710136 0x2874172817d0cca))) (q (q (w 0xac59882fb063e 0xcbc270805100ce 0x1c602885030012 0x2cc417d831f05e6) (w 0x137204dc05100ce 0xac02880671662 0x19c1a481688197 0x26c01580cb0cbe)) (q (w 0x80403040cb80a2 0x37626e802a80c3 0x2d6a071c8ef0055 0x37403682410596) (w 0x19943cd86f101c6 0x27fc17b817d03c6 0x2cc4281809b0196 0xac004805100ce)))) (q (q (q (w 0x32e0bf87e48137 0xb2c02e81e305e1 0x1dd43ee87ff0082 0x359406582b906c2) (w 0x1c3436886f10f0e 0xd743cd87970e36 0x27fc0be81f10cca 0xbec0b9831f00e2)) (q (w 0x3540048b310a06 0x26c081810501e2 0x7a2020c05100ce 0x26c02080670206) (w 0x10602880671662 0xbec18f8a1d0581 0x1043d48b310fde 0x106028802b00ce))) (q (q (w 0x374202ec06700a1 0x29c0868c1300b6 0x7241bc87b30576 0x1e643ef871b0e62) (w 0x19941ae8ab30f36 0xcbc1bb88050fba 0x71412940678692 0x126c07987910cca)) (q (w 0xd246db838500ce 0x16e45498341009e 0x13e1a48a5d0342 0x1d1c28188950052) (w 0x14406f86571662 0x1e2c02e81f91b6e 0xac00480410b72 0x13e32f804e80cf))))))) (q (q (q (q (q (q (w 0xaec3d9807504ad 0x1e6c38d83790392 0xccc1d740718cca 0x1e1c6f980710676) (w 0xd743cd87970e1a 0xdb404c87dd0cca 0x8cc01187fb06ee 0x832038c1f905ca)) (q (w 0x1c424d835d00c6 0x3542dc82330aee 0x13c6e281a1044a 0x19c07881030702) (w 0x36dc3c580df0cae 0x7e42b785d70e8e 0x10402e8b310b72 0x13e015800900a2))) (q (q (w 0x19943c880f309a5 0x36e43f180d70b4e 0x10402e8b31009e 0x13e015800900a2) (w 0x1fbc01483490581 0x36dc02885031662 0xac004804100ba 0x40c1604029809e)) (q (w 0x2cc402787ef0052 0x2c2014c05100ba 0x15b405a85670cde 0xac2db801b072a) (w 0x322020c0290012 0x405887f50cde 0x16dc1ca856d0036 0x240158029023a)))) (q (q (q (w 0x2401480b50082 0x163a004c59f0003 0x4736401b8002 0x244aa8a190053) (w 0x19cc254402b8002 0xc5466682f3007a 0x237c70480fd00aa 0x2554454898b19b6)) (q (w 0xac1d480090d26 0x15943fe403d8002 0x1cc43c1823b07b2 0x1dbc3b687670de2) (w 0xb2c1d482110b96 0x1a7c233865b11be 0x25544b088a91306 0xf454c80010056))) (q (q (w 0x4490800112da 0x2459888008057 0x209c0e280010056 0x2600080091432) (w 0x1a1a01ec1c51001 0x11742ed86f31a56 0x316c3118d2f08c6 0x1d9c3b587830f5a)) (q (w 0x262c16585f71c66 0x22a44b68a991306 0x24144bb892112c2 0xac00486990d2a) (w 0xd245c840098002 0x23140008e6d0a22 0x6e00089550036 0xae0e681d50f69))))) (q (q (q (q (w 0x1064008a191a29 0x13e0008b310b3d 0x10201ec03d104d 0x2402780e50002) (w 0x287468a40418036 0x197c0008801063e 0x6c598800901ca 0x15240208695029a)) (q (w 0x2c5a004c0090036 0x13d42ac401b820a 0x14e42fe40418a5e 0x258c3dd8922809f) (w 0x240a028c957126e 0x13dc2ad405589c2 0x18e13a817080bb 0x19e27b8a090ddd))) (q (q (w 0x2cfc2d389cb1265 0x192445c40719222 0x28240338001097e 0x1f22033c05d09ee) (w 0x20643f881c318c6 0x26627b80670002 0x26440d81c50fe5 0x71440c409980ce)) (q (w 0x26425f87f10137 0x24ca033c05d00ce 0x36cc2eb85f50c42 0x192445b867703de) (w 0x19943cb878710d6 0x17426884cd00e2 0x13dc033855d08b2 0x1ff414689cc8133)))) (q (q (q (w 0xc9433b8e850bae 0x187c1278495125a 0x134427b83ff080a 0x131c493854913a2) (w 0x11643cb87870f22 0x24ca058c4cd1272 0x157404c80b100aa 0x134426680710cca)) (q (w 0x15627b805d00ce 0x322c04cc6571259 0x20f455981191272 0x19943c8899700aa) (w 0x1344038854913a2 0x131c266892709ee 0x206202ac05d00ce 0x1c63778a31036a))) (q (q (w 0xc5433d8b1b14b9 0x1c441e86ef024e 0x1334435805511a2 0x15602e84f700ce) (w 0x18a033c2b506e5 0x8c45c4063802a 0x8c3a04071916e 0x14d42ae40b18002)) (q (w 0x2a4452b8898816b 0x2f14011890c8193 0x111400983ca8197 0x10341c08d1e81af) (w 0x34cc4868013002e 0x14ac02e40dd890e 0x43632386ee81c7 0x35a208ec4fd1515)))))) (q (q (q (q (q (w 0x193c4c4414d8b26 0x5f60818c4882bf 0x5d420685410359 0x1d0432c84fb06e6) (w 0x9bc13483510c8e 0x4a4213838104ea 0x5fe321874282eb 0x1d020bac1750692)) (q (w 0x5d41bd81a18c8e 0x5d63ae81c1105e 0x766469802311a1 0x1520f4c46b0599) (w 0x449440558a5e 0x403841eb8046 0x178473c40719172 0x7be323886a83db))) (q (q (w 0x2c40f8c6431115 0x81a106c86f040f 0x221c00580150022 0x140c2828350840f) (w 0xbdc18a817510e6 0x21a4666837b160a 0x1d04261864910b2 0x1d7413a81df04d2)) (q (w 0x5d6008800b002a 0x5d210cc69315f9 0x1f8c44382070c8e 0x81e2808ae482eb) (w 0xbd2124c1d302e9 0x77e0ef801117ca 0x12aa129c64b1115 0x7140ba425b8a0a)))) (q (q (q (w 0x2c00a80110032 0x9a627a855a84c3 0x5400581ef120d 0x14140be41ef8022) (w 0x92443981ef02fb 0x2c483820d04c2 0x1e3a0f7c011002a 0x4448381ef0c92)) (q (w 0x2c4a0f7c0150016 0x191c483420d8276 0x131c0948a288493 0x268432e876484c3) (w 0x1d0c321890684df 0xa06124874084eb 0x1992141c7070601 0x241c32e87650b22))) (q (q (w 0x1e444d5826e850b 0x19643aa835d050a 0x9bc330875e84df 0xa1625f84a284df) (w 0x5fa146c0950325 0x5fe48380b18162 0x2f1212dc4cd04b5 0x100c1fe826f02fe)) (q (w 0x2ba0bfc1ef0812 0x19344c440af8a72 0x24d4148c02304df 0x17634a805c8543) (w 0x98e1f5826314b5 0x129a151c6431005 0x141471e42b181f6 0x1b1a15cc697099a))))) (q (q (q (q (w 0x15a425342c180ee 0x112405e42c59976 0xb2c1f142cd818e 0xb9e27a84a485a7) (w 0xfba181c5011c71 0xc5e24783bd00ee 0x1562190c5ad07d1 0xd3c0cd43318996)) (q (w 0x10441c7434f832a 0xac61cb82b086af 0x96a1afc39f1b31 0xa94599425b81ee) (w 0xd860518a3d0d9e 0x1292198c5050661 0x344272436981e2 0x1d62173c2e70a56))) (q (q (w 0x1414252436d8a6a 0x3174173810686ef 0xb9e27a84bf094a 0x231a1c3c6431189) (w 0xe2e03883898c86 0xe365df83b30019 0x35da1c7c39b1989 0x12f21c8c48708f6)) (q (w 0x48c3c743a7888a 0x1c08343ab825a 0xf2e37f8a94875f 0x8821e7c1650325) (w 0x178c6b042218cba 0xe221eac97d07a7 0x15444408a3f0472 0x8865a682210cba)))) (q (q (q (w 0x37c40781cd1175 0x22ba06fc38919de 0x17946b043e39982 0x14f42a08d7687cf) (w 0x1c4110810c87d3 0x28fc11c43f7918a 0x43446280711102 0x19744874405918a)) (q (w 0x12f409d8832880f 0x2202208c5190a46 0x105646280710472 0x43220bc1291465) (w 0x106e46280710982 0x1096462865900e1 0x231403884071192 0x10540864405880a))) (q (q (w 0x101e46280710766 0x2314038841107c5 0x19943c889ab0d0a 0x106c1fb88bb080e) (w 0x231421288c9080a 0xf8c15e810c87c7 0x23145a688c500e2 0x6c40b28a1080e3)) (q (w 0x1cc36342bd8356 0x28614a80a087c7 0x22d40388387118d 0xa563ca838880e3) (w 0x129a1c3c0fb1655 0xeac07d84c3058e 0x6dc41942c7918a 0x203c29583e91176)))))))) (q (q (q (q (q (q (q (w 0x128c4be839b19de 0x190c4638239169a 0x37c48741b78986 0x197445f82210afa) (w 0x12f41d28d2d169a 0xb1c26181b701bf 0x6de32c88c90442 0x88432c80df1191)) (q (w 0x199206fc4c3058e 0xd8c11cc689138a 0x37c28c85411066 0x8840db8661115e) (w 0x37e46286591192 0x13ca0dbc8cd1981 0x71c40742c78202 0x190c46385110757))) (q (q (w 0x22ec46280df0fce 0xa564628295094a 0xe26462850d0711 0x2314251839b1699) (w 0x13f454443898712 0x4e425e83c11aee 0xb1c0dd883307d2 0x37c3f38389052a)) (q (w 0xebe00783ae87d3 0xf2625183c909c9 0x37c3f383e90755 0x14ac2988d768757) (w 0x37c0d987e687d3 0x2a401987228367 0x70c02d87bf0722 0x35406f87e7028a)))) (q (q (q (w 0x884332879b0da2 0x113c55c832a8067 0x20cc019810b097a 0x35dc0bc88c50366) (w 0xeac45d83e9052a 0x37c0bc82e70712 0x1562019c3ab1176 0x302c25e41b38a0a)) (q (w 0x20cc1b189a08387 0x12f424881391186 0xf6403483a50f7e 0x1e644d5873107c2) (w 0x6cc22c86650f22 0x128c45f88af070a 0xb1c038865d0cc2 0xfa4019880f0a0a))) (q (q (w 0xa541c483ab1176 0x37c3f388c50442 0x37c0e987e68067 0xce01984bf1176) (w 0x1e6a034c4fd1c7d 0x30a038c665199e 0x25f42b640df8146 0xa563498bf68443)) (q (w 0xe82019c03313a5 0x1d0201bc0370856 0xa4a163c12b0242 0x24da144c3270512) (w 0x120c16042938c86 0xc9e2d6866485cf 0x1c72064c0c90289 0x191c4c4432b8a0a))))) (q (q (q (q (w 0xe4632689348713 0x190c4a343a18c86 0xfa6323898a8757 0xfde41e86471099) (w 0xc9a202c17f0ead 0x101e03685ad1926 0x260a208c6431309 0x14bc0d544158c8e)) (q (w 0x4208441b82ce 0x109632188aa8823 0xd1e0ff834705ed 0x201a213c50d0cf9) (w 0x191c499442b8372 0x10c63218922885b 0x101221ac6471135 0x1fca21bc0ed01fe))) (q (q (w 0x30221dc7f10046 0x2102060c0a908f6 0x6fc224c7cd037a 0x24d41488944837f) (w 0x24d4011894488b7 0x3ac07d840288bb 0x13d42808d8e88c3 0xf9e1ca83e688df)) (q (w 0xd247078a131219 0x71402a88190f1a 0x8c0008111107a 0x1cd40a080e50d32) (w 0x7b2088c0010046 0x11c62f08d6110ea 0x1fb214bc125052d 0x6ba241c4f50a02)))) (q (q (q (w 0x191c148449982ca 0x126e28185068523 0x172021c5770085 0x134460b405d8a5a) (w 0x12c626589dc895f 0x37218bc5bb062d 0x4041af40dd88f6 0xdfe2cd837e86bf)) (q (w 0xada259c5931c81 0x170410a42b783de 0x93e2c9824e842b 0x25ba064c1410191) (w 0x261225ac9230b2e 0x2632269c8ab0b52 0xe4c1e944d781e6 0x13e4297855c8727))) (q (q (w 0x258c2d288aa87a7 0x136e23c845689b3 0x58c26ec00d0809 0x7e470f44e782ce) (w 0x16b445544e99b6e 0x166444d44eb9246 0x1a5c51744f1925a 0x24f4011892a89e7)) (q (w 0x142c1a4819a89ef 0xb9e04b82e68a0f 0x131c0ac804b06d9 0x2f9a025c12904c2) (w 0x4496436d8922 0x5f416a45158046 0x191c4b642d5925a 0x115c15a86188a37)))))) (q (q (q (q (q (w 0xad609c83c10362 0x101421b80930a0d 0x14544b643c196be 0x191c16a451d927e) (w 0x20a216ac96d0a3a 0x226a021c8190086 0xf7228ec8ab0002 0x2be21abc3df06ae)) (q (w 0x14bc13443dd899a 0xf7e1ae8c6684d3 0x251a290c59516ad 0x185c1ab454b8cba) (w 0x15362ca8b1886af 0x191c5a28b51126d 0x59c27c84e48a9f 0x155e27a8c448aa3))) (q (q (w 0x19245a281f9118d 0x15a632b896e8acf 0x15ce28a80010e69 0x322c2b985691319) (w 0x56a2b9c1150c86 0x8045a2458387ba 0x333449b458d918e 0x1636172858d0c8e)) (q (w 0x34a20bc4c9082d 0x9e43a18165023e 0x3d444580a70146 0x14640294595812a) (w 0x6a4159836f131a 0x29c44581890322 0x2ccc1d28a4c80a7 0x14642a18743128e)))) (q (q (q (w 0x6a40d887c302c6 0x2f45a982bb054a 0xcbc54380a700a6 0x1b243cd871b1116) (w 0xfa029c84f01ea 0x107c0cd805305d6 0xa2417b403f8842 0x361c22381b1057a)) (q (w 0xa240d441919116 0xfc0c881670326 0xbec44581510636 0xfe42780bf017a) (w 0x43607a80f70219 0xfe086803f0cc9 0x9e46c381fd176d 0x66c3a1816502ce))) (q (q (w 0x222c54389ad0326 0x64632488c6821b 0x28c05480a7021a 0x2a1c0c8410d909e) (w 0x1fc3a181630326 0x28c053888b021a 0x21c4a0410d909e 0x64632d88e0810f)) (q (w 0x213a0fec3870d91 0x7344144289836a 0xaf60ea87d88567 0x58c20fc1c1109d) (w 0xaf4039874301a6 0x1cc3a142b38566 0x2d9c6c3454380fe 0x20a435b84fd0412))))) (q (q (q (q (w 0x4544c6851f038e 0x23844a389570cae 0x197c0ed8b510996 0x1d0c10180f11942) (w 0xe4c1f3872f0106 0x13ac26c8395062e 0x22ac2cc896f09a6 0x13f40e388288b3b)) (q (w 0x222c5f684a90b3f 0x167c0ed45af872a 0x361c2d782030072 0x167402883ef076a) (w 0xe541f38393062e 0x13642c384970e5e 0x16644b785a50b5a 0x22ac26984eb091e))) (q (q (w 0x33ca028c80315f2 0xafc49b43178772 0x14418b89470522 0x13642698587091e) (w 0x22ac2cc896f09d6 0x1d0c01c8ca080a3 0x221404383f1077a 0xafe1ca872f099e)) (q (w 0x1f6424581d112ad 0x24dc15f880300a2 0x22ac2cc896f0522 0x161c26984d909d6) (w 0x1440e887d8862f 0xa4449b82bf1006 0x13ac455859912de 0x361a028c58709b2)))) (q (q (q (w 0x255c2ab84cb13f6 0xe541c9831700a2 0x134c2c38291126e 0x16644b784eb09b2) (w 0x16644b7854b1156 0x13f40ed40519156 0x1441a6866483b7 0xeb41b9872a857f)) (q (w 0x34c1c78d8702d6 0x150c5eb84f30082 0x54c18a8a330922 0x19945d68454862f) (w 0x14141c28ae31246 0x22ac0e4882904b6 0x3f418c898900a2 0x7fc17b434d930a))) (q (q (w 0x1a6c1bc8d97065e 0x14e4395855f06a6 0x34c0b6897d08f6 0x28cc2a18bd717e2) (w 0x23dc38c834d0fb2 0x22ac44589850596 0xf740a9831900a2 0xda20ffc0fd1312)) (q (w 0x54c2a183170a0a 0xc5e07e898907ba 0x1f640e483771051 0x26241ee80fd062e) (w 0x263413b8b90869b 0x28e415c8505048a 0x9164c483dd0282 0x91413bc1c91051))))))) (q (q (q (q (q (q (w 0x1c6c36488ab0592 0x1441a686650f36 0x2632122c3191312 0x1f6424884f317ba) (w 0x19943cd870d048a 0x50451c834d0216 0x26241ee831900a2 0x12bc3198d26848b)) (q (w 0x24046c38ae1089e 0x17741228501072e 0xc5c02086c9028e 0x26241ee80fd0922) (w 0x2b8c28282768083 0x3f402087d9048a 0x7a42b289628083 0x1bc4398824108aa))) (q (q (w 0x1e143cd87990c52 0x1ac23588f70cca 0x26da122c9851312 0x7fc364898907ba) (w 0xc7425342778082 0x13d46c38d330152 0x9143ec85dd0a02 0xb2c36482771246)) (q (w 0x22ac020898503fe 0xf7407e831900a2 0x13d463640419312 0x916636895683ff) (w 0x141441480410511 0x251a020c957048a 0x6d441442778cb2 0x9164ab82450a0a)))) (q (q (q (w 0x3f42c181fd02a9 0x1044ab8989099a 0x104122884e8083 0x56c6838e1c8083) (w 0x7f607e83191a1a 0x56c1c386c9083d 0x91602080fd02aa 0x15a2144c1c10081)) (q (w 0x129c1cf89630b96 0x4a44a3861b131a 0x28e407e810b0d92 0x1e443b389970282) (w 0x1040fe88ab064e 0xa2442782451312 0x58c5d842b99246 0xaf20b6c0d302da))) (q (q (w 0xae40a9816d0a86 0x152407e8289109e 0x5b404342898082 0x1042a480fd02a6) (w 0xc3c36440878512 0x251a043c289010e 0x21c42782bf0a9e 0x91451c89890512)) (q (w 0x21e07e814103fa 0xfe028810d007d 0x26343318c2d03b9 0xbdc0c58d970952) (w 0x165402981ab0362 0x20a401f8093012a 0x222c0ea87d9039a 0x53c0a5831501fa))))) (q (q (q (q (w 0x50451c82bf109e 0x10419384c3128e 0xc6445584cf1246 0x353a086c0871312) (w 0x1413280650586 0x1a8430f86010ef2 0x32342fa84410d22 0x844618821b184a)) (q (w 0x263432b896f0752 0xd4c1ae835906aa 0x1524484897b021a 0x50451c84c3128e) (w 0x1e6c378870d00a2 0x1041938791132e 0xc6445584cf1246 0x2cca002c0871312))) (q (q (w 0x2fcc6c382090896 0x65c4c6874309fa 0x222c0d38d9719fe 0x9e42a28360821b) (w 0x58c0b28d870e86 0x14c08681a909c6 0x25c04980950b2a 0x7343ec8829007e)) (q (w 0x152407e888b03aa 0xafc427814f0296 0x130c4a381411472 0x133c4918041064e) (w 0x21c4c483191156 0xacc0a84005800a 0xafc427858d0d92 0x14261894701fa)))) (q (q (q (w 0xfe04389890082 0x3f401f856705e9 0x3092002c0051312 0x25bc25a8a830a3e) (w 0x133c491898d0cbe 0x1447084c3128e 0x64404389890082 0xe2449b4005800a)) (q (w 0x132c2524005800a 0x40c50c85110d3e 0x10624584f2807f 0x15fa029c3bd17dd) (w 0xe74255410d8422 0x53e16d899c8297 0x15620b6c095142d 0xcc1c541918922))) (q (q (w 0xce69b88b7118a 0xcc20d3c2991611 0x1af43c841fd8a76 0x9962278634848b) (w 0x1e22144c6991455 0x14dc6f642998a6e 0x4361ae810c8567 0x2ea215cc6451289)) (q (w 0x16d461d42bd81e2 0x6bc0c48bfa857f 0x191c49542c3814e 0x28b218bc001061f) (w 0x190c4b1431d8d32 0x1e8c0624331862e 0x13f455a434d88f6 0x2a3c075840486ab)))))) (q (q (q (q (q (w 0x14040a543598f2a 0xd860a483868297 0x10121c3c07b184d 0xe2e1c38389823e) (w 0xe764a38291126d 0x40608080ef0809 0x24ca1dec52f0aa1 0x27ba1eec0010046)) (q (w 0xf9e26880fd0a02 0x26121f7c3b707d5 0xa443f9441f87ba 0x191c49c44418fe2) (w 0x113e32388188897 0x115602480470621 0xca235c6471259 0x1440144ab9766))) (q (q (w 0x12d63238928895f 0x24fa269c02d0805 0x7ac49d44d98a2a 0x13ae18b893c89c7) (w 0x5fa238c4711395 0x15820bfc727060a 0x8c40d4543890e 0x2a1c0cd454b9032)) (q (w 0x206407f84648a9f 0x154607882f688cb 0x2e521c4c38902a9 0x308c1c445658252) (w 0xdbc0d743899852 0x2a1c1464567814e 0x3b40b1856718b2 0xcf619e8ac6851b)))) (q (q (q (w 0x13722b3c2cb17d5 0x2e2427c84dd8026 0x5c26e45698a12 0x654049849489bb) (w 0x117a273c00709ce 0x117e30386090936 0x13fe27f851309b9 0x160e27d850d09b9)) (q (w 0x317427280d10701 0x11fc26e40d18946 0x31145bf88f288ff 0x844169458d8a06) (w 0x16560dc883085a7 0x128a2cec14f181d 0x3564019459f92fa 0x190c323851c8b4b))) (q (q (w 0x16ce5aa80328b5f 0x2e0a099c1330979 0x192401945bb8cba 0x16fe18f8a1d0b7b) (w 0xca2e4c7950849 0x40c019417d82fa 0xc76242831c8b97 0x153a2e8c0f50065)) (q (w 0x19841b941038206 0x24ba1b9c4d50cb2 0x31e22a7c97b0002 0x9122eac3a90b2e) (w 0x1e444d58cc10af6 0x8c496866518f2 0x2bf41a085bc8af7 0x138c34c895105b2))))) (q (q (q (q (w 0x24cc27584ad048e 0x15ec2c884f10b16 0x8c43584ad125a 0x1e3421b8af485b3) (w 0x714112821f0a96 0x161449985a90a3a 0x138c1d285f50222 0x2ca40a18c571982)) (q (w 0x1c2c3868a6d0f62 0x161c1ae83011206 0x45443584ad0cce 0x3940118ab3107a) (w 0x1e42088c14105b2 0x4440a1c66501e6 0x25c5fd83428223 0x383c1e9890d1426))) (q (q (w 0x1e3443584910d32 0x28c54f422582f2 0x234216cc81908ca 0x371c21d84d50222) (w 0x6640cb809513d6 0x24d432480330692 0xf4c49386951272 0x5e43c6816714ca)) (q (w 0xa9c1b9451d90d6 0x68c0b282c10186 0x141c0cc843713d6 0x5e43c680330692) (w 0xb0421b42a7812e 0xdac6e38dbf012a 0x1104493811111a2 0x1e3443584c509a2)))) (q (q (q (w 0x1cc1a6437382f2 0x3d46df81971352 0xd240bc878d10d6 0x197415a40f58152) (w 0xdcc07a84d50782 0xcc153890d0152 0x154c49c8935134e 0x6c407ac6950aaa)) (q (w 0xf042ae80a30272 0x1e3429a8a6501ba 0x1352153c22502f2 0x1b0a15ac55319aa) (w 0xf8c26a43c1890e 0xf0429c84dd012e 0x157407a82b487c7 0x5e43c683c107c6))) (q (q (w 0x28c01982a7044a 0x6bc2aa851c81eb 0x3d429781671736 0x26a207ac0330146) (w 0x106c26e42b5886e 0x44446881370e56 0xb9c49a87f106e6 0x28c07a848d09a2)) (q (w 0x24e41538927056a 0x1e3401983491cee 0x3d64d3822502f2 0x23fa153ca890781) (w 0x1e3402784dd1d0e 0x14bc49a822502f2 0x31cc468437381ea 0x33ec3cd86d10cbe))))))))) (q (q (q (q (q (q (q (q (w 0x27ac36387f100b6 0xd2428382b501aa 0x102c496832505ca 0x25c49a83731222) (w 0x24e41e084dd124e 0x146429d852f0a6a 0x13c11289330a92 0x8960bc878d01ea)) (q (w 0x1e3407a82a70ab1 0xca07ac22502f2 0xbc40194225868a 0xad617a8032854f) (w 0xca178c9910065 0x3f401942f385e6 0xbd617b803281fb 0x41a17bc2f90065))) (q (q (w 0x3fc019410785ca 0x3b6076803281ff 0xca074c0e90065 0x3e401940f181e2) (w 0x416082803281f3 0xca176c2ed0065 0x7dc01942f98632 0xc4e189803283ef)) (q (w 0xca18ac3150065 0xd040194319867e 0x7e60fc8032867f 0xc6a100c2010065) (w 0xb94101431b85ca 0xbae17580328407 0xca1a0c3490065 0x286c0194345938e)))) (q (q (q (w 0xdce54380328693 0xca1f1caf30065 0x2ce4019451d960a 0x15ee54680328aa7) (w 0xca2c5ca5d0065 0x2dec01945bd962e 0x176e5af80328bb3 0xca2eec8890065)) (q (w 0x1f1401945df91ce 0x17be5da80328bcb 0xca2fccb910065 0x2ff401945fb936e) (w 0x17fe5f280328bfb 0xca300ca310065 0x2964019418f831e 0x181663680328c07))) (q (q (w 0xca303c82d0065 0x55c019460d90d2 0x184e68d803282af 0xca30bc8950065) (w 0x31dc019437b86f6 0x186e41180328c33 0xca30ecc910065 0x286401946239846)) (q (w 0x18a66a680328c4b 0xca316c9690065 0x36cc01945d38ba6 0x18ce6db80328c63) (w 0xca31acc590065 0x29c401946118c22 0x18fe6e280328c73 0xca331cd8b0065))))) (q (q (q (q (w 0x388401946698f9e 0x19c657680328cdf 0xca33dc8eb0065 0xce40194683943a) (w 0x1a1659480328673 0xca344ce4f0065 0xb9406d409f813e 0x85610a803281b7)) (q (w 0xca192c2e50649 0x77c019406180c2 0x39617280e483bf 0xca345c2e513e5) (w 0xda4019468f93da 0xd3e172834e86d3 0xca348cc330065 0x13a401946a397e2))) (q (q (w 0x1a9661d803289d3 0xca1a3c3470065 0xb941d74437886e 0x6e00d803285cb) (w 0xca0ffc1ff0065 0x1401943af8a0e 0x21e0438032800b 0xca01fc03f0065)) (q (w 0x154401944af895e 0xaf615e80328a0f 0xca232c4650065 0xafc01943e787ce) (w 0xe261c48032857f 0xca146c28d0065 0x40c019445f88be 0xce16c80328207)))) (q (q (q (w 0x137216cc489018d 0x20f2244c4fd0a1e 0x20fa2a8c0010046 0x241a353c83d0046) (w 0x11fa357c0771202 0x2b6431a447388e6 0x20c05f447f86e6 0x1ace18c82f48d63)) (q (w 0xdcc15282af0189 0xabe25f859e854b 0x1fb21bbc4cd06ed 0x255226fc4df0842) (w 0xd944b6459f839a 0x541e4801686cb 0x1a2c08389b3097a 0x41e25884c518ba))) (q (q (w 0x330a1e4c645120d 0x289c206468b919a 0x4fc1c089b300c6 0x26cc585801280c7) (w 0x156235bc3bb098a 0x156a35cc4c50916 0xca4663867d0d36 0x13720b8c17104d6)) (q (w 0x1ae40b884e5137e 0x128c03186b70976 0x2204262865918ba 0x41a031c4b10cc2) (w 0x33c4d980170a56 0x12c4262800f06d2 0x1a6432182bc801f 0x31744838405190a)))))) (q (q (q (q (q (w 0x14d40bb84c5020e 0x1ada007c00f00c6 0x5d42518381025a 0x13140a08d5301d6) (w 0xbfc40040638962 0x5c60e787d6820f 0x41c25d8a4b0c92 0x3c0be84b10d6e)) (q (w 0x1be4262888100c6 0x5f42628c6f1102 0x1294031800f01de 0x19240af400f898a) (w 0x33c5a88b9680c7 0x5c4d985031312 0x2d14007850109ea 0x26cc0678b510a06))) (q (q (w 0x3c28084f5002e 0x9ae5a28b98819f 0xb435784610121 0x98c1f685c51a4a) (w 0x192c4b083951942 0x134a048c1ef1312 0x3284131c3ed1a4a 0x128413142bd872a)) (q (w 0xaf45a2809084c7 0x11cc1c6853103de 0x140c26281ef09ba 0x33c007850109ea) (w 0x25bc321896c8123 0xaf632e800f0a06 0x2594329831f0d21 0x22a41b183ca8653)))) (q (q (q (w 0x2d1446f8961109a 0x2d1440043298652 0x11c13188fb0652 0x140c09f8011000e) (w 0x196424580cf001e 0x14c44d98091147e 0xaf433084c50766 0x98c4da8402808f)) (q (w 0x140c0f8413f8766 0x14c40238177027e 0x131400780cf0916 0x5dc09f88870122) (w 0x33c00784c5008e 0x11e29880910916 0x13409f825310ed 0x140c02385f509b6))) (q (q (w 0x26cc24580cf001e 0x28fc1d984c50a62 0x5d409f40478122 0x14c4023814113aa) (w 0x122c067800f098a 0x190c6c340478122 0x13d428080470906 0xa4a007c00f0a06)) (q (w 0x44448840478222 0x2460b18404809b 0x8442cc8a450cc9 0x4fe1ae8734819f) (w 0x5de07c82f905ed 0x2912129c5970cc9 0x36bc6af42638422 0x1e44131876706a6))))) (q (q (q (q (w 0x51406a82b484c7 0x51625e810b0c92 0x9f2149c44f104d 0x39142b041e583ca) (w 0x172c170427d95d2 0x7e42ba42bd8682 0x60c1fa42e18b8a 0x73440d41838b82)) (q (w 0xd042e882f28653 0x1334281834486d3 0x1d7441c8aa28767 0xd7a1e5c83f01fa) (w 0xa5c1e5820100fe 0x7540e087cb107e 0x206c07e83771276 0x3f40aa4461836a))) (q (q (w 0xa5c1e583288943 0x133449d81d50f96 0x3f410088390942 0x118407e82b5107e) (w 0x11862e8815a8797 0xf2c250c647124d 0x3dc58a43cb928a 0x12ee2d7889c8963)) (q (w 0x14046808b7509b9 0x1ec59683950aae 0x133c1588885080a 0x139623b8b7489a7) (w 0xe5426786490a39 0x160e2c1815e8d23 0x160c23b81cb0fad 0x1a4428e8955104e)))) (q (q (q (w 0x12c459684cf09a6 0xedc2c141cb872a 0x1ec34881cb07da 0xe5428e8885080a) (w 0x72e59684cf0562 0xfd41f5807b0705 0xac4442890680f7 0x13ec0af43b7899e)) (q (w 0x108428e83b70026 0x170403d8475165a 0xe5444284cf0562 0x147432481cb03de) (w 0x88203dc395099e 0x18a0e5c5170bc2 0x122c23a81cb09f6 0x17041ca83eb0842))) (q (q (w 0x339c30a81ca8563 0xede51f85c1072a 0x32821f6c50309c5 0x92c101402d805a) (w 0x3c1db815e8497 0x92c31d43b78c92 0xe42268e2f1a76 0x178412a80db17a6)) (q (w 0xe5403186151942 0x1ec40082b10b82 0x18e1db8649128a 0xe540318b3702bd) (w 0xb9465040638c92 0xe54251807b00c6 0x4c23a83ee80c7 0x3284077815c8497))))))) (q (q (q (q (q (q (w 0x110c28784fd0496 0x3be1ca85c100c6 0x13f4077802d0305 0xb61ca80630886) (w 0x18e01685cb1941 0xfac251848b0395 0x7bc1c183fd0806 0xe5401686a30b82)) (q (w 0x120406640ef80c6 0x1a241ca80ef0496 0x255a077c5c1005a 0x71c4aa41838c86) (w 0x1f620e3c8271002 0x71c32184af039e 0x185420480cd091e 0x18c34480ef0aae))) (q (q (w 0xe540f7802d0d46 0x76a016c5c100f6 0x1ec67e86d30b96 0x33632187d880c7) (w 0x11d4324806303a2 0xe544ec848f0902 0x192417040638b82 0x71e271818281df)) (q (w 0x132c03181cb8982 0x132c0e54063805a 0x1b5454141cb805a 0x147c2f0864300a2) (w 0x1ec2f081cb0546 0x13042f083aa80a3 0x1441d541d1805a 0x1462f0802d0982)))) (q (q (q (w 0x1924319824712dd 0x1440e886431006 0x72c03d83950bc2 0x3be1ca80ef00a3) (w 0x1d9c11e8e3b0b01 0x19943cd87910de2 0x227449f85990422 0x844122866483a3)) (q (w 0x190c4b741db8b32 0x91c45141db83b6 0x4151800103b6 0x15d40f180ef03a2) (w 0x1ec1ca80511ac2 0x18c01684c10b82 0x74c15140518396 0x18e00081cb00f6))) (q (q (w 0xb426083b10755 0x74c401406380c6 0xf440e989bc81df 0x132c0318955092e) (w 0x844713402d805a 0x39bc2c540638412 0x3a1c34d41d18ce6 0xcac02781fd09ba)) (q (w 0x132c2ab850508e6 0x255441387d7109a 0x74c0e281cf0372 0x13e03d8801005a) (w 0x101203bc07709c9 0xb45a8861301e2 0x190c303808681e3 0x16ea043c4bf0c92))))) (q (q (q (q (w 0x64406441db801e 0x19240824191971a 0x4f409a873b0296 0x20c46c789931126) (w 0x14cc29a8531115a 0x1e444d584bf0a32 0xa2a082c1db0cca 0x32424881358366)) (q (w 0x172209ec4bf001e 0x1b44085813d01aa 0x1f940ed86650f36 0x41608284bf010e) (w 0x41427a852b0321 0x1e6c36884bf0216 0x21c3f281db0cca 0x11642ac4105801e))) (q (q (w 0x4f6251838507b2 0x140c212414b9132 0x12fc25e83a50296 0x76c33287990e62) (w 0x224a082c105001e 0x14d441886611326 0x196445681050a32 0x76c33287911356)) (q (w 0x1f940ce8594820b 0x4e40e1414b810e 0x137425180d1070a 0x3243918459090e) (w 0x3c44c84bf10aa 0x32629a80d508de 0x42c25e83a50279 0x226425f85350192)))) (q (q (q (w 0x20c2064c46f001e 0x1e6c36880c90296 0x76c33287990e62 0x129408280870fca) (w 0x4d2064c4bf08de 0x1f940e787bd08f6 0x32429884bf010e 0x32634b8c98810f)) (q (w 0x2ee2043c0870975 0x2fd2068c6190126 0x198444e41058a1e 0x33bc2df41358b5e) (w 0x16bc44e86431156 0x21c44f837d026a 0x21e45484351152 0x4d604980ff0335))) (q (q (w 0x4f634c83410cfd 0x1fb20a5c5390645 0x191422e41918a56 0x76e52981c389ee) (w 0x169211ec2b91279 0xaf468a424585f2 0x91411e80011002 0x70e0ed86990386)) (q (w 0xf40edc0011205 0x70e11e81c30682 0x1c52122c3b308b9 0x9140e142478dc2) (w 0x91632284ea8387 0x19242c781c38386 0x244a241c38386 0x9140e183d108ba)))))) (q (q (q (q (q (w 0x71407a854a8387 0x6e40e786a70f92 0x1362122c0230002 0x1a64248863d08be) (w 0xdd41ee89bb019e 0x21ac33382bb0596 0x1362125c0230002 0x418086fd027e)) (q (w 0x8c193879b0e1a 0x186c0f4893284ab 0x7a601181c90a96 0x10741f084631409) (w 0x1ab449c8027087e 0x5ec19d83330cae 0xde449986f70302 0x136410582fd03da))) (q (q (w 0x9046a7823f03c6 0x40e182fb02e6 0x1e442d686670a9e 0x1e6c378871b0f26) (w 0x8c19387990e62 0x5ee12a811b022e 0x152c0bd86490495 0x8c0e1856301ea)) (q (w 0x412a81190d4e 0x1f2432481e88233 0x16b400081c30232 0x1e64398879b0de2) (w 0x8c19387970f0e 0x13641d48d5e8233 0x18f432085f50b6a 0x26ec3e486990922)))) (q (q (q (w 0xaec16582c907ba 0x40e185630cce 0xc9c3c887670b5a 0xea4131417b8046) (w 0x1a9c26c86950a76 0xd741ad813f0896 0x8c19385ad0002 0xcec10589788303)) (q (w 0x1b6405b81d70dee 0x1aa449c83250dbe 0x19402f86570d5a 0x33c08c84d900d6) (w 0x5ec0c08d6506f2 0x1c6c38686f1048a 0x16b4193879b0f22 0x158c2a482fb02e6))) (q (q (w 0x199c2a780010386 0x5dc21d405f8046 0xc9407981f909d2 0xde419786571272) (w 0x42a485b9027e 0x19943cd871b0f22 0x1a6457e40658046 0x19e42f682b6819f)) (q (w 0x94422586950a76 0xcbc08580cf1266 0x1a9c38d83791916 0x21c03284d9112e) (w 0x265c1e881c300be 0x19943cd870d0f22 0x328a067c0010046 0x86c22585f50d2a))))) (q (q (q (q (w 0x1a9c067835306ba 0x19426c83a9112e 0x19943cd87910e1a 0x21c00081c307a2) (w 0x1a64238406580be 0x165c2d384d907ba 0x32a067c00107a2 0xdc01880550182)) (q (w 0x18cc27486a714d2 0x24e419280b703f2 0x24cc16787c90cae 0x42a485b908e2) (w 0x183201bc2bb0046 0x32e41e080c50146 0x24cc16787c90cd2 0x154324867b05f2))) (q (q (w 0x32ac353810b0876 0x13641d488971916 0x42b183d1006e 0x19415d8791132e) (w 0x33c332879b0e1a 0x8c0e1805f010e 0x10ec17c825c806f 0x3cc0fc86330062)) (q (w 0x13642dc832509d2 0x1a544998939049e 0x19415d80370d32 0x1e4400083d10a92) (w 0x17c04380cf0cca 0x321a018c0230386 0x1a54638805d10b6 0x4541ef40378a06)))) (q (q (q (w 0x2840d3867c80ab 0x17e06280bd090e 0xc9412183c70669 0x28c01b831b00be) (w 0x70c05780731852 0x25543eb8503099a 0x241c1e881cd0392 0x21345ae82fb01d6)) (q (w 0x209c01189fd036a 0x12b422e80fb01ee 0xc1c581840a806f 0xc941e3805912da) (w 0x28c61489831316 0xa7c32d80af00e6 0x255442687d7099a 0x218c0e681b50392))) (q (q (w 0x209c483803711be 0x27f407d80f701d6 0x12b422e83d10046 0x12b422e8853006f) (w 0x24c3a784a880b3 0x22416887e1017a 0x221c6df80a70012 0x196256845d0a22)) (q (w 0x151c48384471555 0x6a40d8816702c6 0x144464f80648143 0xdc256845d07a2) (w 0x1642cf403796ba 0x2201bc037104e 0x241a004c0890116 0x37941b986390b66)))))))) (q (q (q (q (q (q (w 0x1661898d79110e 0x16409880ff0bb9 0x20403a890680b3 0xdc4a24065810e) (w 0x10f449040378252 0xde094803708ba 0x10ea05bc6470fe1 0x2f625682a30002)) (q (w 0x30605e86610fe5 0xe72067c63f010d 0x8c4a440eb8c86 0x191c46840fb9272) (w 0x262c205896c8233 0x2c8c4a2413f928a 0x8c3e54177898e 0x12844a240238f92))) (q (q (w 0x60634c8a3b02f7 0x21a0d3c94516ee 0x177c4a541d784ba 0x7a62d685a3010e) (w 0xad20fcc1f9010d 0x3a4179420b81d2 0x90e31187d68437 0x48e091812d120d)) (q (w 0x18d2122c47d0fd9 0x92e7328619186a 0x235449480511229 0x13c4b0405192b2) (w 0x9760c7838a84ab 0x29da03cc079010d 0x3dc1bb42638422 0x96612c80868517)))) (q (q (q (w 0x34fa151c64312a9 0x278c158c5410a7a 0x252c67384c101e2 0x192432386451252) (w 0x28c71a42b789c6 0x25b2167c1b1035a 0x2002170c5930b4e 0x6d43db42e58c86)) (q (w 0x90c48342fd8392 0x217c12d82c68487 0x96e090812b0032 0x1f22163c6471079) (w 0x12ba183c7d70c8e 0x6d43ef43238c86 0x10ac3ee4333838a 0x6e43fa43338666))) (q (q (w 0x201a19aca431082 0x20ba19dc1cd0382 0x3e40748019036a 0xa4c0da83f686ef) (w 0x1fc3db437d899a 0xe0e403882f0392 0x6f400c807f0f69 0x56c0908383036a)) (q (w 0xa4a00cc155185e 0x38040ac807305fa 0xdf400c80fd06ee 0x7241834019862a) (w 0xdac30880fd0526 0xc5400c807308aa 0x9be22e826e85fb 0xea412643778c8e))))) (q (q (q (q (w 0x24b427889f70cca 0x8241bb892713fa 0xc1c0518b33140e 0x54407e82930392) (w 0x377402583c705fa 0x49c18a80af0cbe 0x924306404b8032 0x544124c0f901d2)) (q (w 0xd42126c127062a 0x34c0b5821b0af6 0x1334323890708ba 0x310a0b5c07f098e) (w 0xad42bd81e31b8e 0x16b410dc79b0de2 0x24d448882fd864e 0xc1c65c808702d6))) (q (q (w 0x133426882930392 0x93402d82491bf2 0xc5400c81270096 0x1200cc14102ea) (w 0x5ae316804b8c86 0x15ec6e342498032 0xbc15a424d88aa 0x9241268907005f)) (q (w 0xc54093868f1546 0x642e8814102ea 0x2704530896c8527 0xf2c321884d1316) (w 0x131c2a483150bca 0x20fc4d1810886a3 0x6f4423884d107a 0xa4c30b8089060e)))) (q (q (q (w 0x55426384d1099a 0xd4418a80190ba2 0xc5432d81550cbe 0x6431680050ba2) (w 0x6f412141098526 0x191c12d4243909a 0xc1c0de82c684b7 0x90c12d807f06c2)) (q (w 0x42409581210292 0x5e40a08175062a 0x262a084c2930032 0x42c124884d02ee) (w 0xa4c084815102b6 0xc5432d80190ba2 0x70459189588033 0x42c42680190cb6))) (q (q (w 0x4260978945024e 0x5263be81c1105d 0x12a0bbccf70891 0x42409781c109c6) (w 0x18a408481e10032 0x49c09581210292 0xbc0a8404b8032 0xbe025831501f2)) (q (w 0x5441268aa30ef9 0x5040ba83150ba2 0x7a410d83268213 0xc540a0817500b6) (w 0x22c48a8955010e 0x1f3418a81511972 0xbc084881d0392 0x2552084c0190096)))))) (q (q (q (q (q (w 0x3f449481218c8e 0x42600c88410212 0x1744413864713d5 0xbf4413412b839a) (w 0xa3c0458087102e 0x5d417d833b0056 0x16c0ea81cd0282 0x12c084812b02a2)) (q (w 0x22e0b5802b862a 0x9341b580a70141 0x17f4045884d0fae 0x640a081750986) (w 0x4ac0aa815103aa 0x196c18a804b0212 0x1984687408b8056 0x2a8c3ce40a1862a))) (q (q (w 0x22c0508177049a 0x75409581510056 0x5040ba83150212 0xae017804b0032) (w 0x207431682a30009 0x6401581b50382 0x1fcc0be80b68033 0x640ce8335017a)) (q (w 0x1a0c163402b8372 0xae0158643109e 0xdac5d18137044d 0x17f43a684a9056a) (w 0x5e428285cb03be 0xbc1a480ea805f 0x1192025c6610056 0x28609b808b8c8e)))) (q (q (q (w 0x1b1a084c0bd0fe5 0x6a40098185090e 0xef418680490e56 0xf0401940498146) (w 0x89415386471422 0x1241888dc706ce 0x42400881cf060e 0xbc02580a10116)) (q (w 0x5e400c8661077a 0x67c0c940118056 0x1f32015c09307c6 0x71a017c7b303a6) (w 0x64330810903a6 0x6470980118022 0x12342b484e68067 0x303c1b6847b090e))) (q (q (w 0x12e05380ff0126 0x16f404985e5017d 0x4c46ec805901fe 0x4ae1b580a7077a) (w 0xdcc09880ff0055 0x2132015c12b110e 0xcc015812b85de 0x2002015c0190022)) (q (w 0x5c4097c0110032 0xae008802b0293 0x1b1a0a4c0110291 0x2c4c22a8dcf012e) (w 0x221c051816d1b8e 0x25c3f6416b8922 0x16411783bd17f6 0x124432f83110e56))))) (q (q (q (q (w 0x18e4483417782d6 0xdac6e3837305e2 0x221c0b581770327 0x5de443819282d7) (w 0x313c551804b120d 0x197c1888059045e 0x12e0b5843702ee 0x115402482a505e5)) (q (w 0x2d9415340498622 0xdcc3018a79153e 0x3764024836b1b8e 0x12c00380a30836) (w 0x4bc0dc884d110e 0x44019802b0292 0x461288790800f 0x206c32386430085))) (q (q (w 0xf408481c51042 0x64003865f0cc2 0x206c000844e800f 0xce41486610057) (w 0xcc00c86430079 0x30400c803d038a 0x4f2019c019007a 0x2002021c50b0bd2)) (q (w 0x36fa024c0190182 0x12e3eb845d0b96 0x1662e583470579 0xc1c060c64701e9) (w 0x99c28586610096 0x1240e7804300b2 0x30422e40438066 0x17ac213404b860e)))) (q (q (q (w 0xd5457a8c8909ba 0x142c1a0804b0b96 0x12a02ccdc7026e 0x242025c059057a) (w 0xebc17a8197006a 0xd62858341086e 0x174c01a86610095 0xcc02481cf0086)) (q (w 0x2540ca403583de 0x102405980ff041a 0x176c09d84f902ce 0x277c0cc40438a6a) (w 0xb6c0b68bb90346 0xdac6e38373012a 0x2fec13c404b8922 0x373c0b68af1012e))) (q (q (w 0x241c09882cf0146 0x1660258491026a 0x29c1b680971b9d 0x24624883730586) (w 0x2a409884990b39 0x14244ef8dcf0e56 0x3b40cb40b38922 0x2cc02c80c182c6)) (q (w 0x12e3eb804b0122 0x22c05080a30351 0x1660bc81970b96 0x172c045818501bd) (w 0x8b82f2 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,139102516093015),(1,170982581846071),(2,138548733771828),(3,12349530164),(4,76472970765273749857050711),(6,119860593524869),(7,123709488275657),(8,1697926886091186238),(9,119860593524871),(11,119860593524883),(12,12282175540),(13,1031441425005322292),(14,25388475337673277540737030),(16,465560778405296640293640415946263891214352),(17,1139528367697166352),(18,13208945173718607781929),(20,1139527814182871127),(21,1139528363938881564),(22,132506520821961),(23,123155504037904),(24,76472860089295311148228663),(25,12282200116),(26,1139534413065084980),(27,76470424862389999208898680),(29,8560320691077555454101),(30,10470228088),(31,76776124679011271674404916),(32,9408924968811622899871),(33,4564084443545347884236394537730100),(35,524947329865454849784789000217),(36,12281348120),(37,4888617842812064701902819271540752),(38,5131974554688388895184877714333721),(39,125908377215096),(40,5152328795645727974979304413626440),(41,70126220906302428157190279),(42,4685936913317500477465),(44,36557624007430649316557362035529031732),(46,1148557008301678808),(47,5132006769238965073742175545655428),(48,1062975420436095028),(49,71939646448099337735315495),(50,657605269384003624),(51,1144045709810942134),(52,8080633258427125235852),(55,139648446742625),(56,572023680109305878),(59,7969925795479465107591),(60,84121834545192),(61,125908377215129),(67,1376296),(69,4219177000513970207498312843468852),(76,140201960456276),(77,116558702215193),(78,5645361291824506896504),(79,42041399413999077003695193706546102324),(87,8301967165713808564359),(88,657599221734514775),(90,9445746396616157954207),(91,116558434082840),(92,8486511172590022500448),(93,14094348370055435001918),(94,83571004596248),(96,8117414156583860068404),(100,1148550411231813822),(101,9335034403677772824780),(102,138548129767440),(103,1031427681042202664),(104,5172611198598000137694654288142388),(107,8486484173537817460935),(108,15503179896),(109,9335092916379678318617),(110,76472860107361394892087380),(112,572023680109625399),(113,9445872500154771898583),(114,1139537709519003701),(115,8191345248066774179987),(116,84122639949876),(117,138552828133497),(119,138548666663009),(120,8449577176790337634356),(121,1860056470931300377),(122,76472860080309007312625748),(124,84122639835188),(125,1144053407936053374),(126,117108257234996),(128,1080981019094589574),(129,66498779175495411019382836),(130,7859236316688510255249),(131,15302066200),(134,4685968447862754172969),(136,626461740363005135755424489497),(137,1842034377115516977),(140,116560447348790),(142,1148538315798208669),(144,15033172053),(145,968358042658701432),(149,10604445816),(152,824246153117728888),(153,8191327264457341788307),(154,8117414155483543019572),(159,76775276011639157526609993),(161,4686017987457581506585),(162,46527483082259150262295334162652143624),(165,9445746396615620681873),(166,99136086636478846428848196),(167,1085469776657268881),(171,564565947324812459414817767476),(174,80273342496821),(175,16912416821),(176,140754468577468),(180,100066027552793),(184,9664659481),(185,1491011),(186,1335320),(189,14363033686),(190,1013428127953821748),(191,544757999522153730336105742449),(192,9335137994716412035158),(193,138553498476640),(199,7969898764532966268980),(200,8302039254097527931000),(208,954843394345042041),(211,1139543211977130070),(217,8302034751048126169245),(219,572017629976780822),(223,123155906789520),(225,1139536065151549513),(227,123159664599136),(229,8892362084954149953632),(232,42041724011790268927789950927698673716),(235,8560118009300698333224),(236,1139528367697477686),(237,139103522725975),(238,933476915841682148304714448951),(242,89464532510094128935411720),(243,125354795368473),(245,1139533859148005463),(246,1139543212379906212),(247,163),(248,16912769145),(251,92919806599220),(252,125905154768936),(254,77077322994646862515134621),(255,1013430326977044532),(256,125905155432500),(257,774711505958502453),(258,1026915284316102788),(259,9445746394417000456393),(261,828752501658509364),(262,549710363957796167558068674705),(263,631425893485965129096285642909),(266,631425893485996649898247995444),(267,10847144907794660253702),(268,1148557009375502524),(272,8707908163813171175630),(273,15237474523479364001817),(274,103915459944500),(277,819750800968704134),(278,1035927981531660455),(280,1035927981732978822),(284,572023680109625406),(286,15302574166),(290,8892312543159427145848),(291,176477455179807),(293,5172611198900231592598311581843508),(295,15237582624166085582921),(296,1860056472676524094),(297,206716307038281),(298,117111478222948),(300,8560118003803140194344),(302,594276508267661589311132983348),(303,125357748330568),(304,1013428126947205273),(305,2109625638609076444636702149255176),(306,126457260597391),(308,9445746396066469290143),(309,2064612),(310,106390158108042179981795401),(311,117661972234325),(313,572008833883758614),(314,138548264091780),(315,140204644991062),(316,102266259734690),(318,633901773564549398249499918456),(319,7969682573058819367045),(320,116558031536260),(321,231451358846998),(322,1013430876867567812),(324,76473450493253093336817872),(325,123709353599129),(326,631416521395993790661925150772),(328,712789),(330,1148557009375371469),(331,6789117975588439728263),(332,9445881516150522314959),(335,1139543211977121945),(336,14228062295),(339,103366442385460),(343,69219305198682468769243342),(344,8265145765949974241376),(345,9445881516150522347727),(346,101166076821556),(347,9335061418125154000992),(348,14362124374),(351,1085494519158644788),(352,7674750845609181282439),(354,8597155632979574562964),(355,116558836736030),(358,932341889620869256),(361,10920981455022487576612),(362,1139537164662710374),(364,8892253978218370007176),(368,126451421356105),(369,4686017987458655248425),(370,10201571352),(371,7564070381167729320071),(373,103916265316404),(374,101715899752500),(378,103365100077108),(379,846777896022474804),(380,101716168220724),(383,125354527105048),(385,9445818456959042101453),(386,8117526762517597233299),(391,125358553636964),(393,101717107875892),(394,101717107744820),(395,1139536058171293783),(396,103916399468596),(397,101717040758837),(398,9335137992517187469517),(400,89464975092337560468619289),(401,138546585698328),(402,9372085527150213128245),(403,206716306792489),(404,117658213949526),(405,9445746392766927315089),(408,125352446558295),(409,10604478616),(410,15033680024),(412,631425893485978639895167754292),(414,11806479219254102401053),(415,139100906020916),(416,139100905775156),(417,1139514621251829917),(418,990910679572750388),(419,1139536611417161780),(422,557135586046644744229106024583),(423,76170443977819527712964661),(426,8080633274370178130068),(427,446467747392665424327541270107945043017732),(428,626470203729587025750044909702),(431,69218862224589580804358277),(432,959350843404001413),(434,15436906598),(436,1139511871331835956),(438,8892344049661161619596),(440,105015575683230),(441,851275997957562420),(445,990910129816936500),(447,99135717629532080812924953),(448,887298196832829572),(451,7969898764533369086087),(452,594276507640359697515453489204),(454,8043748802220925706402),(455,8449622214436684669076),(456,14228103288),(457,1085494519158907081),(462,138552828133500),(464,1736829),(465,1026932878649892996),(467,8191327264458080379030),(470,72845455396146612872118417),(482,8449622213886123122823),(484,80273342496869),(485,8449572657244570042420),(486,1035945575462789254),(487,6936818032266821402764),(489,9445746396065931976861),(490,72846304058987637320040653),(494,1139542655241158743),(499,8301994212603360124980),(500,17046683733),(502,9335047914476721348704),(508,15053020595190753755202),(510,923326993851793540),(512,76774980719650129266786446),(513,932334193106534532),(514,131951194325124),(515,4464440867097980248089),(516,986377388634980484),(517,4685981958111276752969),(518,119860593524899),(519,12102005474083973177412),(520,1080981016678367319),(522,16107044949),(523,7933005262641651941521),(527,1080932088410931287),(534,131955623403632),(535,1139543212715417820),(536,138551887863880),(539,1080950232232017972),(540,77379554481075717401731192),(542,1139527817203261593),(544,117661972496408),(549,139652204839033),(551,116558702518300),(552,8818584112558756847766),(557,14363033720),(558,139102583947384),(560,7969822188495894020148),(562,7822090597270244720668),(565,126458065264742),(569,1080987620258488521),(575,5172559195142712139902418035023924),(577,1013431426489106552),(580,1080985420899664029),(589,1139534415615606868),(591,4401810305995681375456423547379846),(592,117661972242518),(597,77380587593307340670255156),(599,138546787024920),(601,13208440776058034905161),(602,123159530381408),(603,72846488539946319787450513),(617,8855468603404606578841),(619,124830962956175188397842457),(620,1139537163924217958),(621,72846562295392469364818062),(622,131956026753228),(623,1004424226965930104),(624,1139543212245655772),(625,1139533865389334624),(627,39881302521181483182778977934707425413),(629,1139536064412590180),(630,2150173130585465956269840052797468),(631,9664659485),(633,9408924968811622957215),(635,1139536064413335652),(639,1139542661952815261),(643,959370085729984564),(650,1139537157682937943),(653,15435874389),(654,972894630654976052),(656,572019281995685929),(673,9445746396616225038481),(677,1139528367697264668),(678,111225861386506744732450857),(680,1139497575264215070),(681,968391031027605556),(690,7969961827575153287321),(691,4685981934469159133206),(692,1080987620459790493),(697,846789072499021894039684702233),(700,1080990367828877417),(703,4685968447862754230310),(709,1139514621251829812),(710,77380587588825184338616521),(711,15301804085),(720,125351909728297),(741,117108525670452),(743,307042076661112988414421516332),(744,86321931657268),(746,4464575984432985858073),(748,1139529467276009524),(749,968361341596360756),(759,1148557009375043636),(760,1135039063399170237),(761,1135037413527748780),(764,68916889244802979571408948),(765,972894630990356532),(766,7859141733400089698356),(767,959348643239198748),(768,1153060607928541236),(770,1013430876732858420),(771,9335065929424986906676),(774,689132665597231156),(775,3837386676580274069545),(778,1139531116745236676),(780,631422264347052794260856381492),(781,9335137994716411568180),(782,7969961814927749570612),(785,7969822186296333869108),(786,1153060607123234868),(792,631425893485965129096285642804),(794,77075441242078467832651828),(817,77078356079875578777509940),(823,55617007907890002828402740),(824,9334881253798960111668),(833,1139527816062410804),(834,1139538264442904628),(836,1044961021121306676),(837,4685981958109129007126),(850,1085495068914458676),(852,1787965337157812228),(853,9408839379524156366998),(856,7674750837912398561413),(857,842263300809064500),(858,140754468700333),(863,21761550277852453192908804),(867,7674561686727914750087),(871,42207532655818064223487422192606650504),(872,3547417),(880,227054990057503),(881,900799098364567561),(883,3350823),(885,3449129),(888,3547433),(889,14942340130748496445506),(896,125359358943328),(900,15302656096),(902,3547447),(907,9445881516149314019487),(909,3547457),(913,8302025743299115614367),(917,8301967182756440096913),(918,38387564200843729929641992),(919,1040457422299799716),(920,3514697),(921,8228180198764080906376),(926,1026900988382969956),(927,900800198816596040),(928,954843394345042004),(929,1134987379439861884),(932,4685981958111478079561),(934,959367336615452819),(936,77078319244940828349309135),(942,963850593599782998),(943,819735405523927094),(945,3514721),(946,1035908187637710950),(947,3383655),(948,3449191),(954,684627416702812184),(957,572010484828921878),(958,1008886589873487968),(963,3481969),(970,1139534415280119956),(978,314470926191642825358326612016),(988,572010484828921881),(993,1441221703773904944),(1014,119860593524856),(1022,13577312604388730732585),(1034,8892362091551219982469),(1052,689133764974657566),(1065,1139534415078301844),(1067,138554573168781),(1069,1153045214430691535),(1074,9445818456959310536905),(1084,9445818456959444779153),(1088,1031445275377049801),(1099,170430141227039),(1125,1148541614803345562),(1153,15302557817),(1155,80273342496888),(1176,8302025743298780012703),(1192,9335137994716411928752),(1198,210015244632123),(1214,1031444175731146949),(1215,42207877481547381159018756632776679560),(1223,1540287703718486089),(1226,118761551700173),(1227,3383639),(1231,154485544902678),(1232,1720444884228038718),(1237,3383679),(1239,7822108621017824526366),(1244,9335052420825128099997),(1246,977347095474798616),(1256,977365238222061640),(1266,210015244501047),(1268,131956697145456),(1272,163281637924902),(1278,689132664657707060),(1303,9445881507353825247391),(1305,7969898747490334834833),(1306,125354527137816),(1307,170432825581606),(1312,1044961021927170212),(1315,3449175),(1319,3449161),(1322,572008833883758630),(1327,31435539689723368883929156),(1330,1139531116677685405),(1331,1139538264443166921),(1333,76774980719648479999344782),(1334,3514711),(1335,2810167),(1337,69825297047590),(1338,188570405363750),(1351,1139534415213011077),(1355,1396163716931960863),(1357,227059285286982),(1358,140201960308790),(1360,3800421132487614603289),(1361,716158662482231443),(1366,594278926303840326245927731336),(1367,77380661380295180246335647),(1369,69824827285535),(1371,7010478906672111837326),(1378,1720444883154165815),(1379,1441214007326769193),(1381,89464347903039054343880729),(1382,89464679944432381115809817),(1384,99136086640974748803276808),(1385,7674638264415529607304),(1387,76171182140351089174880404),(1390,71937838568131166416920721),(1391,9445872500151751557277),(1395,515045625780947561594412564625),(1397,972878684850667653),(1400,855787295844065437),(1402,626464157218722869561510830228),(1403,1035937873579024425),(1405,16913170553),(1406,1153060609002873020),(1407,8855473099851636269140),(1416,70125556787483129102409863),(1417,549700692145365843257385468049),(1421,8191183131675536384150),(1424,77078356133923176916386005),(1426,8855121781692070961176),(1431,101717040627753),(1433,59847953106111429574983815),(1434,1080973869852729385),(1438,1026930674324349033),(1441,138553766936697),(1442,16913301625),(1443,77380144799411771899838671),(1448,1031442526463664276),(1451,4685981958661636284457),(1452,15302557780),(1454,716156463525953656),(1456,15301804117),(1457,1867988),(1459,1085494517682479270),(1464,1148557009039925468),(1467,125358687854678),(1468,14429388902),(1472,1004420928095117432),(1475,14429438072),(1481,990910129817329812),(1483,15301845112),(1489,108312969494662),(1500,8892262985418564313228),(1507,14228062309),(1510,227053312335894),(1511,210022760964190),(1512,999917878961037335),(1514,8412688192242478907524),(1516,8892262976071775912072),(1521,8855446076609772716231),(1524,139653278580861),(1530,8117490733720443977873),(1532,7674638264415529607308),(1535,6493970066010503446663),(1538,170427993546777),(1539,1067478469435760772),(1540,12101960372664677203976),(1542,13577312605488242302993),(1554,1860043277261791305),(1560,1540287703248461831),(1568,6789108968389319204997),(1571,314470925933311835585707712529),(1578,12618036865012607426579),(1579,1540278906014588953),(1583,111225861422538290866479152),(1585,633893310382813301946463748241),(1586,170434436251703),(1588,9445881516150320652447),(1589,9445881505701805940886),(1593,10330568524683177787400),(1597,8892253978219175354504),(1599,9445818456959444811921),(1605,1540287703248609302),(1606,1396163716931960851),(1617,9445881514501254660255),(1620,1139540462392541341),(1625,1139543212447015076),(1629,118761551667348),(1633,1720444884228038711),(1637,8191327264457945768071),(1643,572013783833567273),(1646,7969880750134456926341),(1649,1148557009375502556),(1651,1139528917520589001),(1655,1139528917520195737),(1661,206716307120201),(1665,1080990362527146057),(1669,12281954424),(1674,10469965849),(1678,9445818456959444689053),(1679,1139534415213011140),(1680,500916249433740747871160036878566971506754),(1681,1148541615004549240),(1682,999917878961578119),(1685,1819524075560099884),(1690,977398225181523992),(1695,1008926177124515936),(1701,119687567288493311217205314),(1703,89464975227449398050234376),(1712,1085497268072390852),(1727,1697926885419704361),(1736,111225344864159681416372293),(1739,1148522919883980959),(1740,59243416400319521383055493),(1750,9408915957763271942264),(1757,6494042131301458346120),(1759,626464157218677831915835392145),(1763,860288145685758111),(1765,12281905254),(1767,1013432525396369528),(1771,999886538518151231),(1772,1013429776952729720),(1789,5111761501465224958596606862622853),(1796,10201530465),(1801,15033630840),(1802,1148540514217484408),(1804,17113743462),(1805,15033368601),(1819,8892344073304957091960),(1828,6862963503626974257287),(1830,711634717661126679),(1841,1085495618804056136),(1842,8892267488468435869832),(1846,10469965921),(1849,1139540462795194525),(1850,38387195238940657974698025),(1860,9664659553)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2745295 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24609b872b0025 0xe0432384a90e81 0x22c0cd80970122 0x1640b38165029e) (w 0x16606081350922 0xb6c0cd808b0331 0x124402c8dc7012a 0x62418581a880b3)) (q (w 0xdcc6e380a706da 0xc240d5408b844a 0x14140754091835e 0x12c01a808b00b2) (w 0x1c0198049039e 0xcc02580cd0cc2 0x12e01a8049039e 0xd402581f1110d))) (q (q (w 0x12a44be826a8097 0x14140a585cb07a6 0x196c01a869b0066 0x28c04840598096) (w 0x137420281670a5e 0x52c02c848709ce 0x14142e5874d0656 0x1c025869b0066)) (q (w 0x10a02cc65b006a 0x14bc63180910146 0x2d426a404382ce 0x10c26e8543090e) (w 0xbd2021c1ef0ad2 0x1354061820d050e 0x157c0c6818b030e 0x2a40a5847b0122)))) (q (q (q (w 0xcc00c80430a72 0x12c32d869b03de 0x10e02c8007006a 0x2fc16080830805) (w 0x52c04881630316 0x16624685390152 0x58c0d286b107f9 0x25c1738437032a)) (q (w 0x1642b484dd0aba 0xcc021848d07a6 0x1c025869b03de 0x1f5a021c65b006a) (w 0x73c01a8043019a 0x197c4a640358092 0x12e4a985f70087 0x190c48a82b712ad))) (q (q (w 0x2a46eb405999f6 0x144c27f86870562 0xd04271867d0276 0x175c025818312aa) (w 0x640e7802f0066 0x254c02c87911356 0xd44aa865b12b2 0x10a025c04903a6)) (q (w 0x1e5c3c3804b18be 0x21c4a982cb00b2 0x255432d89590626 0x1240e98007006a) (w 0xd432289548087 0x2b72025c04903a6 0x1acc1b9814f179e 0x2b2c0f1820905ea))))) (q (q (q (q (w 0x1e4437889ab0642 0x72c48a83270f36 0x21cc18980870b96 0x12c4a584b512aa) (w 0x640e7802f0066 0xd44aa865b12b2 0x10c02481d3000e 0x12c1ba82388097)) (q (w 0xd44aa865b12b2 0x36fa025c04903a6 0x2ee41768d3f0a26 0x17a404a82db0536) (w 0x138c532820d04ce 0x60c43989550682 0xbc019804b0a32 0xd44aa8019039e))) (q (q (w 0x10c02481d3000e 0xbc32f80b8805f 0x1240e9803512aa 0x4aa003c0070626) (w 0xbe00c80070c86 0x154441f817d058d 0x1240dc802f109e 0x1c19a83330256)) (q (w 0x170414440078032 0x40ec40198916 0x191c46f402f91a6 0x14ac298840c8067) (w 0xd418f8144806b 0xbec5d184bf0736 0x104c27640358282 0x221c00781a08087)))) (q (q (q (w 0x32cc13a40498702 0x1d7a025cba3080a 0xe943688661006a 0xe1412984070f36) (w 0x170c043806d0eca 0xe0402585b502ea 0x12439f8405120e 0x1cf201ac9070342)) (q (w 0x221a01ac0350792 0xe0401a875d0162 0xd40e9877c806b 0x241a01ac38102ea) (w 0x5742a9875d0002 0x1fb2024c743006a 0x10241fe87430002 0x1dd2025c1ef0806))) (q (q (w 0x347c3be804903a6 0x12c3ae8743006a 0x1262e38086806b 0x36a025c48b08e5) (w 0x17fc23240598282 0x22e2a08cca8107 0x102048c44709bd 0x1a5c159404189a2)) (q (w 0x2c61fd83d48143 0x852059c4cb040d 0x13341ac40b5805a 0x2fe00081108173) (w 0xa32055c0ab0699 0x16640864015802a 0x2e00580d08183 0x21a066c67503a1)))))) (q (q (q (q (q (w 0x7cc04340d185ae 0x37e2e1808681b7 0x21a075c5b9010d 0xb7404340ed8b8a) (w 0x426168808681ff 0x21a044c089010d 0x23c043408d811a 0x2160428086811f)) (q (w 0x21a040c081010d 0x1f4043407580ea 0x4460fb808680fb 0x21a097c313010d) (w 0x87c043413b843a 0x5160fa8086827b 0x21a0a4c1fb010d 0x95c043414b85f2))) (q (q (w 0x5ae119822c810f 0x8120b6c2330455 0x8cc10141758466 0x60e11982de82ef) (w 0xc6a0c2c2330b99 0xd414041878466 0x7e42b840358c86 0xd601a89068313)) (q (w 0x92a0c5c0df0ae1 0x64e044802108b2 0x676256803109c5 0x24d20cfc0ff05b1) (w 0xe646fd41a18caa 0x14c40c841a38292 0x249c29a883c8323 0x178c1cd8574834b)))) (q (q (q (w 0x244c0008430835f 0x132c280839b050a 0x6bc32481f88397 0x7460e585ad0b0e) (w 0x169c0e884111285 0x14041cd82850396 0x17ac0af81f88397 0x260c2b685710b56)) (q (w 0xe6c2c383ff0162 0x2c626581cb1242 0xb844c185e30441 0x161c0e589210162) (w 0x2c626583ff07f6 0x24843eb86e315a1 0x74604b803c8397 0x1334280839b0866))) (q (q (w 0x9c1ab41d9890e 0x315456582410426 0x1b41d48a470dd6 0x1534685402786fe) (w 0x9a0efc98312da 0x1e140ef4027949e 0x178c4c182cb004e 0x158c24b81d90bae)) (q (w 0x2a8446f89050162 0x132c49084cd1002 0xe6c142894512da 0x133440081710a02) (w 0x178c06f82208163 0x76605883ff07f6 0x20040e781d10fad 0x37640b841d1899a))))) (q (q (q (q (w 0x5c40e8843282e3 0x14041cd84cd1002 0x42c58941d187fe 0x263c64588df0a32) (w 0x77e1d4888718ae 0x193c081810917f1 0xf409581cf0fae 0x7442f588571312)) (q (w 0x200444383ff02e2 0x14040ec80b1099a 0x16602c815e8163 0x11606380450185) (w 0xa1405880591289 0x133440085010736 0x12a42e5803c80b3 0x14041cd8059099a))) (q (q (w 0x200c00087f080b3 0x30e03c80348163 0x562081c0011221 0x47c01a41718112) (w 0x94024411f824a 0x6da012c6410c7a 0x154a024c363021e 0x44417b4125873e)) (q (w 0x8c412c40f981f2 0x3924483411183ae 0x6b40d8816302ca 0x189c23185ce835b) (w 0x6c62fb859b0a9a 0x25540dbc4ad038d 0x74603a8bfe838f 0x3400980170069)))) (q (q (q (w 0x4e2988b46801b 0x5e06f81f91965 0x75e40a83c50069 0x23820c1c2a90305) (w 0x15720ecc96f1542 0x320f0c4f50a5a 0x13d402541e988f2 0x7c6265855f0ab6)) (q (w 0x7c429b852d0019 0x34414d40b38166 0x5720a2c145012a 0x4620aec079010a) (w 0x71c49d41f18cb6 0x44e08983f883e7 0x196449381d50041 0x2444496893308ce))) (q (q (w 0x1e644cb87310c8e 0x7c42bc86650f22 0x249a010c4b50282 0x265c34086590ae6) (w 0x24443f886650f22 0x840f885790c8e 0x7d663d800c8043 0x7de0e980070fd1)) (q (w 0x7343e481931031 0x1b84398883d03aa 0x19943c88799132e 0x21ac324865b11a2) (w 0x196449381410b2e 0x191c488892d0042 0x64e0e987f08043 0x8625a86470042))))))) (q (q (q (q (q (q (w 0x13720fdc14b0795 0x1140628097014a 0x121c23d84dc808b 0xc454e40a5808a) (w 0x244432c8afb124e 0x32010c0210c8e 0x12c49842038152 0x5162f68144840b)) (q (w 0x25406281090c69 0x81e04682c10146 0x19bc12c813b0221 0x7e432d808f0296) (w 0x1924010890301da 0x24a40c9864710d6 0x52c230420d8c8e 0x1012109c4d1011e))) (q (q (w 0x14ec04180150346 0x123404680f5040e 0x73c0dc87c9107a 0x84c3f8817910d6) (w 0x84106890301da 0x24a2041c6470c92 0x191c0418819039a 0x12c02e8afa811b)) (q (w 0x964088805707e6 0x52c04780ed03f2 0x15e01084d10c92 0x3d6268825d02b1) (w 0x196c04680571205 0x15c0e287f080af 0x15e32380831032 0x240c43580b515f5)))) (q (q (q (w 0x84324864700ae 0xa6c21184928043 0x15e04a80c7059a 0x20f402e804b145d) (w 0xc444b891113a2 0x8632b802080bb 0x299a041c4290be1 0x17ac5b8408d8b6e)) (q (w 0x8ec0f186b2818f 0x5e610482ad04f2 0x352a0d1c6950c01 0x30940a687fd0832) (w 0x7c35f86a908ce 0x30c41698d4f191a 0x1bc438682cb0422 0x1cc43c889970f36))) (q (q (w 0x19943cb87870f32 0x196c46880990b52 0x249c494814103aa 0x24bc47489330cb2) (w 0x24a40c986470042 0x174468401f8c8e 0x152432c89270cb6 0x19943cd870d0d2a)) (q (w 0x191c49985a9003e 0x68c04d405d8042 0x24dc02e87f10c92 0x7e3218647003e) (w 0x3202ec1d50f91 0x2abc196816102de 0x17bc255858b1b2e 0x7bc3498c690c92))))) (q (q (q (q (w 0x7c4370883d003e 0x196449386650f22 0x1fc0fa409b8c8e 0x26c57d400b8016) (w 0xcfc0a7805c8137 0x2d44958161004a 0x7bc34985e70c92 0x1e443b386471252)) (q (w 0x244457d801f0902 0x14fc2a28c25001a 0x1b8441e809b0a32 0x249c332879103e2) (w 0x195c323892d0cb2 0xce4557849a804b 0x19644938a97107a 0x7bc10886490bde))) (q (q (w 0x1c3400f86970042 0x26432389370f36 0x7c433280250c8e 0x166404c401f8c86) (w 0x7e3238021003e 0x8603a80810809 0x21a012c4fb0019 0xc8a02ec1f901be)) (q (w 0x25c0cf40758c92 0x26607b8bf48103 0x26e26180fd1975 0x2d64018ce70fdd) (w 0x58663d82030189 0x5840c9c47d0019 0x6b20b0c0ff18f6 0x7bc04980951b2e)))) (q (q (q (w 0x6b6027858e833f 0x24820f8c97d0b1d 0x25b4170858904aa 0x80e075856e83eb) (w 0x2532103ccef1cd9 0xd74128420d85aa 0x5161a58144842b 0x8401a803900ad)) (q (w 0x36fc0cc81d102c6 0x254068834b04ce 0x121c006403983de 0x179c217419988f6) (w 0x1c8c53280dc83a3 0x73c3eb89350256 0x1a5c68e800c81bb 0x22404040a18142))) (q (q (w 0x38c009800c8103 0x642009c699063a 0x38e263801303a2 0x14c40d081f11a3d) (w 0x17c3eb41d18a56 0x1e0c1bc8c0d0576 0x85413285f70e2a 0x12f44b681f506ba)) (q (w 0x4b4692865d11be 0x2e43308a8f1242 0x131c19b8935001e 0x209c07181d11306) (w 0x2e60848dba80bf 0x1cca071c21112e1 0x14c4157412d88a6 0x13f400641d18a56)))))) (q (q (q (q (q (w 0x2ee43f641f18a1e 0x86e0d681a0842b 0xd0a10ec1ef04f1 0x7bc1b9421f83de) (w 0x89e0f7849e8443 0x17f2115c1ef0b15 0x7bc1c6422d83de 0x8c60f78618845f)) (q (w 0x371a119c1ef0c61 0x7bc56f423983de 0x90e0f78af48477 0x36fa124c1ef1625) (w 0x7bc6cb424d83de 0x53e0f7814e84a7 0x33212ac1ef08fd 0x7bc10740cd83de))) (q (q (w 0x92e0f7824a841f 0x5e212bc1ef155d 0x374400417983de 0xf432a8e130a16) (w 0x74400940dd82be 0x262a009c4bf0a06 0x37432c850300be 0x25540d0815f092e)) (q (w 0x33bc0af405f9cda 0x195402f80dd126a 0xa5c620890680bf 0x87c1e7821c81bb) (w 0x36c02b41d18172 0x2e40e8821f01a2 0x198446740578126 0x29b40ef803c81a3)))) (q (q (q (w 0x12cc695876d04f6 0x17c4a289771342 0x5246cc40db9002 0x4dc0988101073e) (w 0x922080c74d0042 0x1f5a080c101028a 0x25740898c4701b6 0x1bcc294884d0bee)) (q (w 0x2004490840b0a4e 0x2624072896d1306 0x25dc4c5805f128a 0x40401e40db920a) (w 0x36c3d58a4f0396 0x15446f85190752 0x14a4426845d03ea 0x260c40089210816))) (q (q (w 0x25144c480e512da 0x1ba206dc98b00be 0x9ec0f282491536 0x1e140d8854d007a) (w 0xb2c39680270fae 0xea4148890500da 0x15446f85270a32 0x14a4426845d03ea)) (q (w 0x25b440089210816 0x17c4a2898901ca 0x25844c5898301b6 0x1e0c6c8814c804f) (w 0x118c3b687670e62 0xea42fb80270afa 0x25b4490845d03ea 0x260c4c5898901ca))))) (q (q (q (q (w 0x9e329805f128a 0x9c02f81ad08b9 0x6b449040279312 0x25b401385250816) (w 0x260c4c480e508ba 0x193c02f89451316 0x16602c838e804f 0x36b2036c04b03f9)) (q (w 0x209c11d80c7023a 0x328c02f81c50386 0x1a5428186b504a6 0x2484265858c818f) (w 0x1a540dc884d018e 0x2554013880102be 0x17c4a282a11c12 0xfec23c8438804f))) (q (q (w 0xa5470a820e818f 0x196032816081b7 0x3966e789b90fd9 0x31c07285e70ced) (w 0xf409586990a06 0x17c013898908ba 0x282013c64f1c26 0x932050c505023a)) (q (w 0x122404c40c78d9e 0x2ccc07384048133 0x3145568445088e 0x22402b8109027a) (w 0x37202bc24d014e 0x3dc02b81871546 0x1f5c0e688270a22 0x7544b6884d0216)))) (q (q (q (w 0x24843a481c10ef6 0x11744c582fb004e 0x260c02f89451312 0x262422e81ad0a92) (w 0x741ed405780be 0x309437d872905d2 0x16c452f401d8752 0x29cc10b86e70ee6)) (q (w 0x744b68585074a 0x158c06f808703c6 0x116425483850746 0x399403382ad0126) (w 0x31c138829d0172 0x3fc12680810112 0x147c0a081d50fae 0x15c30f829105f6))) (q (q (w 0x1dec08d81170216 0x262422e80f70a22 0x213449081cd104e 0x17c4a285491566) (w 0x3a2200ec0271316 0xc141aa815d02c2 0x144402b801d065e 0x209c4c4845d01ee)) (q (w 0x2514559884d039a 0x76013898b00be 0x24133817703d9 0x544288824d1882) (w 0x61c4b68e8901ee 0x734413801d1cea 0x1dec559810b109a 0xbec4a280271242)))))))) (q (q (q (q (q (q (q (w 0x17c4c4845d1316 0x262422e81ad00ae 0x372a004c64f00be 0x25144c1898b0e92) (w 0x17c00488df1242 0x15e03f809c803b 0x852033cbd903e1 0x1a41a782db18f6)) (q (w 0x25fa034c02701ee 0x1444126408186d6 0x19e0338068810f 0x87405181650351) (w 0x24c04a89070472 0x15c040808700ce 0xa4449a80f70e9a 0x75442687d7024e))) (q (q (w 0x2446f80270382 0x742a4805f128a 0x2610d81cd104e 0x74200ec47d15cd) (w 0xdc01c80f7033e 0x1a6044845d0a22 0x3dc70a809703a1 0x117428880690072)) (q (w 0x7543eb815f0112 0x2401381c1109a 0x734413854900be 0xdbc0538ab68073) (w 0x1f5c01b808701ba 0x61c0e0884d03aa 0x117407b80390012 0x9c0e6882700be)))) (q (q (q (w 0xe60af80090cb6 0xa82034c08902c1 0x240138069023a 0xe40e68827128a) (w 0x21340ea87d700be 0x144406d40698382 0x53c5dc81f08103 0x67c06e86ab01ce)) (q (w 0x24c033408981ee 0x7543eb802700fe 0xe40e0884d0102 0x19e00481cd104e) (w 0x385404b850f0329 0x2d74483808902c6 0x9c07b829700ce 0xe40e688270012))) (q (q (w 0x70442681d50fae 0x25141508069030e 0x196c004403980be 0x260d081ad0072) (w 0x216c4ca8dd90929 0x9a40af85030ac2 0x209c01cc1b5109a 0x9c0048955099a)) (q (w 0x188420c8d2080cf 0x1e0c2ac8459029a 0x146429285270e52 0x4fc17085f7049e) (w 0x70c192856312da 0x19c34d86670a06 0x24841488935099a 0x17c4a28983120a))))) (q (q (q (q (w 0x262c0048955004e 0x9c269858e80cf 0xe2034c00912aa 0x25141488935099a) (w 0x9c004895500be 0xe434a815e8073 0xc0c1348e368073 0x1fe266869709e6)) (q (w 0x98a040c29f02bd 0xa2c49a40898752 0x9c4a280670522 0xe402f800912aa) (w 0x209a01cc00912aa 0x255401380390516 0x9a01cc1a10012 0xe400489550102))) (q (q (w 0xe602f89450542 0x24d2033c59b0111 0x2064a282910102 0x21e2044c50308b9) (w 0x1a5c26683031a46 0x20602f80808127 0x193c4c4806908b9 0x9a01cc03900be)) (q (w 0xe400489550102 0x185403b800c8013 0x1fbc01687f6804f 0x2632480088073) (w 0x206a02fc4d912dd 0x238a034c8290002 0x10ba03bc8d30cb2 0x140c5478013180e)))) (q (q (q (w 0x9dc4c640819a3e 0x24ec32c8958812b 0x27624281e8812f 0x2382053c1eb12ad) (w 0x1434012402f805e 0x25bc1068820804b 0x259432c893c8173 0x17c007892c818f)) (q (w 0x19644c340db9232 0x47403640e59286 0x244c148891080db 0x3de0848ad281cf) (w 0x81207dc01f01f5 0x40c489410194ca 0x256400789388207 0x2492089c659124a))) (q (q (w 0x206a08bc9130cb2 0x24e208dc82b0cb2 0x14ec0504127803e 0x4de32280c68143) (w 0xd209fc01f0895 0x8bc2a0808b0266 0x129c27d8025072e 0x2c2099c4c11726)) (q (w 0x69c4a340b18522 0x339c099414583e6 0x5261df85648267 0x5361aa81050019) (w 0xa6418181e10019 0x1334248815d8d2e 0x586004801682bf 0x2bdc40882e31041)))))) (q (q (q (q (q (w 0x240028cef039a 0x58c0e6811a82c7 0x240028cef095a 0x5de1d68a6a82cb) (w 0x1ec32e816502c1 0xad20c3c009000a 0x2407e81f90296 0x2564171894c832b)) (q (w 0x19740c38af711aa 0x65432c860700f6 0x3020c3c009000a 0x25644a9894d0bee) (w 0x1ec0c3816511aa 0x1432e81950c0e 0x59633080090cb2 0x24303820712a9))) (q (q (w 0x596004800502ca 0x720c3c5ad05c5 0x90428880250576 0x3f40a9805b068a) (w 0x127433e41a18012 0xbac1cd88390342 0x7b46b0806103c6 0x1f2c0c3805f057e)) (q (w 0xbc0e081d5107e 0x1e6c37885e1028a 0x16b41e583150cca 0x7ec03d84970206) (w 0x240b280050002 0x9438b883e8343 0x86467181c10456 0x5140d089490d26)))) (q (q (q (w 0x240b280050002 0x241a08ca88343 0x1ff42eb83290353 0x119c33287970f0e) (w 0x44a181030b5a 0xfb430241ad892e 0x7ec0d081ad03e6 0x59403d80050002)) (q (w 0x6a473641a18012 0x189473641a98bc2 0x6a434085490d3e 0x38540cf41b18012) (w 0xd04082819b006e 0xde00480fd0a22 0x39b2030c06116b9 0x19c03587d7006e))) (q (q (w 0x70442684670596 0x260c03d8921032a 0x262c32d88df0352 0x6c44c58e190362) (w 0x214c0f94037928a 0x68400480fd006e 0x16004800502ca 0x195c02f403781de)) (q (w 0x29020b2c5d501df 0x714414419b81da 0x14401894702fa 0x686004803712ae) (w 0x87417a831900d1 0x31cc09e80d5038a 0x315c1d283d70b0a 0x1c2c0018a6d0bea))))) (q (q (q (q (w 0x3cc3c883010cca 0x248c2ea805f057e 0x7e4256802d01be 0x68408a835d133e) (w 0xe00480051006 0x33ea038c59100e1 0x1cbc07989230f22 0xc4c2807100be)) (q (w 0x200c0d08115095a 0xe00481f9000a 0x12b401681651245 0x263400288030342) (w 0x1b4491405f8006 0x714111884f00d2 0x1e6c3c8870d180a 0x12b44ab85910cca))) (q (q (w 0x2614034c0ef131a 0x200c001898d00be 0x6842568037000a 0x195c26b87908007) (w 0xb449181d9064e 0xbec00288030342 0x16a40a1402d8006 0x17c034898c80bf)) (q (w 0xdc001802d130a 0x1440181a1095a 0xb6003802e8007 0x240d084ad0006) (w 0xeec03e83f08007 0xe5407884c101da 0xd7400840378012 0xc045e8857c8023)))) (q (q (q (w 0x1ec43d5870d0ed2 0x4432e87f880bf 0x43f98659100a 0x1fbc0b087ff19f6) (w 0xc00087f3006e 0x19843f44069800a 0x143f9806900db 0xa034c0030002)) (q (w 0x199200bc009002e 0x15e448c80718022 0x247c00081170cba 0xde0018017006e) (w 0x2434f86251039 0x1974008882080fb 0x74c03e817d104a 0x2432c8665038a))) (q (q (w 0x35632e8d0280fb 0x5f4077c1c50235 0x403e81d312b2 0xc0b080d50cb2) (w 0xde0048069006e 0x5a206ac00903ed 0x2406a88d502fa 0x1401b80d58cc2)) (q (w 0x66c081403780d2 0xc01b81f9092e 0x242ec40f38012 0x42405680c48237) (w 0x5fc08d80210aaa 0xd043128087060a 0x73c01587cb0b96 0x240008943038a))))))) (q (q (q (q (q (q (w 0x20fc0e9893b07da 0x33ec3cd870d180a 0x3cc00b80011286 0xb401b80690006) (w 0x1e9200bc009006e 0x11b42fb83630a46 0x2c943d987f90fbe 0x9c2d4865d0116)) (q (w 0x13043ff87f5004a 0x3c440839501e2 0x20143f78039016a 0x196400180050ac6) (w 0x74c028402b8012 0xbec32c84970026 0x166432e896a806f 0x22c0df40398b52))) (q (q (w 0x13042e58025004e 0x339c440839501e2 0x9e004800f16a2 0x1994008865d01b5) (w 0x44c013891f122a 0xac01b803903a6 0x4600b8003092e 0xc008802701a1)) (q (w 0x9e00480068023 0x201432e81870ff1 0x5c008806d0cb2 0xde0e9802b800a) (w 0x71459786831039 0x235201cc00905f6 0x140098039004e 0xc00b802b006e)))) (q (q (q (w 0x209412880b88027 0x71401c817d0cba 0x16b4332879106ba 0xac00180050012) (w 0x4c01b80170022 0xde015800501aa 0x197456680e300ed 0xdc07282cb0cc2)) (q (w 0x19943cd86f10026 0x196400885ad0056 0x4600b80030002 0x4e00081d30fe5) (w 0x2cbc34181c51035 0x400287f305f6 0x2400b80110006 0xe0048011005a))) (q (q (w 0x4600180051001 0x5f468a401783a6 0xc008801712aa 0x4c458d40118012) (w 0x4bc067801b0456 0x146429488df109a 0x24844b6840b00aa 0x140c2708983009e)) (q (w 0x84055401b8012 0x89c0cb814d0486 0x140c1a0811b060a 0x1f5c01e85cb0012) (w 0x1a1455981cf109a 0x197c07588df0312 0x255428184e10036 0x2514002880103a6))))) (q (q (q (q (w 0x2400189890022 0x25540d18d148023 0x2004008898b002e 0x240018989000a) (w 0x2cbc341803c8023 0x440028989004e 0x2bf2001c0090006 0xb92002c009067e)) (q (w 0x1f5a008c003032a 0x54c06981d500ae 0xdec07e82f5031a 0xe9a00bc0090986) (w 0xb142b586370122 0x73441381f1002e 0x8442cd857f0bea 0x2484091865d12da))) (q (q (w 0xdec1ae807b01fa 0x2426181250aa6 0xa00bc0030c86 0x2d5c5bc401b8c86) (w 0x6c49089830b56 0x251200bc07b002e 0x4400b802b8c86 0x199c34085490d3a)) (q (w 0x5dc42640178006 0x260c0e481b50fae 0x2d5c41380d704ca 0x5f40ff84bd0b36) (w 0x25540c8812312da 0x49432e86431242 0x1a0417d84c30136 0xac004800300f6)))) (q (q (q (w 0x5e00b80110006 0x59c7328c7b0489 0xae0d58a6b0802 0x53c2c2817915e1) (w 0x114409683c30576 0x242da82bf029a 0xe142078584805b 0x15c430482291cca)) (q (w 0xac01682eb0442 0x37403d89210146 0x16d407e8aa300ae 0x8041af402d8012) (w 0x18c51b40378012 0xbec0a684510786 0x161422c8c088073 0x8a47328237070a))) (q (q (w 0x8841bc85710c12 0xb401c832f05d6 0xd7434082fb0b6a 0xd406e807b1242) (w 0x3f45518057006e 0x19ac3fe402d8012 0x16ac233826d158e 0x25b4413802d1306)) (q (w 0x1e1c3b18e75039a 0x1c6c38686f1149e 0x248442687d70216 0x1ec43d587ad0f5e) (w 0x2b1432181d504e6 0x1ec559851f06ba 0x393425c402d8006 0x14142ac85191b9e)))))) (q (q (q (q (q (w 0x2a42774039899a 0x373c05783cd09b6 0xe441381b5109a 0x8440868a750bea) (w 0xd74256896d0752 0x7fc00684791242 0x18bc03040398012 0x2a400e83ad14d6)) (q (w 0x373c2af81c90fae 0xa2c41381b5109a 0xbec01c801d857e 0x11e403d801b0d02) (w 0x3f41c781ff001a 0x2401681c7099a 0x166c00e896c8073 0x1a0417d84790072))) (q (q (w 0x3f41c781ff001a 0x248401681c7099a 0x76004807b0036 0xe6266850510b5) (w 0x373c2af8dd909dd 0xe441381b5109a 0x199c00d801d0d36 0x7fc00680030d02)) (q (w 0x71c26680fd071e 0x4400b8009005a 0x15c2008c00305ca 0x199c07582030106) (w 0x5e00481f90006 0x1cc1258c7b0325 0x2c08f8aa3006a 0x2408e80fd0462)))) (q (q (q (w 0x761cf8dfa8017 0x7ca016c6591289 0x209a01cc4ad0382 0x37640d98983067a) (w 0x13340de87d70126 0xd6c123800903fe 0xe402c898b1a46 0xe600480fd0006)) (q (w 0x11a403582c900cd 0x1f5c0058e6c80a3 0x2e70c898b00a2 0xe4426898b1242) (w 0x18603d84ad03e6 0x1b1c0828be31665 0x31ac0cf822102d6 0xbac2b840638012))) (q (q (w 0x38542a280990736 0x2a8c0a8803500c6 0x1f5c02d803716ba 0x15dc0288067030a) (w 0x199c35080fd05f6 0x248423381cd104e 0xc25681f300f6 0x386400489830596)) (q (w 0xe4426898b00c2 0x51c100801c806f 0x115c346872b16ba 0x37641c480a9145e) (w 0x6141e681c90fae 0x1ec00186670aee 0x209c03f8dcf099a 0x1643f6828b015e))))) (q (q (q (q (w 0x386400481ff01fa 0x12b401c884d006e 0x65400d898b005a 0x6c40040118022) (w 0x8407b40118022 0x172c282801504aa 0x2b5a00ac0090a76 0xc3338203002e)) (q (w 0x5e00485cb03f2 0x16c37180ff00b9 0x6c70d401d8012 0x345400840378022) (w 0x6c4a2803702fa 0x74c00840398012 0x5bc352821c80a3 0x31a424187ed1196))) (q (q (w 0x213434b8d230192 0xd4c1ae835b1316 0xd54032405b8012 0x17600485cb0a0e) (w 0x8941808a6f03bd 0x504095803d00ba 0x45449081cf0fae 0x4402780390012)) (q (w 0x37c0fc81af00b6 0x186004801b006e 0x1ca4336804307b5 0x16141d28bcd0f42) (w 0xcbc110813d003a 0x141463f805d0c56 0x73c01e81c50fae 0x14642938525109a)))) (q (q (q (w 0x262c1c282731566 0x80c32b818b0bae 0x6bc02d806112da 0x5cc001849701be) (w 0x25dc0fc814105f6 0x13c01c81151242 0xdc2a480110036 0x376400a401d8012)) (q (w 0x25b402a898b023a 0xf43eb8505002e 0x50400e81cf0256 0x6c02780391242) (w 0x244a00ac0370022 0x2440b891502fa 0x8b42b584b6802f 0x16d42e582b50952))) (q (q (w 0x73c3eb84910012 0x14140a082fb165e 0x2a844b6805112aa 0x248400a80110072) (w 0xd5200ec01b009e 0x1f5c2b38dd9065e 0x1a0434d81cf0872 0x14142e581150cce)) (q (w 0x244c181b9109a 0x74550896d01b2 0x172c028895500b2 0x5400880390006) (w 0x2400d804f1242 0xe00d80111a2a 0x6c001800711bd 0x2dc40040038012))))))))) (q (q (q (q (q (q (q (q (w 0x24001814b000f 0xd404281108023 0x4ec11582a6802b 0x6e004807904b2) (w 0x3e412c813d0455 0x6c01a8015010a 0x206200dc0090416 0xc323801d839a)) (q (w 0x7e425786711cda 0xe82008c0090022 0x4600880378006 0xe649a864d095d) (w 0x1a00dc0eb0035 0x2bea008c0030022 0x61c49640438006 0xe42027c9391222))) (q (q (w 0x2400184af0086 0x12f4094883c80a3 0xe9452a85190a46 0xd742cc82110c1e) (w 0x1563238939125a 0x46432e84c90006 0x197402740598006 0xd0417a405b8006)) (q (w 0x191c02d405d8ba2 0x16600180590232 0xbd202dc00900b9 0x16c736405d8012) (w 0x144c5c0802a80b7 0xd433e80570146 0x17840e0884d0bb6 0x16c100812305d6)))) (q (q (q (w 0x39b400481d50fae 0x1964008805100b2 0x197426480548057 0x464028c003003e) (w 0x191c02740558006 0x154001865d003e 0xe42027c0030232 0x13c01c40558006)) (q (w 0xe600480030022 0x39b402bc00906d1 0x44015804f0072 0xc003800302f6) (w 0x4402880b6800f 0xae00184a10006 0x191c343865d15fd 0x2cd433287911356))) (q (q (w 0x1c015835d0006 0xd0433c40398022 0x1ff42eb806f0012 0xe44c3811708ce) (w 0x1e1c2a4801f0d3e 0xc59a86650f2e 0x44003802b0086 0xc08c80030942)) (q (w 0x1974290896c8057 0x237c0088b871306 0x1e003802b128a 0x2bea008c13b04b1) (w 0x1452015c00302c2 0xd743328d7f03ba 0x152c1978e728073 0x1c6c06581cd0f86))))) (q (q (q (q (w 0x82411a87b116ce 0x14541c98a5513ca 0x147c2e080390b32 0x190c1ce85e106ba) (w 0xe2027c003095a 0x39d42d685150b6a 0x190c1ce804f01ce 0xc08c84ad0006)) (q (w 0xe407d8afa8073 0x1c00184ad0056 0xa44338801c8073 0x7e42568003073a) (w 0x7632180090296 0xe741ee85a901c1 0x147c25680030c86 0xe400e81190896))) (q (q (w 0x2f4001801f000e 0x1c00182a1000e 0x7632e892c800f 0xbda003c1d3000d) (w 0xe600480030076 0xac01dc59905c5 0x39a015c003024e 0x197400c81a70062)) (q (w 0x1a64002821d0c12 0x2415f8003095e 0x24d4015892d0c86 0x1c00189331252) (w 0x13e00480e88057 0x27f2028c0090681 0x2428e40598012 0x186004855280b7)))) (q (q (q (w 0x176a031c0090455 0x242f740658012 0x1a600485f880cf 0x63a036c0090bf5) (w 0x240ab406f8012 0x1de004837a80e7 0x187203dc0090c35 0x24312407f8012)) (q (w 0x21600482328107 0x1a12043c0090cc5 0x24344408b8012 0x24e004809e8123) (w 0xfa04cc009068d 0x24257403f8012 0x27e00483e68137 0x181a054c0090d05))) (q (q (w 0x240ff40ab8012 0x2be004860c815b 0x3f205ac0090c09 0x2409a40b78012) (w 0x32e0048622818b 0x7e2066c0090199 0x240a540cf8012 0x34e004820a81a3)) (q (w 0x3d206ac0090425 0xf1400a40098012 0x33c06880d301da 0x18c03c801081af) (w 0x3440698039002a 0x58420a4011819e 0x87200ac02b0136 0x14155804f0132)))))) (q (q (q (q (q (w 0x1a644a8801903ae 0x124413e40058242 0x8fa00cc4c70d32 0x1f5c164806b13e2) (w 0x191c490859b0032 0x8441ae80050242 0x1c0158291028a 0x2002002c0150136)) (q (w 0x105401580050c8e 0x19641f440058056 0x560038291028a 0xaa00cc6591009) (w 0x140728005002a 0xac326802b0522 0xd40278154800b 0x561c3806f023e))) (q (q (w 0xe601580070241 0xa440c0865d0a35 0x1401c864d0136 0x34400d40058056) (w 0x1420a401b819e 0x1c25a40058056 0xae00389550006 0xe60b080431311)) (q (w 0x10e1ae810f0505 0xf201bc0370071 0x50401d898900f6 0x191c001801c8073) (w 0x7601c8b790072 0x7404a807b01dd 0xdc321801d895a 0xc1c880050056)))) (q (q (q (w 0x140158037003a 0xc4323804c803b 0xc00f844b0302 0x14015800315f6) (w 0x11741ce4005803a 0x1400fc0550006 0x2a844904005803a 0x142c080401d928a)) (q (w 0xc002842c8063 0x2342002c0051306 0xc00280338066 0x42c0b887c8800b) (w 0x1c343c38301181a 0x244466187b10f5a 0x24b406b857915fe 0x34401584c70c3e))) (q (q (w 0xc49a835d000a 0x26c00187f10036 0x35c40040378c8e 0x32c09181708073) (w 0x9443c18c0d0fae 0x34400889210b0e 0x25b400285f7098e 0xd7400d88010072)) (q (w 0xac04d80371002 0x4402a86430023 0x330c0d2805e8023 0x17dc2c880490c8e) (w 0x1314235835d095a 0x4401580050006 0x504018803c8037 0x19344c481b9109a))))) (q (q (q (q (w 0xac001801b126a 0x1c4002401b8022 0x6c002861f0af2 0x1200dc00308d6) (w 0xc600d835d0176 0x29401bc0a30801 0x3146328021006a 0x142c0288a6500ca)) (q (w 0x10c426803d0a6a 0x1eac38681cf0fae 0x26241ae80310f62 0x440a086810c3e) (w 0x15401580050036 0x302008c65d0036 0x191c00dc92d15fe 0x4400280030c3e))) (q (q (w 0x4429080048063 0x4632e803112da 0x113c00481b51079 0x110406880d5011e) (w 0x244402380031222 0x187c3238003124e 0x26008802b000a 0x9ba018c0031269)) (q (w 0x2401880030022 0x28cc02980ae8013 0x113c0e48023091a 0x2acc41e89af0126) (w 0x24449380bf0fe2 0x2342db89d10116 0xe7405f801b0fe2 0x14015861f000e)))) (q (q (q (w 0x244400889270012 0x7c32386430006 0x4425040058022 0x67457d40098006) (w 0x1400380030012 0x16008800308b6 0x4fa003c1271269 0x2512004c003000a)) (q (w 0x140048011970e 0x1400180070522 0x260e38096800b 0xe00280030065) (w 0xd409c80370089 0x1442858199018a 0x14d4032802114ca 0xe0138002800b))) (q (q (w 0x6e46b864511bd 0x7e42186451099 0xc38480030382 0x8e32289348043) (w 0xc015c643172d 0xd60018b448063 0x4cc012814902c5 0x2dc03b84c301a2)) (q (w 0xc01a82ff0cce 0x33740398bd4806f 0x2dc03084c30252 0xdc17f80398006) (w 0xde00189030006 0x1f5c20b827f17a9 0x34d405b812903aa 0xc01b89351002))))))) (q (q (q (q (q (q (w 0xdc001823c806f 0xee0018b96806f 0x8601081d3006d 0xc028851100d1) (w 0xc0108708806f 0x86001823d0cc2 0x82021c1b91099 0xc0108b610c8e)) (q (w 0x258418b80748043 0x2f440040458006 0x2a4014404781a2 0xa440118021008e) (w 0x192c01080450136 0x2d62022c021008a 0x9c46f40478006 0x1360008b448093))) (q (q (w 0xc0ed80031685 0x1160e98044809f 0x5d2028c7b90041 0x3340b6805d04ce) (w 0x2d9c1da84751622 0xc252806d004a 0x133c66b896d1cc6 0x39b2029c2fb07a2)) (q (w 0x260c28f8053006e 0x84000829100b2 0x26c00088010092 0x262201bc021008a) (w 0x74c01b4045968a 0xe7401184f6806f 0x842568291006e 0x2002011c0310006)))) (q (q (q (w 0xbc46f40378162 0x12620f8982805f 0x26c00080831cd9 0x187c34f802100a2) (w 0xa445ac86810046 0x258a011c0030042 0x146001896109d6 0x12b40118027005d)) (q (w 0x190c4b040238042 0x8e0188022805f 0x14e001830f12c1 0x8c01080a712a9) (w 0xc011894b0c96 0x258405589028043 0x20c0f340238006 0x240c00180210d32))) (q (q (w 0x844b080230fee 0x258c001893d12be 0x12b402840238006 0xc4b086430046) (w 0x15606880568047 0x1fc0ac8aeb0185 0x15e26380d10252 0x8a02ec1451285)) (q (w 0x122c13e405f8c8a 0x844c48699098a 0x1840408bc680c3 0x17c01180211312) (w 0x8c325805f128a 0x18e02f898280c3 0x192c011406180c2 0x70c43289208047))))) (q (q (q (q (w 0xc34c808908ba 0x194011898880cb 0x17c0108061095a 0x5541b08bd48047) (w 0x133405b815b002a 0x8c031405f8006 0x84007823c8047 0x2d5c01140618006)) (q (w 0x1a6322882680c7 0x2582035c0031205 0x1845b1406d978e 0x13443f940618006) (w 0xc083406f898a 0x2ac0e1801680e3 0x251200bc0030a92 0x5c02986450cba))) (q (q (w 0x842a480630172 0xc01185a10136 0x234c0558032802f 0x18404d8021002e) (w 0x15440f401780e2 0x15403440338006 0x26c03880170066 0xc0e18912802f)) (q (w 0x7c0da80168067 0xee413040178006 0x8f4001802106ca 0x5406885a100c6) (w 0x8403780170046 0x5600181070006 0x8401980ab00d5 0x15c2d0806316f2)))) (q (q (q (w 0xc01080330046 0x5c04d8015020e 0xc4001801b0006 0x543308b76802b) (w 0x5433089450006 0x840078902802b 0x1f448140178006 0x235c4b18017167a)) (q (w 0x191400180230c3e 0x43c3454017802a 0x6e01188df06ba 0x6c42680051a29) (w 0x187c34081cf0fae 0x2de401180211312 0x2de2002c017002a 0x237c00285a100c6))) (q (q (w 0x160018023002e 0x1984002803b0c86 0x142002c003047a 0x13c00240158c8a) (w 0xc4b080178c86 0x5c05a88008037 0xf200fc0210a06 0x1a040e18921007e)) (q (w 0x5c00284ad0c3e 0x7c0a080210046 0x192c00d40058006 0x1600b80051312) (w 0xc002801700d9 0x258419880c6800b 0x1fca00bc0050006 0x1406880198032)))))) (q (q (q (q (q (w 0x191400280108037 0x191400b4011802e 0x21340e08008803f 0x1400880010043) (w 0xdc000805910a6 0x8e24b809b0022 0x200200cc0050031 0x6c00f89450072)) (q (w 0x2a473680088037 0xdc00080d100be 0x1404d80230036 0x5c32880068037) (w 0x21200dc0050036 0x95c012800d0a7e 0x8e14a869300ce 0x21340dd806512a9))) (q (q (w 0x12b422e898b0046 0x74c00d4025800a 0x25542658b208073 0x262c00d80250072) (w 0x262400884ad08ba 0x960028003003e 0x9449081c31c35 0x7c4c48011095a)) (q (w 0x5c32580030036 0xc00281368023 0x2fa200dc04d002f 0x262a00fc003000a) (w 0xc4b280258c8a 0x19640284039800a 0x1dc0248942807b 0x20c2888b2f0d26)))) (q (q (q (w 0xae201fc0110152 0x26c32c80090052 0xf404d803f000a 0x196c02380310072) (w 0x1344c540298072 0xa4492800f1292 0x172018c003000a 0x196401485490c86)) (q (w 0x18f40c18456807b 0xdc402d85f307ca 0x104064860b0ea2 0x14dc025869702be) (w 0x44056809f001a 0x13401e400d8006 0x3201ec0030062 0x260c32d80b70f2a))) (q (q (w 0x15244e8803d1242 0xc08380310052 0x1c04006c1d3008e 0x344aa40298006) (w 0x1a5c059400d8052 0x27a2006c00d0072 0x344c180298006 0x19640818430801b)) (q (w 0x1c00680391242 0xc00d400d800a 0x8600280208037 0x2446f800b1289) (w 0x28d400280110cb2 0x6c01080230136 0x196c0018039001a 0x50419a400b8072))))) (q (q (q (q (w 0x340118034801b 0x11c00580391c36 0x2c4c180290017 0x3600b802c8017) (w 0x36006800100e9 0x2b4266809d02b9 0xe4023800d1002 0x28468a400d8016)) (q (w 0x34003801b0086 0x2e002800b0072 0x24cc4c1804d01c9 0x2e00180050016) (w 0x26a006c43d1cd9 0x20040f9800d0076 0xe400d89210cb2 0x19640098b44801b))) (q (q (w 0x25a009c0030282 0x4e0028013036e 0x1a00bc1d30019 0x62006c005001a) (w 0x2d140008795016e 0x97c001800d0996 0x2dc01b40198006 0x251401d809b0f2a)) (q (w 0x644de8921001e 0x360028007001a 0x13400281d3012d 0x2552006c003001a) (w 0x52006c00d002e 0x2c844c4400f801e 0x1400184cb1316 0xca007c61f001e)))) (q (q (q (w 0x248c49086590002 0x34002800f124a 0x1c001802b0016 0xc063400d800a) (w 0x19640d6400f800a 0x187c04d802d0022 0xc2888086802b 0x5400080371cda)) (q (w 0xf4400580090072 0x6002809b001a 0x2600281d312b1 0x400480131c35) (w 0x1400380030056 0x201405589488003 0xc0e14009800a 0x12b432c80088017))) (q (q (w 0x3a004c09b0016 0x3a009c005004a 0xbc004400f8c96 0xc0068001000e) (w 0x34004864b000a 0x1e00280070002 0xc32c81c30129 0x112002c013000a)) (q (w 0xc00284ad0016 0x3862004c00f000b 0x7c32188df003a 0x1c0028009095a) (w 0x44000800d07a2 0xc5b18497004e 0x0 0x0)))))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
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
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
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
  intro h16 h28 h32 h44 h58 h64 h123 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2745295 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3937 u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,Z929,(R u101 Z1892 101),Z2830⟩,⟨⟨Z179,Z4009,Z179,Z179⟩,(R u21 Z1083 21),Z2049,Z3211⟩,⟨⟨Z503,Z4095,Z503,Z503⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2366,Z3570⟩,⟨⟨(R u16 Z687 16),Z4161,(R u16 Z687 16),(R u16 Z687 16)⟩,(R u101 (R u65 Z1692 65) 101),(R (R Z2618 u49 49) u59 59),Z3825⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3954,(R u1 Z39 1),(R u1 Z39 1)⟩,Z970,(R u101 Z1933 101),(R Z2880 u64 64)⟩,⟨⟨(R Z298 u69 69),Z4026,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1142 21),Z2161,(R (R Z3316 u96 96) u124 124)⟩,⟨⟨Z541,(R Z4111 u124 124),Z541,Z541⟩,(R (R Z1446 u96 96) u124 124),Z2389,Z3635⟩,⟨Z763,Z1760,Z2660,Z3873⟩⟩,⟨⟨⟨Z88,Z3972,Z88,Z88⟩,(R Z1015 u28 28),(R u37 Z1972 37),Z2911⟩,⟨⟨Z402,Z4045,Z402,Z402⟩,(R u32 Z1191 32),Z2251,Z3352⟩,⟨⟨Z565,Z4128,Z565,Z565⟩,Z1533,Z2426,Z3677⟩,⟨(R u32 (R u16 Z787 16) 32),Z1809,Z2685,Z3902⟩⟩,⟨⟨⟨Z155,Z3991,Z155,Z155⟩,(R u21 Z1046 21),Z2022,(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨Z475,Z4063,Z475,Z475⟩,(R Z1230 u96 96),(R u101 Z2311 101),Z3500⟩,⟨⟨(R Z642 u5 5),(R Z4145 u124 124),(R Z642 u5 5),(R Z642 u5 5)⟩,(R u32 Z1563 32),(R Z2487 u80 80),Z3758⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1844 u44 44),Z2790,Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3941,(R u65 Z21 65),(R u65 Z21 65)⟩,Z936,(R u101 Z1898 101),Z2839⟩,⟨⟨Z184,Z4013,Z184,Z184⟩,(R u85 Z1104 85),Z2053,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z507,Z4099,Z507,Z507⟩,Z1373,Z2370,Z3577⟩,⟨⟨Z705,(R Z4165 u124 124),Z705,Z705⟩,Z1724,Z2648,Z3830⟩⟩,⟨⟨⟨Z61,Z3959,Z61,Z61⟩,Z981,(R u101 Z1937 101),(R Z2885 u64 64)⟩,⟨⟨Z335,(R Z4031 u124 124),Z335,Z335⟩,(R u85 Z1158 85),(R (R Z2168 u105 105) u122 122),Z3321⟩,⟨⟨Z545,Z4115,Z545,Z545⟩,(R u85 Z1481 85),Z2401,Z3652⟩,⟨(R Z771 u80 80),Z1773,Z2665,Z3882⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3976,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1026,(R u101 Z1988 101),(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨(R u1 Z408 1),Z4049,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u32 Z1199 32),Z2258,Z3424⟩,⟨⟨Z600,Z4132,Z600,Z600⟩,Z1545,Z2435,Z3715⟩,⟨(R u32 (R u16 Z791 16) 32),Z1813,(R Z2695 u124 124),Z3907⟩⟩,⟨⟨⟨Z159,Z3995,Z159,Z159⟩,(R u85 Z1061 85),Z2029,(R u58 Z3176 58)⟩,⟨⟨Z488,Z4081,Z488,Z488⟩,(R (R Z1309 u25 25) u28 28),Z2342,Z3508⟩,⟨⟨Z651,Z4149,Z651,Z651⟩,Z1595,Z2583,Z3787⟩,⟨Z897,Z1861,Z2794,Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3945,(R u65 Z26 65),(R u65 Z26 65)⟩,Z945,(R u37 Z1906 37),Z2849⟩,⟨⟨Z188,Z4017,Z188,Z188⟩,(R u85 Z1108 85),Z2057,(R Z3261 u125 125)⟩,⟨⟨Z519,Z4103,Z519,Z519⟩,(R Z1388 u89 89),Z2374,Z3612⟩,⟨Z717,Z1749,Z2652,Z3858⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3963,(R u65 Z65 65),(R u65 Z65 65)⟩,Z988,(R u101 Z1941 101),Z2902⟩,⟨⟨Z346,Z4036,Z346,Z346⟩,(R u85 Z1168 85),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3328⟩,⟨⟨Z550,Z4119,Z550,Z550⟩,(R u32 Z1501 32),Z2413,Z3658⟩,⟨(R Z775 u80 80),Z1788,Z2669,Z3886⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3980,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1034,(R u101 Z1998 101),(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨(R u65 Z437 65),Z4054,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1214,Z2267,Z3439⟩,⟨⟨(R Z612 u80 80),Z4136,(R Z612 u80 80),(R Z612 u80 80)⟩,(R Z1550 u96 96),Z2463,Z3722⟩,⟨(R u16 Z795 16),Z1818,(R u37 (R u21 Z2716 21) 37),Z3911⟩⟩,⟨⟨⟨Z163,Z3999,Z163,Z163⟩,(R u85 Z1066 85),Z2035,Z3199⟩,⟨⟨Z495,Z4085,Z495,Z495⟩,(R (R Z1336 u89 89) u122 122),Z2354,Z3515⟩,⟨⟨(R Z665 u69 69),Z4153,(R Z665 u69 69),(R Z665 u69 69)⟩,(R Z1600 u96 96),(R (R Z2591 u113 113) u122 122),Z3793⟩,⟨Z920,Z1868,Z2803,Z3929⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3950,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z962,(R u37 Z1911 37),Z2854⟩,⟨⟨Z290,Z4022,Z290,Z290⟩,(R u85 Z1112 85),(R u58 Z2134 58),Z3304⟩,⟨⟨Z531,Z4107,Z531,Z531⟩,Z1434,Z2382,Z3616⟩,⟨(R Z721 u80 80),Z1754,Z2656,Z3863⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3968,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1010 u28 28),(R u37 Z1960 37),Z2907⟩,⟨⟨Z380,Z4040,Z380,Z380⟩,Z1180,(R (R Z2196 u41 41) u59 59),Z3338⟩,⟨⟨Z556,Z4123,Z556,Z556⟩,(R u32 Z1513 32),Z2417,Z3665⟩,⟨(R u32 (R u16 Z783 16) 32),Z1799,Z2677,Z3898⟩⟩,⟨⟨⟨Z139,Z3984,Z139,Z139⟩,Z1039,Z2011,(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨Z466,Z4058,Z466,Z466⟩,Z1221,Z2276,Z3471⟩,⟨⟨(R Z616 u80 80),Z4140,(R Z616 u80 80),(R Z616 u80 80)⟩,(R u32 Z1558 32),(R Z2483 u80 80),Z3742⟩,⟨Z830,(R Z1839 u44 44),Z2765,Z3916⟩⟩,⟨⟨⟨Z175,Z4003,Z175,Z175⟩,(R u85 (R Z1075 u69 69) 85),Z2045,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z499,Z4089,Z499,Z499⟩,(R Z1340 u122 122),Z2359,Z3525⟩,⟨⟨Z671,(R Z4157 u124 124),Z671,Z671⟩,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2600,Z3820⟩,⟨Z924,(R u37 (R Z1888 u5 5) 37),Z2813,Z3933⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3938,(R u1 Z10 1),(R u1 Z10 1)⟩,Z930,(R u101 Z1894 101),Z2832⟩,⟨⟨Z180,Z4010,Z180,Z180⟩,(R u21 Z1085 21),Z2050,Z3231⟩,⟨⟨Z504,Z4096,Z504,Z504⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2367,Z3572⟩,⟨⟨Z696,(R Z4162 u124 124),Z696,Z696⟩,(R u101 (R u65 Z1698 65) 101),(R Z2619 u59 59),Z3826⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3956,(R u1 Z43 1),(R u1 Z43 1)⟩,Z971,(R u101 Z1934 101),(R Z2881 u64 64)⟩,⟨⟨Z331,Z4027,Z331,Z331⟩,(R u21 Z1144 21),(R (R Z2164 u105 105) u122 122),Z3317⟩,⟨⟨Z542,Z4112,Z542,Z542⟩,(R u21 Z1455 21),Z2392,Z3641⟩,⟨Z764,Z1761,Z2661,Z3875⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3973,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1020,Z1983,(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨(R Z403 u80 80),Z4046,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u32 Z1193 32),Z2253,Z3359⟩,⟨⟨(R u16 Z576 16),Z4129,(R u16 Z576 16),(R u16 Z576 16)⟩,Z1536,Z2427,Z3680⟩,⟨(R u16 Z788 16),Z1810,Z2686,Z3904⟩⟩,⟨⟨⟨Z156,Z3992,Z156,Z156⟩,(R u21 Z1049 21),Z2023,(R (R u123 Z3050 123) u124 124)⟩,⟨⟨Z480,Z4064,Z480,Z480⟩,(R Z1232 u96 96),(R u101 Z2317 101),Z3501⟩,⟨⟨Z645,Z4146,Z645,Z645⟩,Z1572,Z2541,Z3762⟩,⟨Z883,Z1846,Z2791,Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3942,(R u65 Z22 65),(R u65 Z22 65)⟩,Z941,(R u101 Z1901 101),Z2840⟩,⟨⟨Z185,Z4014,Z185,Z185⟩,(R u85 Z1105 85),Z2054,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z512,Z4100,Z512,Z512⟩,(R u123 Z1377 123),Z2371,Z3578⟩,⟨⟨Z706,(R Z4166 u124 124),Z706,Z706⟩,Z1727,Z2649,Z3831⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3960,(R u65 Z62 65),(R u65 Z62 65)⟩,Z983,(R u101 Z1938 101),Z2887⟩,⟨⟨Z336,Z4032,Z336,Z336⟩,(R u85 Z1159 85),(R Z2169 u122 122),Z3322⟩,⟨⟨Z546,Z4116,Z546,Z546⟩,(R u85 Z1487 85),Z2409,Z3653⟩,⟨(R Z772 u80 80),Z1774,Z2666,Z3883⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3977,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1027,(R u101 Z1995 101),(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨(R u1 Z417 1),Z4051,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u32 Z1200 32),Z2260,Z3430⟩,⟨⟨Z601,Z4133,Z601,Z601⟩,Z1546,(R u16 Z2444 16),Z3716⟩,⟨(R u16 Z792 16),Z1814,(R Z2697 u124 124),Z3908⟩⟩,⟨⟨⟨Z160,Z3996,Z160,Z160⟩,(R u85 Z1062 85),Z2030,Z3178⟩,⟨⟨Z489,Z4082,Z489,Z489⟩,Z1325,Z2350,Z3510⟩,⟨⟨Z656,Z4150,Z656,Z656⟩,Z1596,Z2586,Z3789⟩,⟨Z898,Z1865,Z2796,Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3947,(R u65 Z27 65),(R u65 Z27 65)⟩,Z946,(R u37 Z1907 37),Z2850⟩,⟨⟨Z284,Z4018,Z284,Z284⟩,(R u85 Z1109 85),Z2058,Z3292⟩,⟨⟨Z521,Z4104,Z521,Z521⟩,Z1422,Z2375,Z3613⟩,⟨(R Z718 u80 80),Z1750,Z2653,Z3860⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3964,(R u65 Z66 65),(R u65 Z66 65)⟩,Z989,Z1957,Z2903⟩,⟨⟨(R Z349 u69 69),Z4037,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1169 85),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3333⟩,⟨⟨Z551,Z4120,Z551,Z551⟩,(R u32 Z1503 32),Z2414,Z3660⟩,⟨(R u16 Z778 16),Z1796,Z2671,Z3895⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3981,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1036,(R u101 Z1999 101),(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4055,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,Z1215,(R Z2270 u124 124),Z3446⟩,⟨⟨(R Z613 u80 80),Z4137,(R Z613 u80 80),(R Z613 u80 80)⟩,Z1553,Z2467,Z3724⟩,⟨(R u32 (R u16 Z796 16) 32),Z1822,(R u101 (R u85 Z2736 85) 101),Z3913⟩⟩,⟨⟨⟨Z172,Z4000,Z172,Z172⟩,(R u85 Z1068 85),Z2042,Z3200⟩,⟨⟨Z496,Z4086,Z496,Z496⟩,(R (R Z1337 u89 89) u122 122),Z2355,Z3519⟩,⟨⟨(R Z666 u69 69),Z4154,(R Z666 u69 69),(R Z666 u69 69)⟩,(R Z1601 u96 96),(R (R Z2592 u113 113) u122 122),Z3800⟩,⟨Z921,Z1869,Z2804,Z3930⟩⟩⟩,⟨⟨⟨⟨Z35,Z3951,Z35,Z35⟩,Z967,(R u37 Z1913 37),Z2855⟩,⟨⟨Z291,Z4023,Z291,Z291⟩,Z1128,(R (R Z2139 u41 41) u44 44),(R (R Z3312 u96 96) u124 124)⟩,⟨⟨Z532,Z4108,Z532,Z532⟩,(R (R Z1442 u96 96) u124 124),Z2383,Z3619⟩,⟨(R Z723 u80 80),Z1755,Z2657,Z3864⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3969,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1011 u28 28),(R u37 Z1961 37),Z2908⟩,⟨⟨Z392,Z4041,Z392,Z392⟩,Z1182,(R u123 Z2215 123),Z3339⟩,⟨⟨Z557,Z4124,Z557,Z557⟩,(R u32 Z1514 32),Z2418,Z3666⟩,⟨(R u16 Z784 16),Z1800,Z2679,Z3899⟩⟩,⟨⟨⟨Z141,Z3985,Z141,Z141⟩,Z1040,Z2016,(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨Z471,Z4060,Z471,Z471⟩,Z1224,(R u37 Z2278 37),Z3475⟩,⟨⟨(R Z617 u80 80),Z4141,(R Z617 u80 80),(R Z617 u80 80)⟩,(R u32 Z1559 32),(R Z2484 u80 80),Z3746⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1840 u44 44),Z2766,Z3917⟩⟩,⟨⟨⟨Z176,Z4004,Z176,Z176⟩,Z1076,Z2046,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z500,Z4090,Z500,Z500⟩,Z1341,Z2361,Z3563⟩,⟨⟨(R u16 Z674 16),Z4158,(R u16 Z674 16),(R u16 Z674 16)⟩,Z1659,Z2613,Z3821⟩,⟨Z925,(R u101 Z1889 101),Z2814,Z3934⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3939,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z932,(R u101 Z1895 101),Z2837⟩,⟨⟨Z181,(R Z4011 u124 124),Z181,Z181⟩,(R u21 Z1086 21),Z2051,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z505,(R Z4097 u124 124),Z505,Z505⟩,(R (R Z1366 u28 28) u59 59),Z2368,Z3574⟩,⟨⟨Z702,Z4163,Z702,Z702⟩,Z1712,(R Z2643 u113 113),Z3828⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3957,(R u1 Z44 1),(R u1 Z44 1)⟩,Z972,(R u101 Z1935 101),(R Z2883 u64 64)⟩,⟨⟨Z333,Z4029,Z333,Z333⟩,(R u85 Z1156 85),(R (R Z2166 u105 105) u122 122),Z3318⟩,⟨⟨Z543,Z4113,Z543,Z543⟩,(R (R Z1470 u25 25) u61 61),Z2394,Z3642⟩,⟨Z765,Z1765,Z2662,Z3880⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3974,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1021,(R u101 Z1985 101),(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨(R Z404 u80 80),(R Z4047 u124 124),(R Z404 u80 80),(R Z404 u80 80)⟩,Z1195,Z2254,Z3408⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z4130 u124 124),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1543,Z2428,Z3690⟩,⟨(R u32 (R u16 Z789 16) 32),Z1811,Z2689,Z3905⟩⟩,⟨⟨⟨Z157,Z3993,Z157,Z157⟩,(R u21 (R Z1059 u5 5) 21),Z2025,(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩,⟨⟨Z481,Z4079,Z481,Z481⟩,Z1288,(R (R Z2325 u105 105) u125 125),Z3505⟩,⟨⟨Z647,Z4147,Z647,Z647⟩,Z1579,Z2560,Z3763⟩,⟨Z894,Z1847,Z2792,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3943,(R u65 Z23 65),(R u65 Z23 65)⟩,Z943,(R u101 (R Z1904 u69 69) 101),Z2841⟩,⟨⟨Z186,Z4015,Z186,Z186⟩,(R u85 Z1106 85),Z2055,Z3246⟩,⟨⟨Z516,Z4101,Z516,Z516⟩,(R u123 Z1385 123),Z2372,Z3579⟩,⟨⟨Z707,Z4167,Z707,Z707⟩,Z1728,Z2650,Z3832⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3961,(R u65 Z63 65),(R u65 Z63 65)⟩,Z984,(R u101 Z1939 101),Z2893⟩,⟨⟨Z343,Z4033,Z343,Z343⟩,(R u85 Z1166 85),Z2170,Z3325⟩,⟨⟨Z547,Z4117,Z547,Z547⟩,(R (R Z1496 u89 89) u125 125),Z2411,Z3654⟩,⟨(R Z773 u80 80),Z1782,Z2667,Z3884⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3978 u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1028,(R u101 Z1996 101),(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨(R (R Z429 u25 25) u41 41),Z4052,(R (R Z429 u25 25) u41 41),(R (R Z429 u25 25) u41 41)⟩,Z1201,Z2262,Z3432⟩,⟨⟨Z605,Z4134,Z605,Z605⟩,(R Z1547 u96 96),(R (R Z2456 u44 44) u64 64),Z3719⟩,⟨(R u32 (R u16 Z793 16) 32),Z1815,(R Z2698 u124 124),Z3909⟩⟩,⟨⟨⟨Z161,Z3997,Z161,Z161⟩,(R u85 Z1064 85),Z2031,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z491,Z4083,Z491,Z491⟩,Z1328,Z2351,Z3512⟩,⟨⟨Z657,(R Z4151 u124 124),Z657,Z657⟩,Z1598,(R (R Z2588 u113 113) u122 122),Z3791⟩,⟨Z899,Z1866,Z2797,Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3948,(R u65 Z31 65),(R u65 Z31 65)⟩,Z956,(R u37 Z1908 37),Z2851⟩,⟨⟨Z287,Z4020,Z287,Z287⟩,(R u85 Z1110 85),Z2060,Z3293⟩,⟨⟨Z522,Z4105,Z522,Z522⟩,Z1423,Z2377,Z3614⟩,⟨(R Z719 u80 80),Z1752,Z2654,Z3861⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3965,(R u65 Z67 65),(R u65 Z67 65)⟩,Z996,Z1958,Z2904⟩,⟨⟨Z353,Z4038,Z353,Z353⟩,(R u85 Z1170 85),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3335⟩,⟨⟨Z554,(R Z4121 u124 124),Z554,Z554⟩,(R u32 Z1511 32),Z2415,Z3661⟩,⟨(R u32 (R u16 Z780 16) 32),Z1797,Z2674,Z3896⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3982,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1037,(R u101 Z2000 101),(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨Z459,Z4056,Z459,Z459⟩,Z1218,(R Z2273 u124 124),Z3447⟩,⟨⟨(R Z614 u80 80),(R Z4138 u124 124),(R Z614 u80 80),(R Z614 u80 80)⟩,(R u32 Z1554 32),Z2478,Z3735⟩,⟨(R u32 (R u16 Z797 16) 32),Z1825,(R u101 (R u85 Z2742 85) 101),Z3914⟩⟩,⟨⟨⟨Z173,Z4001,Z173,Z173⟩,(R u85 Z1069 85),Z2043,Z3204⟩,⟨⟨Z497,Z4087,Z497,Z497⟩,(R (R Z1338 u89 89) u122 122),Z2356,Z3521⟩,⟨⟨(R Z669 u69 69),Z4155,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u32 (R u16 Z1614 16) 32),(R Z2593 u122 122),Z3811⟩,⟨Z922,Z1870,Z2806,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3952,(R u1 Z37 1),(R u1 Z37 1)⟩,Z968,Z1931,Z2856⟩,⟨⟨Z293,Z4024,Z293,Z293⟩,Z1129,Z2154,(R (R Z3313 u96 96) u124 124)⟩,⟨⟨Z533,Z4109,Z533,Z533⟩,(R (R Z1443 u96 96) u124 124),Z2387,Z3620⟩,⟨Z724,Z1756,Z2658,Z3866⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3970,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1013 u28 28),(R u37 Z1970 37),Z2909⟩,⟨⟨(R Z400 u80 80),Z4042,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u32 Z1187 32),(R Z2218 u105 105),Z3341⟩,⟨⟨Z558,Z4125,Z558,Z558⟩,(R u32 Z1516 32),Z2421,Z3668⟩,⟨(R u32 (R u16 Z785 16) 32),Z1801,Z2680,Z3900⟩⟩,⟨⟨⟨Z149,Z3986,Z149,Z149⟩,Z1041,Z2017,(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨Z472,Z4061,Z472,Z472⟩,Z1227,(R (R Z2299 u41 41) u61 61),Z3491⟩,⟨⟨Z618,Z4143,Z618,Z618⟩,(R u32 Z1560 32),(R Z2485 u80 80),Z3747⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1842 u44 44),Z2769,Z3918⟩⟩,⟨⟨⟨Z177,Z4006,Z177,Z177⟩,(R u21 Z1080 21),Z2047,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z501,Z4092,Z501,Z501⟩,Z1358,Z2362,Z3564⟩,⟨⟨(R u16 Z683 16),Z4159,(R u16 Z683 16),(R u16 Z683 16)⟩,(R u37 (R u1 Z1666 1) 37),(R (R Z2615 u49 49) u59 59),Z3823⟩,⟨Z926,(R u101 Z1890 101),Z2815,Z3935⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3940,(R u65 Z19 65),(R u65 Z19 65)⟩,Z934,(R u101 Z1896 101),Z2838⟩,⟨⟨Z182,(R Z4012 u124 124),Z182,Z182⟩,(R u85 Z1103 85),Z2052,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z506,(R Z4098 u124 124),Z506,Z506⟩,Z1372,Z2369,Z3575⟩,⟨⟨Z704,Z4164,Z704,Z704⟩,Z1723,Z2647,Z3829⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3958 u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,Z979,(R u101 Z1936 101),(R Z2884 u64 64)⟩,⟨⟨Z334,Z4030,Z334,Z334⟩,(R u85 Z1157 85),(R (R Z2167 u105 105) u122 122),Z3319⟩,⟨⟨Z544,Z4114,Z544,Z544⟩,(R u85 Z1475 85),Z2399,Z3645⟩,⟨Z766,Z1770,Z2664,Z3881⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3975,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1022,(R u101 Z1986 101),(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨(R Z405 u80 80),Z4048,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u32 Z1197 32),Z2256,Z3412⟩,⟨⟨Z599,Z4131,Z599,Z599⟩,Z1544,Z2429,Z3708⟩,⟨(R u16 Z790 16),Z1812,Z2692,Z3906⟩⟩,⟨⟨⟨Z158,Z3994,Z158,Z158⟩,(R u85 Z1060 85),Z2028,Z3158⟩,⟨⟨Z486,Z4080,Z486,Z486⟩,Z1305,Z2329,Z3506⟩,⟨⟨Z648,Z4148,Z648,Z648⟩,Z1591,Z2580,Z3784⟩,⟨Z896,Z1858,Z2793,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3944,(R u65 Z25 65),(R u65 Z25 65)⟩,Z944,Z1905,Z2842⟩,⟨⟨Z187,Z4016,Z187,Z187⟩,(R u85 Z1107 85),Z2056,Z3247⟩,⟨⟨Z518,Z4102,Z518,Z518⟩,(R u123 Z1387 123),Z2373,Z3593⟩,⟨Z715,Z1737,Z2651,Z3854⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3962,(R u65 Z64 65),(R u65 Z64 65)⟩,Z985,(R u101 Z1940 101),Z2900⟩,⟨⟨Z344,Z4034,Z344,Z344⟩,(R u85 Z1167 85),Z2188,Z3327⟩,⟨⟨Z548,Z4118,Z548,Z548⟩,Z1500,Z2412,Z3656⟩,⟨(R Z774 u80 80),Z1785,Z2668,Z3885⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3979,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1033,(R u101 Z1997 101),(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨(R u65 Z434 65),Z4053,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u32 Z1202 32),Z2264,Z3437⟩,⟨⟨Z611,Z4135,Z611,Z611⟩,(R Z1548 u96 96),Z2462,Z3721⟩,⟨(R u32 (R u16 Z794 16) 32),Z1817,(R u37 (R u21 Z2710 21) 37),Z3910⟩⟩,⟨⟨⟨Z162,Z3998,Z162,Z162⟩,(R u85 Z1065 85),Z2033,Z3198⟩,⟨⟨Z492,Z4084,Z492,Z492⟩,Z1331,Z2353,Z3514⟩,⟨⟨Z660,Z4152,Z660,Z660⟩,Z1599,(R (R Z2589 u113 113) u122 122),Z3792⟩,⟨Z908,Z1867,Z2802,Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3949,(R u65 Z32 65),(R u65 Z32 65)⟩,Z959,(R u37 Z1910 37),Z2852⟩,⟨⟨Z288,Z4021,Z288,Z288⟩,(R u85 Z1111 85),Z2117,Z3298⟩,⟨⟨Z528,Z4106,Z528,Z528⟩,Z1428,Z2379,Z3615⟩,⟨(R Z720 u80 80),Z1753,Z2655,Z3862⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3967,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1008,(R u37 Z1959 37),Z2906⟩,⟨⟨(R u16 Z371 16),Z4039,(R u16 Z371 16),(R u16 Z371 16)⟩,(R u85 Z1171 85),(R (R Z2195 u44 44) u59 59),Z3337⟩,⟨⟨Z555,Z4122,Z555,Z555⟩,(R u32 Z1512 32),Z2416,Z3663⟩,⟨(R u16 Z781 16),Z1798,Z2676,Z3897⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3983,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1038,Z2009,(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨Z462,Z4057,Z462,Z462⟩,Z1220,(R Z2274 u124 124),Z3458⟩,⟨⟨Z615,Z4139,Z615,Z615⟩,(R u32 Z1557 32),Z2482,Z3737⟩,⟨(R u16 Z799 16),Z1828,Z2753,(R Z3915 u124 124)⟩⟩,⟨⟨⟨Z174,Z4002,Z174,Z174⟩,(R u85 Z1073 85),Z2044,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z498,Z4088,Z498,Z498⟩,(R (R Z1339 u89 89) u122 122),Z2358,Z3524⟩,⟨⟨(R Z670 u69 69),(R Z4156 u124 124),(R Z670 u69 69),(R Z670 u69 69)⟩,(R u32 (R u16 Z1620 16) 32),Z2594,Z3816⟩,⟨Z923,(R u37 Z1879 37),Z2811,Z3932⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3953,(R u1 Z38 1),(R u1 Z38 1)⟩,Z969,(R u101 Z1932 101),Z2859⟩,⟨⟨(R Z296 u69 69),Z4025,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1130 21),Z2158,(R (R Z3315 u96 96) u124 124)⟩,⟨⟨Z539,Z4110,Z539,Z539⟩,(R (R Z1445 u96 96) u124 124),Z2388,Z3632⟩,⟨Z761,Z1758,Z2659,Z3868⟩⟩,⟨⟨⟨Z87,Z3971,Z87,Z87⟩,(R Z1014 u28 28),(R u37 Z1971 37),Z2910⟩,⟨⟨(R Z401 u80 80),Z4043,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1189,Z2250,Z3351⟩,⟨⟨Z559,Z4126,Z559,Z559⟩,Z1532,Z2424,Z3670⟩,⟨(R u16 Z786 16),Z1808,Z2683,Z3901⟩⟩,⟨⟨⟨Z151,Z3990,Z151,Z151⟩,(R u21 Z1044 21),Z2019,(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨Z473,(R Z4062 u124 124),Z473,Z473⟩,(R Z1229 u96 96),(R u101 Z2304 101),Z3495⟩,⟨⟨(R Z639 u5 5),Z4144,(R Z639 u5 5),(R Z639 u5 5)⟩,(R u32 Z1562 32),(R Z2486 u80 80),Z3756⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1843 u44 44),Z2778,Z3919⟩⟩,⟨⟨⟨Z178,Z4008,Z178,Z178⟩,(R u21 Z1081 21),Z2048,(R Z3210 u122 122)⟩,⟨⟨Z502,Z4094,Z502,Z502⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2365,Z3566⟩,⟨⟨(R u16 Z685 16),Z4160,(R u16 Z685 16),(R u16 Z685 16)⟩,(R u37 (R u1 Z1672 1) 37),(R (R Z2616 u49 49) u59 59),Z3824⟩,⟨Z927,(R u101 Z1891 101),Z2829,Z3936⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
