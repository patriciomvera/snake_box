import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2722931 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3514795) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 106113677910161) (lf 136353804124246) (lf 106113677910161) (lf 106113677910161)) (lf 7896134315035445444742) (lf 66527500738633)) (node (node (lf 110512261111941) (lf 10200989720) (lf 110512261111941) (lf 110512261111941)) (lf 1417261) (lf 14027448463) (lf 140203773452463)) (node (node (lf 117110136316053) (lf 14227767331) (lf 117110136316053) (lf 117110136316053)) (lf 1387141674337476628) (lf 136904298930391) (lf 141304358756543)) (node (node (lf 51129237069845) (lf 16107044918) (lf 51129237069845) (lf 51129237069845)) (lf 69823350956063) (lf 123710025195735) (lf 3359007))) (node (node (node (lf 2483134469) (lf 3506545) (lf 2483134469) (lf 2483134469)) (node (lf 1335331) (lf 131956831289446) (lf 1335331) (lf 1335331)) (lf 128107132035269) (lf 136904835899561)) (node (node (lf 87420906365063) (lf 86871887822876) (lf 87420906365063) (lf 87420906365063)) (lf 15906218125) (lf 53331750363153) (lf 132507192074449)) (node (node (lf 118207768879251) (lf 16644333688) (lf 118207768879251) (lf 118207768879251)) (lf 66524279119897) (lf 1794139) (lf 141304358772929)) (node (node (lf 1302559) (lf 138551351017536) (lf 1302559) (lf 1302559)) (lf 11806208975238779568160) (lf 9371954918371161129118) (lf 3391797))) (node (node (node (lf 1543626759) (lf 3539325) (lf 1543626759) (lf 1543626759)) (lf 99517413499013) (lf 1794255) (lf 62129722662989)) (node (node (lf 7674638256168252833928) (lf 138548935098396) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040583343) (lf 132506252353737) (lf 2072757)) (node (node (lf 10330428900450345598984) (lf 1376363) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 68723839311925) (lf 68725987057693) (lf 3187075)) (node (node (lf 8191075032088930599054) (lf 16107724912) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 1153027620096835744) (lf 9445746397716005126304) (lf 3522881))) (node (node (node (lf 13745036271621) (lf 109960827043856) (lf 13745036271621) (lf 13745036271621)) (lf 1044928033423917192) (lf 13758931085) (lf 9298226494919463764140)) (node (node (lf 29138736029701) (lf 136350046027806) (lf 29138736029701) (lf 29138736029701)) (lf 132504104607919) (lf 1761367) (lf 17249018073)) (node (node (lf 1269787) (lf 12080472116) (lf 1269787) (lf 1269787)) (lf 139101174472877) (lf 139103053717661) (lf 3326217)) (node (node (lf 35736342732825) (lf 117661971955796) (lf 35736342732825) (lf 35736342732825)) (lf 125908377182341) (lf 128108608413863) (lf 3391829)))) (node (node (node (node (lf 1597573) (lf 3457381) (lf 1597573) (lf 1597573)) (node (lf 106113677893785) (lf 126458870415456) (lf 106113677893785) (lf 106113677893785)) (lf 44535120437257) (lf 136904835916005)) (node (node (lf 110512261243017) (lf 109961363914776) (lf 110512261243017) (lf 110512261243017)) (lf 7315267629) (lf 16040845519) (lf 9372026984762365821102)) (node (node (lf 7822230218758660702340) (lf 15033172003) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 103915996881045) (lf 136903762043033) (lf 140754602934462)) (node (node (lf 103914654638235) (lf 12885450816) (lf 103914654638235) (lf 103914654638235)) (lf 106115691405471) (lf 140202833862871) (lf 3309861))) (node (node (node (lf 11074084997) (lf 3424633) (lf 11074084997) (lf 11074084997)) (node (lf 1368227) (lf 16108052592) (lf 1368227) (lf 1368227)) (lf 7969930299079227113608) (lf 132506789159081)) (node (node (lf 113810124955783) (lf 98966515908636) (lf 113810124955783) (lf 113810124955783)) (lf 3288719375) (lf 123709085573321) (lf 9445818464107210014928)) (node (node (lf 118208171532435) (lf 17046986878) (lf 118208171532435) (lf 118208171532435)) (lf 4228341787) (lf 14832853147) (lf 141304224686305)) (node (node (lf 86441664369572614550798358) (lf 14227767363) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 106115691421857) (lf 12986944728738600452128) (lf 3522869))) (node (node (node (lf 11208302727) (lf 3539327) (lf 11208302727) (lf 11208302727)) (lf 1368103) (lf 1679437) (lf 68726792429645)) (node (node (lf 10403094675) (lf 11275583518) (lf 10403094675) (lf 10403094675)) (lf 35737416622097) (lf 8855446076609906966728) (lf 1040505)) (node (node (lf 119307280507029) (lf 16912810108) (lf 119307280507029) (lf 119307280507029)) (lf 68723570810925) (lf 105181121517887267174711324) (lf 3260675)) (node (node (lf 8191210140077751713934) (lf 16913031292) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 1614019) (lf 59930430971973) (lf 3424585))) (node (node (node (lf 9740205138888510980100) (lf 125353990062096) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 483373) (lf 1695823) (lf 62129856897071)) (node (node (lf 46732801187861) (lf 1376419) (lf 46732801187861) (lf 46732801187861)) (lf 106114751766673) (lf 119311441649815) (lf 2072701)) (node (node (lf 10404369013426501148690) (lf 139650057355316) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 9298023808194401697964) (lf 9298167940976811278492) (lf 3408153)) (node (node (lf 53330676293661) (lf 14227955796) (lf 53330676293661) (lf 53330676293661)) (lf 8412670172895966150788) (lf 127558852591782) (lf 3539285)))) (node (node (node (node (lf 1335443) (lf 3309933) (lf 1335443) (lf 1335443)) (node (lf 123708011454621) (lf 138553498501216) (lf 123708011454621) (lf 123708011454621)) (lf 12101532530700077023240) (lf 132506789404873)) (node (node (lf 95117487743109) (lf 125354526933016) (lf 95117487743109) (lf 95117487743109)) (lf 12685025453) (lf 53331750412361) (lf 62129722695761)) (node (node (lf 30238247673875) (lf 15435874339) (lf 30238247673875) (lf 30238247673875)) (lf 35737953558581) (lf 136903762026697) (lf 141304359002353)) (node (node (lf 121508719730843) (lf 117660629778496) (lf 121508719730843) (lf 121508719730843)) (lf 140200686117023) (lf 140202833862815) (lf 3162411))) (node (node (node (lf 11074183301) (lf 3539321) (lf 11074183301) (lf 11074183301)) (node (lf 10773132750418740527108) (lf 16913358972) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 8560262142083443753096) (lf 8855486620552901755048)) (node (node (lf 44533509398537) (lf 109961632350236) (lf 44533509398537) (lf 44533509398537)) (lf 7449468943) (lf 123709085573265) (lf 9445818464106941382832)) (node (node (lf 1253401) (lf 1376323) (lf 1253401) (lf 1253401)) (lf 104466222637210) (lf 53332555817045) (lf 141303956250817)) (node (node (lf 105014166282395) (lf 15033172035) (lf 105014166282395) (lf 105014166282395)) (lf 106115557105825) (lf 1585320401323032608) (lf 3277117))) (node (node (node (lf 13355835527) (lf 9663963152) (lf 13355835527) (lf 13355835527)) (lf 127004935774343) (lf 6241755205) (lf 132507057823949)) (node (node (lf 15944596496403) (lf 13087522846) (lf 15944596496403) (lf 15944596496403)) (lf 62126769446957) (lf 1744981) (lf 1040487)) (node (node (lf 119307817394325) (lf 12080144436) (lf 119307817394325) (lf 119307817394325)) (lf 106115557187741) (lf 121510733455517) (lf 3416479)) (node (node (lf 53328528793629) (lf 117661166649416) (lf 53328528793629) (lf 53328528793629)) (lf 55531042086981) (lf 1603340847951945796) (lf 3195211))) (node (node (node (lf 92919001325703) (lf 138548129792016) (lf 92919001325703) (lf 92919001325703)) (lf 1433773) (lf 5436465167) (lf 110620845065368920025317422)) (node (node (lf 117108257235091) (lf 1335350) (lf 117108257235091) (lf 117108257235091)) (lf 132503030800529) (lf 118761685827734) (lf 208915598639164)) (node (node (lf 102814874558611) (lf 13422362678) (lf 102814874558611) (lf 102814874558611)) (lf 35738356244535) (lf 69825498701915) (lf 3522841)) (node (node (lf 53330676293649) (lf 138552693194836) (lf 53330676293649) (lf 53330676293649)) (lf 118211393167559) (lf 62129454243941) (lf 3277149)))) (node (node (node (node (lf 872488965) (lf 3408241) (lf 872488965) (lf 872488965)) (node (lf 123708011454609) (lf 136354743648356) (lf 123708011454609) (lf 123708011454609)) (lf 128107132035271) (lf 128108608430249)) (node (node (lf 112710479093893) (lf 131951596797976) (lf 112710479093893) (lf 112710479093893)) (lf 11611185293) (lf 53331750395977) (lf 13577312605488510795824)) (node (node (lf 30238247673863) (lf 1925283) (lf 30238247673863) (lf 30238247673863)) (lf 66524816023607) (lf 123709622395033) (lf 141304358969569)) (node (node (lf 8117414157133615939732) (lf 12885778496) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1581121) (lf 140202699579599) (lf 3309867))) (node (node (node (lf 1105927) (lf 3416479) (lf 1105927) (lf 1105927)) (node (lf 125905692598437) (lf 139654083887216) (lf 125905692598437) (lf 125905692598437)) (lf 1695949) (lf 1941739)) (node (node (lf 7674566190327676371080) (lf 125354795368476) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12819226791) (lf 114912724066449) (lf 2040021)) (node (node (lf 84626873552489231146975240) (lf 14362673238) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 33539064504349) (lf 68725987057749) (lf 9482770506747171700928)) (node (node (lf 105014032031887) (lf 15435874371) (lf 105014032031887) (lf 105014032031887)) (lf 1153027620231151792) (lf 141302345375905) (lf 3408193))) (node (node (node (lf 7305658333200028598407) (lf 9664118800) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 97318121824393) (lf 15906513101) (lf 139104127393965)) (node (node (lf 46732801122323) (lf 123155906297886) (lf 46732801122323) (lf 46732801122323)) (lf 106114751783081) (lf 186922681532436) (lf 843831)) (node (node (lf 972865490711134356) (lf 117659824472116) (lf 972865490711134356) (lf 972865490711134356)) (lf 106115557138605) (lf 139103322218701) (lf 3547567)) (node (node (lf 35736342749201) (lf 131954818023496) (lf 35736342749201) (lf 35736342749201)) (lf 117111478853765) (lf 13134568226422339960868) (lf 3342667))) (node (node (node (lf 92918464454789) (lf 10200834072) (lf 92918464454789) (lf 92918464454789)) (lf 1532079) (lf 7449731087) (lf 132507192058031)) (node (node (lf 99516339658901) (lf 1335363) (lf 99516339658901) (lf 99516339658901)) (lf 33538930286629) (lf 119311441764553) (lf 2089087)) (node (node (lf 981871590655615122) (lf 15301640246) (lf 981871590655615122) (lf 981871590655615122)) (lf 35738356211743) (lf 69825498701903) (lf 3326235)) (node (node (lf 123705863954589) (lf 126458199326806) (lf 123705863954589) (lf 123705863954589)) (lf 127007083520135) (lf 62129454243913) (lf 3408225))))) (node (node (node (node (node (lf 1106053) (lf 3539297) (lf 1106053) (lf 1106053)) (node (lf 123705863954577) (lf 138552827412566) (lf 123705863954577) (lf 123705863954577)) (lf 8486430125394151096454) (lf 66528037642313)) (node (node (lf 92919001391241) (lf 105563317338136) (lf 92919001391241) (lf 92919001391241)) (lf 3288703013) (lf 14966972615) (lf 140203773255855)) (node (node (lf 99516339626117) (lf 14228414548) (lf 99516339626117) (lf 99516339626117)) (lf 1387139475112755220) (lf 123709622509721) (lf 140203773386943)) (node (node (lf 85837127663781805736280084) (lf 16643981366) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 34638576148511) (lf 140202833862875) (lf 3522847))) (node (node (node (lf 2483200005) (lf 3539313) (lf 2483200005) (lf 2483200005)) (node (lf 303139) (lf 136354877866086) (lf 303139) (lf 303139)) (lf 114912455598217) (lf 128108474212521)) (node (node (lf 96217938927759) (lf 10469269532) (lf 96217938927759) (lf 96217938927759)) (lf 8707709976289488437388) (lf 62127843385361) (lf 132507192074417)) (node (node (lf 87421443301511) (lf 16912449571) (lf 87421443301511) (lf 87421443301511)) (lf 66524816023577) (lf 6376104027) (lf 141304224751857)) (node (node (lf 34636696870935) (lf 139650862661696) (lf 34636696870935) (lf 34636696870935)) (lf 11806208975238779502624) (lf 1843297) (lf 3424565))) (node (node (node (lf 2617368583) (lf 3359103) (lf 2617368583) (lf 2617368583)) (lf 125906229502117) (lf 1925327) (lf 62129722662957)) (node (node (lf 1204243) (lf 139648446742556) (lf 1204243) (lf 1204243)) (lf 16040452239) (lf 123709085524113) (lf 1876181)) (node (node (lf 10330428900450345582600) (lf 1925288) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 68723839311917) (lf 68725718556749) (lf 3195139)) (node (node (lf 8191210140627843104918) (lf 16643981379) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1597507) (lf 9445746397715736690848) (lf 3547567))) (node (node (node (lf 40133852209157) (lf 116557896908816) (lf 40133852209157) (lf 40133852209157)) (lf 1044931881915957384) (lf 15906611405) (lf 1957999)) (node (node (lf 46730922074117) (lf 138549069316126) (lf 46730922074117) (lf 46730922074117)) (lf 106114751766697) (lf 1540282755446259734) (lf 16712016089)) (node (node (lf 32437673631771) (lf 131953475846196) (lf 32437673631771) (lf 32437673631771)) (lf 139101174472861) (lf 139103053652125) (lf 3326221)) (node (node (lf 53328528777241) (lf 123159530176596) (lf 53328528777241) (lf 53328528777241)) (lf 8412670172896167502018) (lf 131407143297191) (lf 3424597)))) (node (node (node (node (lf 1204359) (lf 3506533) (lf 1204359) (lf 1204359)) (node (lf 123705863938201) (lf 15772418144) (lf 123705863938201) (lf 123705863938201)) (lf 12101532530700077023300) (lf 128108608659657)) (node (node (lf 1155085) (lf 116558433779736) (lf 1155085) (lf 1155085)) (lf 4094009381) (lf 16040714383) (lf 1974385)) (node (node (lf 7822230220957683957892) (lf 15033720928) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 103366241058964) (lf 123709622493385) (lf 1153061708313116862)) (node (node (lf 86322065875085) (lf 13087801408) (lf 86322065875085) (lf 86322065875085)) (lf 140200686117051) (lf 123710025162911) (lf 3326245))) (node (node (node (lf 13221568645) (lf 3449251) (lf 13221568645) (lf 13221568645)) (node (lf 1351717) (lf 16643981419) (lf 1351717) (lf 1351717)) (lf 8560226109437932765320) (lf 136904835670185)) (node (node (lf 927837191354310790) (lf 10469425180) (lf 927837191354310790) (lf 927837191354310790)) (lf 7449485359) (lf 132505178595529) (lf 9445818464107210014896)) (node (node (lf 118208171532423) (lf 12080971828) (lf 118208171532423) (lf 118208171532423)) (lf 12819341499) (lf 14967070875) (lf 141304224686273)) (node (node (lf 86441664369572614550798350) (lf 14228676692) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 141300197744829) (lf 1585320401457348640) (lf 3359031))) (node (node (node (lf 13355786375) (lf 83572547584016) (lf 13355786375) (lf 13355786375)) (lf 10847144907794593103878) (lf 5436448837) (lf 68726792429613)) (node (node (lf 10403111059) (lf 98966650126366) (lf 10403111059) (lf 10403111059)) (lf 62126769446959) (lf 8265082710607389065360) (lf 991335)) (node (node (lf 119307817394327) (lf 17047027838) (lf 119307817394327) (lf 119307817394327)) (lf 68723570810909) (lf 123709890978005) (lf 3293443)) (node (node (lf 1318945) (lf 17046683715) (lf 1318945) (lf 1318945)) (lf 1630403) (lf 59930430971941) (lf 3457353))) (node (node (node (lf 84122371432583) (lf 126453501706256) (lf 84122371432583) (lf 84122371432583)) (lf 483375) (lf 5436465223) (lf 69826572574799)) (node (node (lf 46732801122309) (lf 12080021539) (lf 46732801122309) (lf 46732801122309)) (lf 132504104607917) (lf 122609976533143) (lf 68726792364093)) (node (node (lf 87421711769747) (lf 12885426230) (lf 87421711769747) (lf 87421711769747)) (lf 9298023808194401632412) (lf 9298154428528259072156) (lf 3424537)) (node (node (lf 35736342700049) (lf 15772319828) (lf 35736342700049) (lf 35736342700049)) (lf 1630279) (lf 1071984270166769830) (lf 3359063)))) (node (node (node (node (lf 1597587) (lf 3211631) (lf 1597587) (lf 1597587)) (node (lf 106113677861009) (lf 139653010145376) (lf 106113677861009) (lf 106113677861009)) (lf 12101532530700077006856) (lf 132506789404841)) (node (node (lf 95118293082253) (lf 126454038577176) (lf 95118293082253) (lf 95118293082253)) (lf 11879686285) (lf 62127843434569) (lf 13577312605488510992464)) (node (node (lf 17044108140551) (lf 15436374118) (lf 17044108140551) (lf 17044108140551)) (lf 31339772813337) (lf 119311307448473) (lf 141304359002337)) (node (node (lf 121506840682645) (lf 123158187999296) (lf 121506840682645) (lf 121506840682645)) (lf 140200551866527) (lf 140202699612375) (lf 3195179))) (node (node (node (lf 13221666949) (lf 3187075) (lf 13221666949) (lf 13221666949)) (node (lf 10773348923200854310916) (lf 17047576702) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 647245) (lf 9150666052578913616040)) (node (node (lf 97316510998665) (lf 116558702215196) (lf 97316510998665) (lf 97316510998665)) (lf 11879702695) (lf 132505178595473) (lf 9445818463007429755056)) (node (node (lf 31338296188949) (lf 1597608) (lf 31338296188949) (lf 31338296188949)) (lf 1548349) (lf 68725987057755) (lf 141303956119745)) (node (node (lf 105014166282391) (lf 15033983072) (lf 105014166282391) (lf 105014166282391)) (lf 141300197728433) (lf 141302345490641) (lf 3277119))) (node (node (node (lf 11208417415) (lf 10939924496) (lf 11208417415) (lf 11208417415)) (lf 783718705347707014) (lf 7315628109) (lf 139104396091597)) (node (node (lf 29138736029715) (lf 109961766567966) (lf 29138736029715) (lf 29138736029715)) (lf 62126769446929) (lf 51132995510293) (lf 1040471)) (node (node (lf 119307817394313) (lf 13087703092) (lf 119307817394313) (lf 119307817394313)) (lf 139101174472891) (lf 139103053766813) (lf 3449251)) (node (node (lf 18144022437905) (lf 123158724870216) (lf 18144022437905) (lf 18144022437905)) (lf 55531042021381) (lf 1603340847951945764) (lf 3244363))) (node (node (node (lf 110511187370119) (lf 139647641436176) (lf 110511187370119) (lf 110511187370119)) (lf 1417379) (lf 6375989319) (lf 110621361574202983892762670)) (node (node (lf 99516339626131) (lf 12885426211) (lf 99516339626131) (lf 99516339626131)) (lf 132504104607889) (lf 999917878962077846) (lf 1711436585126035516)) (node (node (lf 120407060603027) (lf 14227767350) (lf 120407060603027) (lf 120407060603027)) (lf 35738356244511) (lf 53332690034719) (lf 3244315)) (node (node (lf 88521357631641) (lf 139652204838996) (lf 88521357631641) (lf 88521357631641)) (lf 127007486189767) (lf 66527500755045) (lf 3211615)))) (node (node (node (node (lf 1409359877) (lf 3441009) (lf 1409359877) (lf 1409359877)) (node (lf 7084274890716363292816) (lf 138553766936676) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 114912455614601) (lf 132506789388489)) (node (node (lf 112711552966797) (lf 136349643374616) (lf 112711552966797) (lf 112711552966797)) (lf 15906218149) (lf 62128917192781) (lf 13577312605488242360368)) (node (node (lf 47832447000599) (lf 16107044899) (lf 47832447000599) (lf 47832447000599)) (lf 66524279136281) (lf 136904298930329) (lf 141304358969537)) (node (node (lf 8117414157133615939724) (lf 15772155968) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 35738356260913) (lf 122609976598687) (lf 3326251))) (node (node (node (lf 1006706695) (lf 3441021) (lf 1006706695) (lf 1006706695)) (node (lf 99517145063557) (lf 138555109113976) (lf 99517145063557) (lf 99517145063557)) (lf 1679555) (lf 1958123)) (node (node (lf 7674638247921714299016) (lf 126454307012636) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11745419407) (lf 132506252353741) (lf 2039989)) (node (node (lf 10330320810210796666888) (lf 15033761888) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 68723570860085) (lf 53332555767837) (lf 9482770506746634698944)) (node (node (lf 122608365592731) (lf 15436636262) (lf 122608365592731) (lf 122608365592731)) (lf 1153027620231151776) (lf 9445746397716005191888) (lf 3440961))) (node (node (node (lf 1122313) (lf 105562780467216) (lf 1122313) (lf 1122313)) (lf 97318121808009) (lf 14027432077) (lf 9298240007368016167084)) (node (node (lf 15944596496389) (lf 125354929586206) (lf 15944596496389) (lf 15944596496389)) (lf 97318524493969) (lf 1531274456545656852) (lf 712759)) (node (node (lf 972861642219094152) (lf 123157382692916) (lf 972861642219094152) (lf 972861642219094152)) (lf 106115557138589) (lf 123709890863261) (lf 3383707)) (node (node (lf 53328528793617) (lf 136352864600136) (lf 53328528793617) (lf 53328528793617)) (lf 125907571875973) (lf 1062977070777794724) (lf 3178833))) (node (node (node (lf 110510650499205) (lf 10939990040) (lf 110510650499205) (lf 110510650499205)) (lf 1925295) (lf 14027448519) (lf 140203907735759)) (node (node (lf 117108525703317) (lf 1597603) (lf 117108525703317) (lf 117108525703317)) (lf 33538930286613) (lf 136903762043093) (lf 1720444884026638398)) (node (node (lf 981886983952629915) (lf 15435874358) (lf 981886983952629915) (lf 981886983952629915)) (lf 69823350956087) (lf 53332689936415) (lf 3440925)) (node (node (lf 88521357598865) (lf 14362173526) (lf 88521357598865) (lf 88521357598865)) (lf 127008023109831) (lf 66527500755017) (lf 3440993))))) (node (node (node (node (node (lf 1204357) (lf 3391845) (lf 1204357) (lf 1204357)) (node (lf 123708011454623) (lf 139652339056726) (lf 123708011454623) (lf 123708011454623)) (lf 8486466157489704943750) (lf 13282196226605860044900)) (node (node (lf 110511187435657) (lf 10201096216) (lf 110511187435657) (lf 110511187435657)) (lf 4094042157) (lf 16040714439) (lf 9372026984762366017710)) (node (node (lf 117108525670533) (lf 14362001443) (lf 117108525670533) (lf 117108525670533)) (lf 1387141674136010772) (lf 136903762043081) (lf 140754603065566)) (node (node (lf 85837127663781805736230924) (lf 16912449590) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 34638307647519) (lf 123710025195679) (lf 3178789))) (node (node (node (lf 9463472261) (lf 3252619) (lf 9463472261) (lf 9463472261)) (node (lf 319523) (lf 138553901154406) (lf 319523) (lf 319523)) (lf 119311039013001) (lf 136905372803273)) (node (node (lf 113810124972175) (lf 10940022812) (lf 113810124972175) (lf 113810124972175)) (lf 3288719399) (lf 62128917192721) (lf 141303419363537)) (node (node (lf 118208171548823) (lf 16912769148) (lf 118208171548823) (lf 118208171548823)) (lf 4228358203) (lf 6376087579) (lf 141304224751841)) (node (node (lf 86440483642843358226989070) (lf 13422362691) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 11806208975238511067168) (lf 53332690051153) (lf 3473717))) (node (node (node (lf 2617434119) (lf 3383707) (lf 2617434119) (lf 2617434119)) (lf 8412490009117514285188) (lf 1794243) (lf 68727060930637)) (node (node (lf 1812127763) (lf 10603487262) (lf 1812127763) (lf 1812127763)) (lf 8781505959783715618958) (lf 132505178546321) (lf 1876149)) (node (node (lf 88520954929301) (lf 16107503728) (lf 88520954929301) (lf 88520954929301)) (lf 68723839311901) (lf 68725718556701) (lf 3227907)) (node (node (lf 8191210140627843104910) (lf 16644595832) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 565315) (lf 9445746396616225063072) (lf 3211591))) (node (node (node (lf 40133852274697) (lf 117657408552976) (lf 40133852274697) (lf 40133852274697)) (lf 1044931881915941000) (lf 15906480269) (lf 69826572574823)) (node (node (lf 46732801155093) (lf 139648580960286) (lf 46732801155093) (lf 46732801155093)) (lf 97318390276241) (lf 122610110881991) (lf 141303956185305)) (node (node (lf 50029859676187) (lf 136351522422836) (lf 50029859676187) (lf 50029859676187)) (lf 103915996946589) (lf 9298167940976811344076) (lf 3277079)) (node (node (lf 35736342732817) (lf 125358553464916) (lf 35736342732817) (lf 35736342732817)) (lf 7822338331541218279556) (lf 130857454854342) (lf 3473749)))) (node (node (node (node (lf 1335431) (lf 3539301) (lf 1335431) (lf 1335431)) (node (lf 106113677893777) (lf 131956428636256) (lf 106113677893777) (lf 106113677893777)) (lf 12101424440460528091144) (lf 128108608659625)) (node (node (lf 9887797121270329483268) (lf 117657945423896) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7315234853) (lf 8781650092566125265038) (lf 62129856946257)) (node (node (lf 1237015) (lf 15301640227) (lf 1237015) (lf 1237015)) (lf 4228309015) (lf 136904298930389) (lf 140203706269886)) (node (node (lf 103914386186389) (lf 109964048269376) (lf 103914386186389) (lf 103914386186389)) (lf 106115691307167) (lf 140202833862863) (lf 3211559))) (node (node (node (lf 10000375941) (lf 3473785) (lf 10000375941) (lf 10000375941)) (node (lf 55528894341157) (lf 16644923512) (lf 55528894341157) (lf 55528894341157)) (lf 8560262138234951729288) (lf 9150666052579048063176)) (node (node (lf 1187857) (lf 105563585773596) (lf 1187857) (lf 1187857)) (lf 3154436111) (lf 114912858284177) (lf 8892402629997261095088)) (node (node (lf 711652314142883974) (lf 1376310) (lf 711652314142883974) (lf 711652314142883974)) (lf 12685107355) (lf 122060556427418) (lf 141304224555201)) (node (node (lf 86441664369572614550765582) (lf 14362001475) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 141300197744817) (lf 12986944728738600452128) (lf 3408183))) (node (node (node (lf 10134610055) (lf 85771570872336) (lf 10134610055) (lf 10134610055)) (lf 96218610196615) (lf 6241787981) (lf 110016824868412175078228012)) (node (node (lf 84672462880915) (lf 10603642910) (lf 84672462880915) (lf 84672462880915)) (lf 62125695688721) (lf 8855378520966094717072) (lf 991319)) (node (node (lf 119307280507017) (lf 12080037940) (lf 119307280507017) (lf 119307280507017)) (lf 95509714830349899919622172) (lf 139103322218715) (lf 3326211)) (node (node (lf 18144022470681) (lf 17047249022) (lf 18144022470681) (lf 18144022470681)) (lf 1613893) (lf 57731139018789) (lf 3490121))) (node (node (node (lf 92918464454791) (lf 131951059927056) (lf 92918464454791) (lf 92918464454791)) (lf 876591) (lf 6376005711) (lf 69826572574767)) (node (node (lf 86321931657363) (lf 12080930868) (lf 86321931657363) (lf 86321931657363)) (lf 106114751733905) (lf 122060287959238) (lf 208915598770268)) (node (node (lf 102815008792731) (lf 548918) (lf 102815008792731) (lf 102815008792731)) (lf 9298010295745849426076) (lf 9298167940976408625308) (lf 3473689)) (node (node (lf 53328528744465) (lf 131955623329876) (lf 53328528744465) (lf 53328528744465)) (lf 56630151028807) (lf 130857387475110) (lf 3178845)))) (node (node (node (node (lf 873787397950718084) (lf 3285391) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 123705863905425) (lf 126459138850916) (lf 123705863905425) (lf 123705863905425)) (lf 114912455614661) (lf 136904835915977)) (node (node (lf 112710479126669) (lf 10201423896) (lf 112710479126669) (lf 112710479126669)) (lf 15906250925) (lf 62128917192783) (lf 13577312605488510992432)) (node (node (lf 30238650343447) (lf 1925155) (lf 30238650343447) (lf 30238650343447)) (lf 66524279136309) (lf 136903762026649) (lf 141304359002305)) (node (node (lf 6936696433977169445004) (lf 125357211287616) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 140200551768223) (lf 122610245099679) (lf 3244331))) (node (node (node (lf 13221798021) (lf 3219847) (lf 13221798021) (lf 13221798021)) (node (lf 99517413531813) (lf 136355548954736) (lf 99517413531813) (lf 99517413531813)) (lf 745551) (lf 893035)) (node (node (lf 114910844559497) (lf 117658213859356) (lf 114910844559497) (lf 114910844559497)) (lf 12819243183) (lf 123709085556937) (lf 2072825)) (node (node (lf 31337759285257) (lf 13423149128) (lf 31337759285257) (lf 31337759285257)) (lf 35738222026805) (lf 68725718605909) (lf 141303419248833)) (node (node (lf 87421577519247) (lf 15301640259) (lf 87421577519247) (lf 87421577519247)) (lf 141300197728417) (lf 141302345490593) (lf 3350935))) (node (node (node (lf 13355901063) (lf 11275468816) (lf 13355901063) (lf 13355901063)) (lf 1035923583015338118) (lf 14027432133) (lf 139104396091565)) (node (node (lf 46730922074131) (lf 116558836432926) (lf 46730922074131) (lf 46730922074131)) (lf 11215908654132681342992) (lf 186923151433796) (lf 1040439)) (node (node (lf 720660063086346376) (lf 109963242962996) (lf 720660063086346376) (lf 720660063086346376)) (lf 103916399665309) (lf 123709890928845) (lf 3482023)) (node (node (lf 35736342749209) (lf 125357748158536) (lf 35736342749209) (lf 35736342749209)) (lf 117111747322053) (lf 1603338648727093284) (lf 3260747))) (node (node (node (lf 110512261111943) (lf 85772107743256) (lf 110512261111943) (lf 110512261111943)) (lf 1532077) (lf 7449731143) (lf 140203907735783)) (node (node (lf 117108525670547) (lf 12886237248) (lf 117108525670547) (lf 117108525670547)) (lf 8855301943827497320592) (lf 122060220711062) (lf 1711436585126035516)) (node (node (lf 120409073885339) (lf 14362001462) (lf 120409073885339) (lf 120409073885339)) (lf 69823350956091) (lf 69825498701911) (lf 3277083)) (node (node (lf 88521357631633) (lf 123159664394326) (lf 88521357631633) (lf 88521357631633)) (lf 127008023060679) (lf 57731273498697) (lf 3318163)))) (node (node (node (node (lf 2483101701) (lf 3457393) (lf 2483101701) (lf 2483101701)) (node (lf 8264866511433774596240) (lf 139653278580836) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 119310502125705) (lf 132506789388457)) (node (node (lf 918828892453707908) (lf 138548666662936) (lf 918828892453707908) (lf 918828892453707908)) (lf 12684992653) (lf 53331750395921) (lf 13577312604388730732592)) (node (node (lf 84023517546408279781031942) (lf 16107462768) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 35737953542169) (lf 136903761928345) (lf 141304358904033)) (node (node (lf 8117414155484147122316) (lf 131954281152576) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 96716463925156082222497824) (lf 140202699579551) (lf 3178801))) (node (node (node (lf 1543577607) (lf 3473789) (lf 1543577607) (lf 1543577607)) (node (lf 125906229469349) (lf 139654620758136) (lf 125906229469349) (lf 125906229469349)) (lf 1794253) (lf 1941613)) (node (node (lf 7674638256168252850316) (lf 131951865233436) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16040452263) (lf 123709085556881) (lf 2072805)) (node (node (lf 10330428900450345598996) (lf 15302197348) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 35738221977645) (lf 68725987057741) (lf 9482761497348356702400)) (node (node (lf 105014031999119) (lf 1597547) (lf 105014031999119) (lf 105014031999119)) (lf 9445602264933595480224) (lf 8302034753247350751392) (lf 3473729))) (node (node (node (lf 13745036271623) (lf 9664225296) (lf 13745036271623) (lf 13745036271623)) (lf 792726454291169416) (lf 14832738501) (lf 8855504637150434525356)) (node (node (lf 29139004497941) (lf 126454441230366) (lf 29139004497941) (lf 29139004497941)) (lf 132503030849705) (lf 1531274456545656852) (lf 2039929)) (node (node (lf 972865490711134344) (lf 125356405981236) (lf 972865490711134344) (lf 972865490711134344)) (lf 139101174472885) (lf 139103322218653) (lf 3178761)) (node (node (lf 53330676293663) (lf 138551887888456) (lf 53330676293663) (lf 53330676293663)) (lf 117111747289221) (lf 1892455) (lf 3342673))) (node (node (node (lf 92919001325701) (lf 11275534360) (lf 92919001325701) (lf 92919001325701)) (lf 1532067) (lf 14966989007) (lf 140203907735727)) (node (node (lf 99516071190661) (lf 13422362659) (lf 99516071190661) (lf 99516071190661)) (lf 33538661720085) (lf 119311441764505) (lf 141304358887647)) (node (node (lf 981886983952621714) (lf 876598) (lf 981886983952621714) (lf 981886983952621714)) (lf 35738356146207) (lf 69825498701855) (lf 3490077)) (node (node (lf 106113677910169) (lf 15772336214) (lf 106113677910169) (lf 106113677910169)) (lf 118211393151111) (lf 66528037642341) (lf 3473761))))) (node (node (node (node (node (lf 1335429) (lf 3424613) (lf 1335429) (lf 1335429)) (node (lf 88521223381137) (lf 125359358771296) (lf 88521223381137) (lf 88521223381137)) (lf 1646665) (lf 132506789404901)) (node (node (lf 110512261177481) (lf 13087473688) (lf 110512261177481) (lf 110512261177481)) (lf 3288702989) (lf 13893165199) (lf 8855513644349823500462)) (node (node (lf 6641530511650192507012) (lf 14362632278) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11363464596172608667668) (lf 119311441666201) (lf 140754603065534)) (node (node (lf 88521223397525) (lf 17046683702) (lf 88521223397525) (lf 88521223397525)) (lf 96114251522628260181950494) (lf 123710025162959) (lf 3227941))) (node (node (node (lf 10000343173) (lf 3408249) (lf 10000343173) (lf 10000343173)) (node (lf 1351843) (lf 139653412798566) (lf 1351843) (lf 1351843)) (lf 8560262142083443769540) (lf 136905372803241)) (node (node (lf 96217938911367) (lf 11275567132) (lf 96217938911367) (lf 96217938911367)) (lf 4228259887) (lf 101553901283135817486237712) (lf 132507191877809)) (node (node (lf 118207768879239) (lf 17046683683) (lf 118207768879239) (lf 118207768879239)) (lf 4094124059) (lf 14967087323) (lf 141304224751809)) (node (node (lf 86441664234464075638292494) (lf 13423370312) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 11806208974138999439392) (lf 1585320401457348688) (lf 3506485))) (node (node (node (lf 10134560903) (lf 3506559) (lf 10134560903) (lf 10134560903)) (lf 8412526040113556504708) (lf 1053962173398220994) (lf 68727060930605)) (node (node (lf 10134659219) (lf 10940039198) (lf 10134659219) (lf 10134659219)) (lf 1450033) (lf 132506252353681) (lf 1745077)) (node (node (lf 84122774184073) (lf 16644374648) (lf 84122774184073) (lf 84122774184073)) (lf 33538661785629) (lf 105181121531399715726917660) (lf 3252619)) (node (node (lf 8191210140627843072142) (lf 16912449603) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 581699) (lf 1876069) (lf 3408201))) (node (node (node (lf 9739988966106397196292) (lf 123154966773776) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 385069) (lf 8707854109071898083468) (lf 62129856897103)) (node (node (lf 29139004465157) (lf 1376291) (lf 29139004465157) (lf 29139004465157)) (lf 132503030833321) (lf 122610110881943) (lf 140754200363224)) (node (node (lf 10404369013426366930962) (lf 138550545711156) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 139100905906333) (lf 9298167940976811344028) (lf 3375385)) (node (node (lf 53328528777233) (lf 126458065109076) (lf 53328528777233) (lf 53328528777233)) (lf 8412634141899923931268) (lf 130857454854310) (lf 3490133)))) (node (node (node (node (lf 1597575) (lf 3342697) (lf 1597575) (lf 1597575)) (node (lf 123705863938193) (lf 136354475212896) (lf 123705863938193) (lf 123705863938193)) (lf 12101532526851584983048) (lf 136905372803303)) (node (node (lf 86321394720901) (lf 123155503644696) (lf 86321394720901) (lf 86321394720901)) (lf 11879686309) (lf 1712209) (lf 62129856913489)) (node (node (lf 17044108140563) (lf 15302156388) (lf 17044108140563) (lf 17044108140563)) (lf 11437260579666835849238) (lf 123709622493337) (lf 141304359002361)) (node (node (lf 103914386186381) (lf 116561118134336) (lf 103914386186381) (lf 103914386186381)) (lf 140200686117039) (lf 123710025097375) (lf 3309863))) (node (node (node (lf 13221601413) (lf 3506553) (lf 13221601413) (lf 13221601413)) (node (lf 55528894275589) (lf 16912449643) (lf 55528894275589) (lf 55528894275589)) (lf 8560262142083443769480) (lf 9150666052579048063144)) (node (node (lf 26939175837705) (lf 13087506460) (lf 26939175837705) (lf 26939175837705)) (lf 7449600047) (lf 132506252353743) (lf 9445818464107209818288)) (node (node (lf 963857191810515078) (lf 12886278208) (lf 963857191810515078) (lf 963857191810515078)) (lf 12819325083) (lf 1810525) (lf 141303956250849)) (node (node (lf 88521357615255) (lf 14362894422) (lf 88521357615255) (lf 88521357615255)) (lf 141300197744801) (lf 1585320401457250336) (lf 3522871))) (node (node (node (lf 11208351879) (lf 86871082516496) (lf 11208351879) (lf 11208351879)) (lf 127005338443943) (lf 5436448781) (lf 139104396091621)) (node (node (lf 1220629) (lf 105563719991326) (lf 1220629) (lf 1220629)) (lf 35737416605713) (lf 8855446076609906966672) (lf 991287)) (node (node (lf 88520954912905) (lf 105565196386356) (lf 88520954912905) (lf 88520954912905)) (lf 106115557187765) (lf 123709890977949) (lf 3350935)) (node (node (lf 35736342749213) (lf 116561655005256) (lf 35736342749213) (lf 35736342749213)) (lf 55531042054213) (lf 59930162274341) (lf 3162443))) (node (node (node (lf 110510650499207) (lf 136349106503696) (lf 110510650499207) (lf 110510650499207)) (lf 10994736881380318609442) (lf 7449747535) (lf 62129856700463)) (node (node (lf 99516071190675) (lf 442403) (lf 99516071190675) (lf 99516071190675)) (lf 132504104607913) (lf 122060287959190) (lf 208915598770236)) (node (node (lf 120407194837147) (lf 1597494) (lf 120407194837147) (lf 120407194837147)) (lf 1564735) (lf 1826911) (lf 3490073)) (node (node (lf 53330676293657) (lf 136353669906516) (lf 53330676293657) (lf 53330676293657)) (lf 98531217821735768159698950) (lf 1908841) (lf 3244381)))) (node (node (node (node (lf 1089541) (lf 3342703) (lf 1089541) (lf 1089541)) (node (lf 123708011454617) (lf 131956697071716) (lf 123708011454617) (lf 123708011454617)) (lf 119311039013063) (lf 136904835915945)) (node (node (lf 95118293049477) (lf 15771828248) (lf 95118293049477) (lf 95118293049477)) (lf 12684992677) (lf 53331750412305) (lf 111225344864161882050265136)) (node (node (lf 47830836387863) (lf 1335403) (lf 47830836387863) (lf 47830836387863)) (lf 35737953558553) (lf 136904298930377) (lf 141304358969585)) (node (node (lf 8117288054694580748428) (lf 126456722931776) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 864796144299262110) (lf 140202699612319) (lf 3260715))) (node (node (node (lf 7231862348606289805445) (lf 3391869) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 95119098552453) (lf 138554572243056) (lf 95119098552453) (lf 95119098552453)) (lf 12175328519692063703106) (lf 909419)) (node (node (lf 6493974569610265067656) (lf 123155772080156) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16040468655) (lf 132505178579145) (lf 2040037)) (node (node (lf 31338296188937) (lf 14228455508) (lf 31338296188937) (lf 31338296188937)) (lf 68723839311931) (lf 53332555767885) (lf 9482770506747171700960)) (node (node (lf 105014032031895) (lf 15302418532) (lf 105014032031895) (lf 105014032031895)) (lf 869299194305052832) (lf 123709890961617) (lf 3375425))) (node (node (node (lf 13356032135) (lf 98965710602256) (lf 13356032135) (lf 13356032135)) (lf 92919941079177) (lf 14832771277) (lf 130307497500845)) (node (node (lf 29139004465171) (lf 117658348077086) (lf 29139004465171) (lf 29139004465171)) (lf 11216124826914795126800) (lf 186923151433748) (lf 843863)) (node (node (lf 7969714099905612644488) (lf 116560312827956) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 139100906021021) (lf 123709890928797) (lf 3514795)) (node (node (lf 53328528793625) (lf 126457259802696) (lf 53328528793625) (lf 53328528793625)) (lf 112713432342661) (lf 1603340847750348836) (lf 3293515))) (node (node (node (lf 84122371432581) (lf 86871619387416) (lf 84122371432581) (lf 84122371432581)) (lf 1433763) (lf 7449862223) (lf 132507192058063)) (node (node (lf 86321931657349) (lf 1597475) (lf 86321931657349) (lf 86321931657349)) (lf 1482805) (lf 123709622509781) (lf 1153060608667254972)) (node (node (lf 837756402579759250) (lf 15033172022) (lf 837756402579759250) (lf 837756402579759250)) (lf 35738356211759) (lf 53332690001951) (lf 3293467)) (node (node (lf 106113677910173) (lf 125358687682646) (lf 106113677910173) (lf 106113677910173)) (lf 118210990497927) (lf 66528037642343) (lf 3375457)))) (node (node (node (node (lf 4630585349) (lf 3482023) (lf 4630585349) (lf 4630585349)) (node (lf 8265006124671624741008) (lf 15772467302) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 128106595147913) (lf 136904835899593)) (node (node (lf 1171471) (lf 139648178307096) (lf 1171471) (lf 1171471)) (lf 15906349229) (lf 62128917192777) (lf 132507192107217)) (node (node (lf 87421443301523) (lf 16643981347) (lf 87421443301523) (lf 87421443301523)) (lf 66524816023605) (lf 9150593986187708924056) (lf 141304358904001)) (node (node (lf 8117414157133615890572) (lf 136352327729216) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 11806208975238779568176) (lf 140202699514015) (lf 3211569))) (node (node (node (lf 4764803079) (lf 3506557) (lf 4764803079) (lf 4764803079)) (node (lf 125905424130181) (lf 139654889193596) (lf 125905424130181) (lf 125905424130181)) (lf 1695939) (lf 68727060930661)) (node (node (lf 7674638256168252850312) (lf 136349911810076) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12819226767) (lf 132505178579089) (lf 2072789)) (node (node (lf 10330428896601853558792) (lf 15436415078) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 35738221977629) (lf 53332555702301) (lf 3162371)) (node (node (lf 7010483411371519295630) (lf 16107044931) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 1153027620231053472) (lf 9445746397716005191840) (lf 3506497))) (node (node (node (lf 40133852209159) (lf 13087408144) (lf 40133852209159) (lf 40133852209159)) (lf 1044931881915957412) (lf 15906480325) (lf 9298240007368015970476)) (node (node (lf 46731190542357) (lf 131951999451166) (lf 46731190542357) (lf 46731190542357)) (lf 106114751783057) (lf 990910679573102740) (lf 206716307046456)) (node (node (lf 972865490711117960) (lf 126455917625396) (lf 972865490711117960) (lf 972865490711117960)) (lf 106115557073053) (lf 121510330736797) (lf 3211529)) (node (node (lf 18143888220177) (lf 139651399532616) (lf 18143888220177) (lf 18143888220177)) (lf 125907840311429) (lf 131407277777095) (lf 3375445))) (node (node (node (lf 110511187370117) (lf 98966247473176) (lf 110511187370117) (lf 110511187370117)) (lf 1053944579064430754) (lf 16040730831) (lf 140203773452495)) (node (node (lf 117108257235077) (lf 13423108168) (lf 117108257235077) (lf 117108257235077)) (lf 1387141674337476644) (lf 123709622509769) (lf 141304358887615)) (node (node (lf 1286173) (lf 1925174) (lf 1286173) (lf 1286173)) (lf 69823350956079) (lf 105785658223678075989245982) (lf 3522845)) (node (node (lf 123705863954585) (lf 131955757547606) (lf 123705863954585) (lf 123705863954585)) (lf 127008023044231) (lf 62129454227529) (lf 3490145))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x73c520c3790741 0x291618c892c9487 0x291e3b5882b0ff5 0x39429c813d0b56) (w 0x1d4c41d86ec9493 0x1764526c8071497 0x293e31f83cf0bfe 0x29461c5838f04fd)) (q (w 0x138a529c8391009 0x39418044e38aee 0x295e2cc84ec94ab 0x1d9c52cc8450f55) (w 0x297641c883694b7 0x29863768a5f8ff2 0x1e141194a638b56 0x2996000873f0e82))) (q (q (w 0x5da533c11b0279 0x5f2064c1870192 0x5f60cb819f065a 0x210a534c12509dd) (w 0x48c00a4a6b908a 0xfc42794a6d823e 0x297440c4a6f8b0e 0x29ce34986ed14e3)) (q (w 0x138a53ac0dd0601 0x1b0451d44e3822e 0xe3413f4a778d76 0x7f40ae4a798712) (w 0x2384102899e94f7 0x20ac3bd4a7d941e 0x20e43dc4a7f8f46 0x1c6c38789a09503)))) (q (q (q (w 0x28fc39389a29507 0x20d43e84a859506 0x24dc287893a950f 0x210c42287f69513) (w 0x1c842df48438b5e 0x81610285911517 0x1e4a546c82b0f45 0x1fe42d64a8f906a)) (q (w 0x16742774a918ea2 0x1d5c3ff85ae9527 0xfdc02c4a958f7e 0x2a661c88708952f) (w 0x1c544cf4a9b8b3a 0x2a765428a3b147a 0x1b9a54fc6750e0d 0x20e43f04aa18c56))) (q (q (w 0x16c2552c7f91547 0x1f843a88aa78ff2 0x61453f83049553 0x2ab61fa85e89557) (w 0x1efc557c8010ffd 0x2ace54087a09563 0x2abc2d64ab5873a 0x2a4654887e0956f)) (q (w 0x1f8a55cc3f509e1 0x162c2774abb9056 0x2afe1fb84f2957b 0x22b2560c25100b1) (w 0x2b0e0ae8a7b03e6 0x2b0c46782091141 0x29643db4ac382ba 0x2b1e31286e6958b))))) (q (q (q (q (w 0x27ca564c2e304fd 0x27ae48189eb14a2 0x702565c3d509bd 0xdbc1d24acd83e6) (w 0x277438789de959f 0x24dc080892a95a3 0x2b4e35a89668203 0x1d5c3be4ad58d76)) (q (w 0x2b5e35f89ee8efb 0xbbc3554ad98d6a 0x1b0435f895695b7 0x1e643fa87d695bb) (w 0x24aa56fc26f086e 0xbbc1dc4ae18d76 0x2b961fb801495c7 0x2b9e0fe8391077d))) (q (q (w 0x1e6e137874f0f35 0x2322534c59d14d1 0x11542174ae983e6 0x20e43d04aeb885a) (w 0x24844e2801495db 0x158c32986f6938b 0x2bc640087a695df 0x13641818af38fce)) (q (w 0x280257bc31115eb 0x274257cc5070a3a 0x2bee57c89db0a12 0x2bf6404881f0fc9) (w 0xf542af80f509bd 0x1d443f084d895ff 0x2c0e55983a69603 0x1f9a582caa909b9)))) (q (q (q (w 0x85c4a74b079002 0xf2c5724b0992b6 0x27d410b899095cb 0x2c3617782649617) (w 0x2c3e113822904c1 0x2c463dd882b1051 0x16ea589c58b09e5 0x1e641374b158ab2)) (q (w 0x2c5e12882628f33 0x1cd43584b198c32 0x149c22e84469637 0x2c762e185c50906) (w 0x5258fc1730a59 0x57a590c1270242 0x52591c20901f2 0x484468c8c711a2))) (q (q (w 0x235a592c125024e 0x2c9448389af14da 0x2c9e2a08184964b 0x18a4132829b0d55) (w 0x18a417782629653 0x2b1656283a09657 0xc04546ca8d1075 0xd2c597c6f1165b)) (q (w 0x20ea598c0dd0a82 0x2a343784b339056 0x1bd259bc307166b 0x15043784b398c7e) (w 0x2cf62af8aca9677 0xe9a59fcab30601 0x5725a0c2c70396 0x1edc1d04b43810a)))))) (q (q (q (q (q (w 0x27b25a2c1cb0eb6 0x263c4f287310c7e 0x2d1e37886ef0a72 0x2d2607b80ed0029) (w 0x2d2e4c7871b13e5 0xe84540ca81106d 0x2d3e07b815e969b 0xd2c2a08b3505fd)) (q (w 0x2d4e36a889e96a3 0x22025aac6d3113d 0x33c5964b578db6 0x77443b4b598de2) (w 0x2d765ab888c96b7 0x1fec5afc82b0f91 0x2d8e2d7841116c3 0x1d445b2c8370de1))) (q (q (w 0x2da652f86f096cf 0x20dc3774b6b8b62 0x20142e84b6d8ea2 0x102c3e388058ea2) (w 0x1f8441c87c696df 0x13545b9c40b16e3 0x2dde55284d496eb 0x2de60b785530a59)) (q (w 0x2dee44f86d51101 0xd9c13f4b7d8e1e 0x1d3c3a64b7f86ae 0x226438b8b528e9b) (w 0x2d4e44885ff0e9f 0x2e063a887e109a9 0x2d4e44086b716a5 0x1adc44883cf16e9)))) (q (q (q (w 0x227429c83eb16a6 0x127c3a74b539116 0x2df435c888116a6 0x22241fa8b5c8e9f) (w 0x3a426b474f8e9e 0x297c2d84b538a76 0x1d4c3f184d496bb 0x1bc45bec83b16eb)) (q (w 0x2e1636d888c9707 0x22345c3c4e50dcd 0x2dec38288810db6 0x1d3e2f085e30e9e) (w 0x25345bdc6db12b1 0x25345c38b7a9713 0x26325bdc5e10d76 0x2e1a5c5c995079e))) (q (q (w 0xe4446b4b878bc2 0x1b6c1a081151322 0xdbc1898a55061e 0x1e9c3ef875b0f56) (w 0x16aa3abc7e70eae 0x23341c8896b03de 0x1fe43ab897509c6 0x1f843ad87510fd6)) (q (w 0xfac26b85390fbe 0x2e1c072856f0a72 0x2642271c24916f6 0x1b6c4b547578db6) (w 0x25e431f89808eb7 0x178c27187068fbf 0x2d3437844e38e9e 0x2ace55983a08fd7))))) (q (q (q (q (w 0x39426b4b4d8602 0x2dee41d87530fc6 0x25325c3c49f0b61 0x138c3824b8d8db6) (w 0x2da42d544e38bc6 0x2e4635c89e0971f 0x2e4e37384e50e09 0x1b6c4b94b959722)) (q (w 0x2e545ccc6b9172f 0x138e27185e30bc2 0xe9c5caca810ddd 0x1b544c04b9b8682) (w 0x2e7e36a892c973b 0x261a5d0c8010f99 0x25ca5d1c6d30db6 0x1d643b84ba58daa))) (q (q (w 0x1ae45d289f28ee3 0x29e25d3c4e3174b 0x7dc1e083bf06be 0x2eae25285ae9753) (w 0x1f7a5d6c3f512e1 0x1bb431e8baf95b6 0x135c3f187531076 0x394189831d12d6)) (q (w 0x1b544b44bb18a72 0x2ec45dac94d1767 0x178c2f086bb0d6e 0x2ede1e784d49763) (w 0x22a25dcc6d51299 0x123c2d84bbb81be 0x2efe55d883a977b 0x2f0e3768bc189ba)))) (q (q (q (w 0x2f163a9883b0de1 0x2f1e1a08b3514a9 0x2c1c26b4bc99346 0x2f363788bcb907e) (w 0x2f3e07285390682 0x1d163a387450001 0x18f436a8baf12d5 0x17845e78b7b0dda)) (q (w 0x28e23a3c5390bc6 0x2b6e31e863f15b6 0x14e45bdcb7b0dd9 0x178c50e8adb175f) (w 0x178435d8bb50e8e 0x1adc3a38bc90d6e 0x14e45d886bb176a 0x1d3c271894b0e8f))) (q (q (w 0x123c3544adb974e 0x18fc2e589450816 0x1f1c41d86ed0c7a 0x1f843f187510ea6) (w 0x1adc49e83cf09ba 0x21540f685b09763 0x1aac35482f3091e 0x1bb41a0863d125e)) (q (w 0x1d4c3fc883b0de2 0x25143f087e30ea2 0x14e41e78a4f09ba 0x1adc49e46a981ca) (w 0xfd449a8bb10d52 0x39456d86d31272 0x14e42f185e107d6 0x1d3c2718ba70e8e))))))) (q (q (q (q (q (q (w 0x1ac422c86608d53 0x5b40e14adb8d56 0x2e9c3a38ae09763 0x138e354874f09c6) (w 0x2762354c6d312b1 0x28123a3c9d50c7e 0xf3c4ae4ba78db6 0xd045974bc992aa)) (q (w 0x25e41e7897097a3 0x2f5616383a497a7 0x2f5e072831d17a1 0x2ee23d7c7590f5d) (w 0x1d3c35d853917ae 0x18fc398896297b3 0x66a5edc95d129e 0xc4c1814bdd82da))) (q (q (w 0x1d643d44bdf81ca 0x1f8c3ef8a4a97c3 0x2f8e4b584d70e62 0x2f8a5bdc63f16f5) (w 0x2f9629c80e50daa 0x127c3a887c70815 0x1bb44b188370bfe 0x253c5ed8bc90e62)) (q (w 0x2f944aa895d17b7 0x14e41fa83eb0d6e 0x14e45ed895497cb 0x138c5f2874e97b7) (w 0x2d842d84bd997b2 0x2f9e38b89a297cb 0x1f863a887e109ad 0x2fae2d88be98ff2)))) (q (q (q (w 0x127c1e78b7309b9 0x277c51c8a1d0bfe 0x2fb624f840a96e7 0x1d543e5898d0bfe) (w 0x2e2c4ce84dd0fca 0x2dce5b9871b132a 0x2dce5b9873117cd 0xbdc0728bd717b2)) (q (w 0x14e41fa874f07d6 0x9ba5f3c6b709c6 0x127c5f547958f2a 0x292e52587e297d7) (w 0x14e45e5cbcb0dd9 0x50a5f8c63f17df 0x1f4c21b4bf38396 0x2fd61a7827e8fa7))) (q (q (w 0x102c3768a5d0f8d 0x17fc24f863f079e 0x14e445c88bd1162 0x2fe636a897897ef) (w 0xd561b2835504fd 0x1bd25ecc6bb17b1 0x207c40e4bfb9502 0x1a745fec7fd103b)) (q (w 0x2d842054bff8b62 0xf3c600c5ff0b62 0x127c6004c03893e 0x1c5c4a7896303de) (w 0x25a44ae8bc90e36 0x2f9c5ec86bb12aa 0xfac27185390d6e 0x102a5ecc3f50e9e))))) (q (q (q (q (w 0x28725f3c3cf0bfe 0x28da600ca1b0e1e 0x28e2602c70f0e2e 0x30166028a3f0e46) (w 0x30046028c0315a1 0x28fa603ca8503de 0x302e5c98c098d6a 0x1f1a603c3eb180e)) (q (w 0x5bc2964c0d9602 0x17846054c0f8b2e 0x16c0a14c0b8bc6 0x6e406780b71823) (w 0x7d4049819b033e 0xb1c169833310e2 0xe4c1d283a104fe 0x1eec114836f0572))) (q (q (w 0x1d543b687c90ea6 0x13620dcca310f96 0x6e43864a31879e 0x15bc18b811511c6) (w 0x1f243a987fb0b5e 0x6e624f81ef17ce 0x6e409e80e515a9 0x28fc4608985062e)) (q (w 0x1f2c3aa876d0bc6 0x301424f81ef17ce 0x2b4435a83eb150a 0x14bc29d8c0b1802) (w 0xfd42f185e1180e 0x20e43b441b98d6e 0x37c45847538f42 0x1a743ac88228eab)))) (q (q (q (w 0xc5c4a647598f82 0xc4c4a74ad1863a 0xc0a600cad112d6 0x207c3e54c0781ca) (w 0x2eea605c76d0f97 0x302c0a14bbb81ca 0x127c25288609827 0x305e047819e982b)) (q (w 0x215260cc7bb0749 0x291c2d84c1b80ca 0x136260fc143183b 0x2a8c3b44c21879a) (w 0x2612c4d91847 0x261239fc7410e7e 0x6e60dc87418daa 0x6e2613c16b0385))) (q (q (w 0x6e63a78bd90d6a 0x280c5ecc6db1309 0x27fa615c1b91853 0x2f5c4c8873116f6) (w 0x1aec29c895913ee 0x1c6c4c34c2d8d6e 0x30be36d86d312d6 0x30b45c6853917ae)) (q (w 0x2d9c3dc4c2d8d76 0x135c611813c9863 0x135a61ac10d1867 0x88c6034c379846) (w 0x30e636a8a04980f 0x138c0dc8c2d0e9d 0x2f143f141b99856 0x30ae3698974978b)))))) (q (q (q (q (q (w 0x1eec3b5c82b0ed5 0xe9461dc13d185b 0x30fe36d892c987b 0x310652a836f1565) (w 0x22aa0dcc6b50371 0x45c4664c438a76 0x311e36d8980988b 0x30aa624c6d513e5)) (q (w 0x1e841804c4b8daa 0x30fc49c47a18ea2 0x313e36d8938989b 0x1faa628c6d51295) (w 0x127c5b54c5386f6 0x315e070814298ab 0x31225cbc1b9172d 0xd043774c598e2e))) (q (q (w 0x9bc54787f298b7 0xdc429184770afe 0x16bc2d8869306f2 0x1ee43fc88190742) (w 0xb4416588370ea2 0x7bc1a08b9b0dde 0xc4c4f489011696 0x17fc36a8c5913da)) (q (w 0x127c35b89e50c7e 0x273c4b98c5913da 0x138c5cb89e107ea 0x6e43a789f112ae) (w 0x6620dcc6bb0d6a 0x24c05e44e382d6 0x1d463dc83a08e9f 0xc02547c63f1279)))) (q (q (q (w 0x4f4578c76f15e2 0x316636d8a02972f 0x4f262ecc0b0281 0xf8426f4c5f81a6) (w 0x31861c9870c87c3 0x1e9c1804c6384fe 0x6e635c81b898cb 0x2dc05f80950991)) (q (w 0x2ac42d84c67840e 0x31ae35a894898d3 0x1322636c0770171 0x31be05f80b708b6) (w 0x14ec638caa916a5 0x31d635a8c2898e7 0x31d463bc5090dcd 0x57a63ac1b90bc2))) (q (q (w 0x1ad43a04c798396 0xe8417e85d48e83 0x200460687bb1016 0x1f341bc81dd1056) (w 0x127c5f388e30f92 0x301453483110bfe 0xf3c3a08a3f150a 0x6e41f583f513ba)) (q (w 0x1ae44f886b71436 0x1b8456a86b5130a 0x1ad44c28c5918ea 0x2d240f981588f9b) (w 0xd2c0748b2e981b 0x31d636d8c3898b3 0x312263dc6db13c1 0x1b545b94c498d72))))) (q (q (q (q (w 0xe643988bf701d2 0x303429c86b707d6 0x8a41e580570dc2 0x3a45e08b4698fb) (w 0x1adc5c588ad0696 0x230a5a3c5390d72 0x2d1c18886d518b2 0x1b84606853918fa)) (q (w 0x49411483cb00ae 0x20c4a54b479892 0x8240ed815f10e6 0x3a451c8bf71806) (w 0x268c5b98731019e 0x1adc50e88e513be 0xfac36a85390dc2 0xde40ee87509783))) (q (q (w 0x1b5441b88e51072 0x2f041a083110de2 0xfd46248539168e 0x1d463e681b918ea) (w 0x2d1e1a081dd171d 0x169c4ba849f1759 0x20dc41c87f90da6 0x1cc43ef89810dda)) (q (w 0x14e42be8b4712d6 0x5640928c2a906f 0x25ac5f181fd019e 0x25cc29c86e10d6e) (w 0x3a426e4bc18d72 0x2f4c60687e31156 0x20ec1fa81251056 0xd0436986f112ea)))) (q (q (q (w 0x14e441b88cd1782 0x8a43a88973130e 0x1f340dc80570796 0x1d4637086b90d6e) (w 0xbfa41bc0cf09ad 0x18fc3764bc19566 0x2fde61c897497c7 0x30e632383490ddd)) (q (w 0x1c6c3ad8577168d 0x2d1e3e685390ea2 0x21421883cd1705 0x129457d89d110ca) (w 0x31262d8848f093e 0x7745b288390ff2 0x2d1c4ff89910682 0x1c5c0dc85e10dba))) (q (q (w 0x1f3429c87510e36 0x10dc54387f2968f 0x1b74624457f8afe 0x2140af47f38a72) (w 0x72c36e8afb13a2 0x31b2543c1f110ca 0x1adc4fb4c49811e 0x2d24543849f17ce)) (q (w 0x1fe43f981e9116a 0xd045b288390f8e 0xfac11489ff1322 0x1fce29c80570796) (w 0xa4441cc32d06d1 0x2a1e05e819f032e 0x2ce05986e102bd 0x2d96114827904a5)))))))) (q (q (q (q (q (q (q (w 0xda40cc816b1191 0x2cc05f808316ca 0x312400a8a870126 0xbdc37482291692) (w 0x20c45340b38e36 0xacc1498c62950f 0x228454380bf0172 0x72c11480b30527)) (q (w 0x1b6c42c4a8783d2 0x121c2b28a8716cb 0x10e4220848308f6 0xf2c20384010886) (w 0x134437485a300ae 0x7c438b871b0fe6 0x1474044815e950f 0x21845a4885518c7))) (q (q (w 0x15c1e58229109a 0x7c40f481cb0372 0x22845a4819898db 0x1c342cb85270a56) (w 0xda405f84b9088e 0x9ec15982bb0572 0x214114827104f2 0x2d24631825284f7)) (q (w 0x14ae02b83cb0452 0x22e25a4c51d02bd 0x20ec37a863f0d6e 0x33c26b87e31056) (w 0x21413d852b1692 0x178c02b83cb07e6 0x14e417b86e90372 0x5ac0e04b498f9a)))) (q (q (q (w 0x121c624801514da 0x22c4536c48308f6 0x31b45a4840111a6 0x15c1e58229150e) (w 0x1d4438d8b470bc6 0x1f341a085e10372 0x29b2543c1e90396 0x9ec2954a6d8796)) (q (w 0x237c4368a6d0802 0x7a40f88a87117a 0x15c1e582290396 0x1f3437481b90bc6) (w 0x1d4438d871705ee 0x14ac45e4a6d968e 0x15c1e58b4904f6 0x1f3437481b90bc6))) (q (q (w 0x2d4a13dc3f305ee 0x1f3429c827b178a 0x14ae35b88da84f7 0x20ac41d86f50c7e) (w 0x237c4508b530fc6 0x6e413d81fb040e 0x31ca13dc7cd0a72 0x237c46988a1093e)) (q (w 0x2512543c1fb040e 0x25c405c849f0106 0x31940c283110116 0x1f9c41588010ef6) (w 0x2d4c0748c730fc6 0x2ca3bdc3410a72 0x121c23d80570796 0x1594543877b0526))))) (q (q (q (q (w 0x1104241847b090e 0x9ec20084430872 0x178c02b83cb0452 0x2d1c26886e90b46) (w 0x6e43a887170e36 0x2ce53687cd0682 0x9ee400883f0de1 0x1ffc2d884a516c9)) (q (w 0x2cc623827b0a72 0x1fcc29c834114da 0x1f343a887170e36 0x1fca059c5e10372) (w 0x17840dc87cd0eb6 0x1d4438b871b0166 0x2cc5c88b990167 0x25cc1888a408167))) (q (q (w 0x16bc3ff88010f7e 0x15bc2ce88d503ba 0xc3c0ee8ac484f7 0x13bc534810d11aa) (w 0x924188870d06de 0x9ec4b983410a12 0x1c5c4f689cf093e 0x774601427b8682)) (q (w 0x23344b889790527 0x14e428486b714d2 0x2d140af44439302 0xc3c129807d0f56) (w 0xdbc15c810d1642 0x2cbc067870d09de 0x8a412484430622 0x110e29c83410a12)))) (q (q (q (w 0x774469849f11bd 0x16745b485a70b56 0xfac29c84430ade 0xd0438b80570796) (w 0x1be413d8b4a8ef7 0x33c03e8c7884f7 0x26545b98b211806 0xae412986b709de)) (q (w 0x110c4ce898d0e1a 0x1c6c38b86f90452 0x2652221c5390a12 0x20ac3e48be70d6e) (w 0x263424f85a70ff6 0x110c3bd856f133a 0xfd435c827b0a72 0x1d4438b871b0166))) (q (q (w 0x178c02b83cb07d6 0x232a059c7cd0372 0x1adc534895d0526 0x1c6c4b1894f0a12) (w 0x14e435d89550e2e 0xd140f48b8e84f7 0x13bc606856f1152 0x2ddc2d54293824a)) (q (w 0xa4c465857d03ba 0xf2c11486b71792 0x1aec4b4853900ae 0x2f6c4ae42938a12) (w 0xfac13d82930d6e 0x1ae44ab427b8d76 0xfd435d827b0527 0x2e2405987cd0372)))))) (q (q (q (q (q (w 0xd645fa40b38166 0x110e5d18bf684f7 0x110a059c6bb0165 0x147420084830e0a) (w 0x15c1e586e70a12 0x2cc0dc85e30bc2 0x6e628d86e68167 0x27d2221c5171275)) (q (w 0x2cb437747518db6 0x1dee31f80e50682 0x27d43d5c6db12ed 0x1c1424184010a2e) (w 0x15c1e586e71726 0x1f3605985e30bc2 0x261c3738501174d 0x178405987cd1426))) (q (q (w 0x1f362c585bc8bc3 0x1e8c415883b0ddd 0x27cc31f8a550fc7 0x28e435b86b9143a) (w 0x1ccc4d183410e5e 0x2cc5098725147e 0xd043f147e78bc2 0x1f45908ba68fc7)) (q (w 0x230c105815f02b2 0x1f8c18080cf01d2 0x27cc31f894b130e 0x146c35b86b9143a) (w 0x8a41a087e7113e 0x28fc39989a30796 0x284c3978a390e4a 0x25a23f3c5e10166)))) (q (q (q (w 0x261a3f3c7e70d76 0x1f9c35d89690622 0x2cc50987331346 0x2df437a47e78bc2) (w 0x7841d347f3879e 0x151462c47fb868a 0x290652584d48fff 0x29b631f8a4b879e)) (q (w 0x151431f83cf1785 0x18fc3774a8781be 0x20ac40385d0958b 0x1bbc5a2c83b1643) (w 0x274c2ff83cf168f 0x2d261a0863f07ea 0x318a5b2c1cb0741 0x2ccc37a4b7383e6))) (q (q (w 0x2d243a847a38f46 0x281c35c89e312ee 0x256c38b8a0d0d6e 0x284438d89930d76) (w 0x17843f3870f0e32 0x1ea418145e18166 0x15145e647a98f86 0x2d261a580e90fcf)) (q (w 0x2df635884590d55 0x9ea15dc2bb0155 0x2e4e1df83bb05be 0x29425ccc54509ad) (w 0x2f0e1dd83c105d2 0x2fa5e2c4a30821 0x59456f4bdb8146 0x1304317416382c6))))) (q (q (q (q (w 0x2fd627f8429085a 0x104a09dcc230275 0x2dc42094c038f8e 0x2cce599880696e3) (w 0x13b2606c5d90dde 0x16042764c498b0e 0xd441af827e98b3 0x31ce2c8870898db)) (q (w 0xf023f3c0df0fcd 0x15ac2dd4c758422 0x31f6242868898f3 0xefa63fc82b1035) (w 0xd2c1824c8185c2 0x2efc3794c8381d2 0x201e4158806990b 0x170a415cafd0ba1))) (q (q (w 0x161c2e14c878b16 0x156c2e24c89895e 0x153c2df4c8b8976 0x1fc5a74c8d8b02) (w 0xf3c31f8c0c991f 0x202640f8808981b 0x207e0ae802702b1 0x1cbc648c60f0dcd)) (q (w 0x1f2663f87c89927 0xeec1e082e914f1 0x325e14a83c0992b 0x13ba64cc16d0661) (w 0xa41854c9b89ee 0x2e6445f4c9d804e 0x17a264fc0cf01f2 0x29c434e4ca18096)))) (q (q (q (w 0xecc5ed4a718dda 0x329625184129947 0x29441df82b70e0d 0x32a622c85c4994f) (w 0x32ae30d84c10d61 0x71a3a6c74d0001 0x28405f4cad8146 0x32c62a286f0995f)) (q (w 0x20a2659c5450de9 0x1624277482998fe 0x14001812e98ff 0x32d6331870c825f) (w 0x1a723e0c7c30f81 0x131c0604cb78946 0x4ee09d84dc9973 0x32ee1b0835304fd))) (q (q (w 0xdb265ec0e91731 0xe8a1b6c27104f2 0x1e0a65fc63f17f6 0x177c38247838f86) (w 0x330e28b8ac69983 0x33164c283451155 0x331e51283451175 0xf02664c36f0e11)) (q (w 0x1c22665c35905d6 0x286a666c27f0726 0x1c22667c9dd079e 0x13c15d4cd1871e) (w 0xaee1e58404809f 0x1a12202c63b0d0d 0xf2c20146858c76 0x10061e584008807))))))) (q (q (q (q (q (q (w 0xfa21f1c3c907c5 0xf241f243e98792 0xf9e1e483e687cb 0x94a343c4ff14dd) (w 0x8a412a42538452 0x1a2631d868884ab 0x197a32ec6390cb9 0x18e432d465f8c72)) (q (w 0x18e631c86608cb7 0x91a122c2270489 0x18ec63e4247844e 0x29be3978cc28cc3) (w 0x92a326c6350c99 0xf1c1f7424b844a 0x8c6111823087df 0x19c2339c6370ce5))) (q (q (w 0x88c11946718c6e 0x31f61898a548467 0x2ca258cc0751631 0xf2458e4b2985ce) (w 0x32561008c94963b 0x2992606c5ff1819 0x1d2c0004a658446 0x1d0e3a180008e97)) (q (w 0x9ba000c7490001 0x1e4c13747498f22 0x9be3cb826e8f23 0x10da3c9c7cf086d) (w 0x1f5421b47978fa2 0x1f463eb84368f9f 0x1e0221bc7d9086d 0x20043b74781908a)))) (q (q (q (w 0x1dfe3e1877e8edf 0x1e4a3a4c8330e91 0x20d43a147939066 0x1e4641a87908e87) (w 0x1e1a3cbc8350f2d 0x20540004787904a 0x9be40a826e8003 0x1dda3e1c8150f9d)) (q (w 0x1fd43a547778fea 0x1f3e3fa87d08e97 0x1de23c5c7b50f15 0x1ed43b047798f6a) (w 0x1d8e3da87628ec3 0x5221fc43f0029 0x23dc00a43c98792 0x1f464de80148f6b))) (q (q (w 0x521e1c3c30029 0x10ec00a43cb8796 0x111622280148877 0x523eac9330029) (w 0x269c00a47d7936e 0x1fd64d580148fb3 0x52400c98b0029 0x273400a48159392)) (q (w 0x20ce4e08014904b 0x5241ac9af0029 0x26ec00a484592de 0x221e443801491ef) (w 0x52499c9b30029 0x217c00a495392a6 0x56457801490bf 0x111a009c013088d))))) (q (q (q (q (w 0x2422348af91f6 0x3e00784468013 0x1ed2223c919115d 0x245c3e847b58442) (w 0xf0e47c83c28fa3 0x1f5a3eac8e90fa9 0x23fc3ec47d7921e 0x1fd648187f48fb3)) (q (w 0x2052400c8f51001 0x24a44124815924a 0x20ce48e8832904b 0x211241ac9071069) (w 0x244c47b484591e2 0x221e43d8886915f 0x254a47bc90b1265 0x214c42f48f991da))) (q (q (w 0x56452801490a7 0x217e19f83411181 0x2400780131389 0xa3c12348a5945a) (w 0x94430c8b1904c2 0x245e58883a091f7 0x2466169863f196d 0x24ce2608629085d)) (q (w 0x1c1438482c1072d 0x28741e789de92a7 0xe041bc898692df 0x25e42fe89809317) (w 0x277c3008a1c934f 0x17f430189d49357 0x25e43008970935f 0x27942fe89ec9367)))) (q (q (q (w 0x17cc2fe8a20936f 0xd041a288a89377 0x270625785ba937b 0x297456249c98b1a) (w 0x2c661c783be939b 0x2e1a65bcb0305fd 0xafc05b4cc383de 0x294c2e94cd3856a)) (q (w 0x335e06f84dc99ab 0x104a66cc49f0825 0x308c26e4c139826 0x37c66dc1431847) (w 0x2f942094cdd8a76 0xba416f827e97cb 0x3386088874499bf 0x338e24a849b086d))) (q (q (w 0x2de2672c5730b55 0x1dc44114b798b2a 0x5ac09480cc99cf 0x337c4374ce981e6) (w 0x135a675c921145a 0x1d92676c53b01be 0x193208ec11d0002 0x1352326c7cf1022)) (q (w 0x15c42d547658a62 0xe4446648118a62 0x14c46724cef930e 0x354087813c99e3) (w 0x2fa65f485aa99e7 0x30ca67ac5931149 0x1c5454d4cf7822a 0x276230809c99f3)))))) (q (q (q (q (q (w 0x33ee42d81f51159 0x104a67ec3f114ad 0x16544524cff8f92 0x1b445114d018b36) (w 0x2002682c3f51a07 0x341e004800f0026 0x28cc004800f1049 0x23c03d80c09a13)) (q (w 0x343638a87089a17 0x2da657c06f195d 0x34460508d0f8126 0x2432689c49b0b61) (w 0x338268ac2230ba6 0x7dc4274ce18232 0x4ac55f4d17841a 0x346e29c85b09a33))) (q (q (w 0x34764f88ac513c9 0xf9a68fc63f19a9 0x13ca690c461005e 0x4ac4e24d238b36) (w 0xf1426a4d258252 0x129c3c987da9a4f 0x34a61fa84ec8fb7 0x1c12695c4f909dd)) (q (w 0x1c443844d2d8e22 0xa9c152830e9a5f 0x34c631a86ec854b 0x1bc2699c2850de9) (w 0x19243764d35866e 0x233c2ce89a29a6f 0x34ee07181429a73 0x238a69ec7711061)))) (q (q (q (w 0x1ac269fca3f0b3a 0x3442a44d418cea 0x1f0c3a287f101aa 0xaa40d647f18fa6) (w 0x34f436f42a9854e 0x351633a870a9a87 0x18446a3c3f50bc9 0x16744664d498cea)) (q (w 0x192c14286ee9a97 0x192e6a58986850b 0x176201ac0350791 0xdcc1d04d4b8dd6) (w 0x12842094d4d866e 0x354606a84d69a9f 0x1cf2699c2891a65 0x354e384870d0cea))) (q (q (w 0xd26aac4f91571 0x4342794035844e 0x2c4658886de9aaf 0x15c27a4d59874e) (w 0x266e4cd8d069ab7 0x28fc4718d3f1531 0x21cc1798a389a0f 0x357e1be83a49abb)) (q (w 0x23425387630fb9 0x19ec38244a7889e 0x2ec21c80aa8fbb 0x29425980bc8177) (w 0x358e00983ca9ac3 0x179a54cc71f1531 0x3c41a4d658cea 0x27f64fe80130012))))) (q (q (q (q (w 0x19c25b0cb610825 0xe1a6b3c6fb0da2 0xfd427a43878f66 0x35a633a85e48f67) (w 0x229425b83d50851 0x13b42788593008e 0x359a6b5c3f719fa 0x1e5c56f881306ea)) (q (w 0x1dac3dd83a09acf 0x30b661681429adb 0x31726b7c7710281 0x1c226b8c413022a) (w 0x104a6b9c71f14a2 0x1c1a6bac76d0f96 0x35de38f82eb14a2 0x23826bcc4f91a51))) (q (q (w 0xfd42174d7b99ee 0x12dc4524d7d8c22 0x15045c74d7f8956 0x360e33a87049b03) (w 0xe543844d858e2e 0x15041a287ea9b0f 0x362e5ca83a09b13 0x15c62bc85710f9d)) (q (w 0x342252dca5b061d 0x2352684ca330026 0x234a6c6c9f30b3a 0x1c226c7c9df0b3a) (w 0x18fc34e4d918e1e 0x365623d84c89b27 0x9fa6cbc5390b55 0xf026ccc2eb05c2)))) (q (q (q (w 0xfac27a4d9b841a 0x12945384d9d821a 0x50c52385ae9b3f 0x368e29c89849b43) (w 0x169a6d2c3ff09e1 0x14e45c04b6196c2 0x36a61ad830a9b4f 0x358a179c2f30781)) (q (w 0x20ca6b1c3f107ee 0x36ae5148013001e 0xe9a6d6c3d70861 0x36be1a1864717f6) (w 0x36c61f8859b09d9 0x36ce57583e90859 0x17a42f282bd04a5 0x30663b58c1884a7))) (q (q (w 0xae217802b084d 0x2ffa6dac3e9084d 0xb042024db78a72 0x36ee38487051b73) (w 0x10a26decaaf0b55 0x19f43834dbf808e 0x2f605180bc9b83 0x235a6e1c0a1016d)) (q (w 0x14e45274dc5822a 0x353e0328d4e9b8f 0x124420584730b5d 0x357e1648d5e9b93) (w 0x34ea69bca5d1a6d 0xb3c1d34d3b80c2 0x37362bd85ae9b97 0x13b26e7c7690279))))))))) (q (q (q (q (q (q (q (q (w 0xa341184dd18b26 0x4541bc830e9ba7 0xf4c07184dc9bab 0x17942f085e69baf) (w 0x12142014dd98df2 0x159a6eec5df1bb7 0x20ba2b3c56d087a 0x1cc4373456d955e)) (q (w 0x14445634ddf8c4a 0x7b425085ae958f 0x378e25485c29bc3 0x252a6f2c6d1127d) (w 0xc445704de78da2 0x1b644964de9925a 0x37b624182ba9bd7 0x18546f5cdeb127d))) (q (q (w 0x37be39985190dce 0x57c0ae812f0215 0x37a46f7892e825f 0x37be364894a9bd3) (w 0x37c603f80fd02bd 0x251c6f9c6cf1259 0x24e26f4cde91beb 0x48c3ea4df78d9a)) (q (w 0x2b844a34df9823e 0x24b4522831115c3 0x37ee6f3893e948b 0x37f610b8a45125d) (w 0x24ac18a86b5128d 0x2e0a6ffc92d0d82 0x1ae44a34e01879e 0x128c67f89189c07)))) (q (q (q (w 0x381636b893e99ff 0x381e1e7882b09b1 0x202c704cb0709b5 0x33c7034e0b8ba2) (w 0x37f4319851b02be 0x37fc4a489450c7e 0x18ce6f48935127a 0x37fe28d87330dcd)) (q (w 0x291449786331bea 0x24b418a8e028c67 0x2a240af81011c0f 0x37f42d18633126e) (w 0x18ce35b8df48203 0x37fc4a341018202 0x251408085ef0c06 0x29144978de9126a))) (q (q (w 0x2a2633a8d768203 0x24b46ff8315128d 0x9ec4958d770d46 0x37f46cc838b0776) (w 0x291449782e10e6a 0x1c12706c94311d2 0x16242768e0f9bba 0x31c085812f0006)) (q (w 0x37fc35c815f02ba 0x24ac18a89470a36 0xe3c13d8c6d125a 0x383457383bf0782) (w 0x37f46f488e91286 0x291449781010e6a 0x384636b8938825f 0x324c6f24e13824a))))) (q (q (q (q (w 0x4bc4a581011bea 0x4be32486f28203 0x146c2818df7128d 0xc5449541018202) (w 0x37d61e7840e8c93 0x2af26fbc04b0805 0x133270ac503024a 0x100c3ea8c9300ee)) (q (w 0x15422b847b0242 0x16fc27685c309de 0x19244964e178a06 0x386631e85da8c93) (w 0x1aca650c0491941 0x9ec32446518ca2 0x250c1df83c1071e 0x3a4453464991d2))) (q (q (w 0x387623d84ec9c37 0x192470680b5099a 0x170c2df894708ae 0x24e428185891c2e) (w 0x2e7c4a58721187e 0x29144978dfd1bd2 0x2f8418240b58202 0x16b2324c22b0203)) (q (w 0xd045624a4594be 0x37a65a286f494bf 0x2e3a6fec3410c7e 0x16ba706c5410696) (w 0x17f44a24e178ada 0x1c543834e1f927a 0x1fe45518b529c43 0x389603b815e9c47)))) (q (q (q (w 0x28c0df4e2781ee 0x38ae38b86e69c53 0x1c1424285df0809 0x1a722efc4ed19a2) (w 0x21541638cd1894a 0x23a44a18bc30782 0xd7c6538c6c9c5b 0x20842528ab6994f)) (q (w 0x18fc2ef856f1c5a 0x2f0c42a85ef0d16 0x36644a2894311d2 0xf041c5885503b6) (w 0x232465383bb1786 0x824474894314d2 0x1ad44a4853918a2 0x1adc49e86e7126e))) (q (q (w 0x329e36c893e956f 0x1d8c0464e2d8c1e 0x16b4252849b19c6 0x5944a585df0ade) (w 0x60c36a822f045a 0x1dfc5578305164e 0x1bd4420883f17c2 0x74471689450c7e)) (q (w 0x24f429c89411262 0xd2c49b80e90d6e 0x23245348c50811b 0x1b9c55b88a7011a) (w 0x3142046c6b51292 0x313404681658e36 0xc4418a892f128e 0x2d449d8e07125a)))))) (q (q (q (q (q (w 0xb4c2528bfe811b 0x13bc2418402816b 0x48c0ae449b89e2 0x1d8e365893e8bbf) (w 0x2ade6658a510775 0x16c4678878b19c5 0x1bb23c5c3d30462 0x1aec4a34b2794ba)) (q (w 0x236046892b1be6 0x57a5ffc6cf128d 0x1bd2628c159008e 0x14245ff4b5d96ba) (w 0x236496808d189a 0x1f52703c3cf1701 0x179a716c0ed01ee 0x1752717c5e50166))) (q (q (w 0x24e2718c7e51012 0x1dc0aa4e339c0a 0x141449a4e3581ee 0x38e624484049c6f) (w 0x24b266bc3cf19ad 0x21f435d892b0626 0xc6c4964e3b811a 0x23443e8e3b128e)) (q (w 0xd4466f8ba8811b 0x18263048e2e9c77 0x2d8271ec6b9126d 0x1e1c3e94b61826a) (w 0x325671d8c949c7f 0xeec38582b718d9 0x38ee5d481f70722 0x2c12720cbbd0855)))) (q (q (q (w 0x29ca5f2cbe5026a 0x1c6c3844e438c7e 0x32960328ca49c8b 0x1372723c4c10d65) (w 0x17c42e94e49879e 0x34ce69983a68ba7 0x13042e14e4b8686 0x135a727c4ff1c9b)) (q (w 0x1ccc2df4e518a46 0x33760f18cdc9ca7 0x394a72acc230279 0x1f45a74e57842e) (w 0x396e0f185b09cb3 0x4f2693c5391a4d 0x7bc09e4e5d81ba 0xc5c1d24e5f862e))) (q (q (w 0x1372731c3791cc3 0x26b2732c0df0a76 0x1f946934e678db6 0x38267048c649cd3) (w 0xc0272bc51b1cad 0x19f43854e6b95e6 0x2eae0ed8baa9cdb 0x39be26084ff0b75)) (q (w 0x39c608283d909bd 0x39ce39484c70b81 0xc2a73ac6cf1385 0x1b3c4b64e77847a) (w 0x39ee27e8a689cf3 0x16f273ec09902f9 0x1c2a73fc5870952 0x2e044134e818b1a))))) (q (q (q (q (w 0x3a1607483009d07 0x562743c3630ded 0x2240ad4e8983fa 0x3a361fa842c9d17) (w 0x194c6dac02b1b69 0x3a3e72384c109fe 0x1c3c748c6d51395 0x3a5625885c29d27)) (q (w 0x120e277848309e1 0x29fe1808a7f0305 0x136a55ec5011579 0x210437844db8a5e) (w 0x3a6631589309d2f 0x56274dc3fb14ad 0x7742d54e9d8412 0x3a860eb85aa9d3f))) (q (q (w 0x3a8e1fa861515d5 0x1702752c7190dcd 0x14047334ea78422 0x3a6674c89a49d53) (w 0x185c4dc86d912d9 0x80c2e149b99262 0x13b402a84ee9d57 0x3abe13a82449d5b)) (q (w 0x3ac61e283c717d9 0xe92759c3fd09e5 0x31f275ac37903ba 0x1c6c4c44eb78682) (w 0x13c24e5c9cb0682 0x13d275cc0530a0a 0x1aec4a84ebb8256 0x3afe02984f09d7b)))) (q (q (q (w 0x1ae435b8ca11b65 0x3b06001861507f2 0x1362761c1f90b7d 0x502762c3c501ca) (w 0x1c5c7484ec780ca 0x3b2e18883009d93 0x13d2766c33f0601 0x32a437b4ecf87fa)) (q (w 0x3b4625a85bc9953 0xde4769c1d50741 0x48407780cc9dab 0x3b662c485ba9daf) (w 0x3aca357c2b50d5d 0x3b6e2c38eb3824e 0x14b232fc2a10cbd 0x39ac26c4edd8b02))) (q (q (w 0x3b862c1852c9dbf 0x3a42771c089085d 0x26e44e14e918e32 0x39e44e186e71cf2) (w 0x3aae2c88eaa9dcb 0x3b9e16984a30d35 0x270c4b68e911dc9 0x189c3734e919cf2)) (q (w 0x25b2774c72f1dcb 0x39e44e18e911d52 0x39e475889b09cf3 0x3a4674c87cb0bde) (w 0x26c274cc6db12d9 0x1b9a754ce79175e 0x3aa444285091d22 0x271c35b89b50c7e))))))) (q (q (q (q (q (q (w 0x254435c89a90d6a 0x1ad44e38e690d76 0x1ae44d48e791362 0xbfa734c96d1cce) (w 0x272c37a4e918682 0x2c1c31f883f0daa 0x14e46938951136a 0x1ae44d486bb0d6e)) (q (w 0x39a473c89b112da 0x94c75c85e8936b 0x1bea4e5c61507ea 0x3a4c4e348439086) (w 0x26d6734896d136a 0x26fc3128ec90dcd 0x271e4b68505136a 0x271e4e38e991359))) (q (q (w 0x26d44df8ec912d9 0x399a4dcc9b90dce 0x26e64b689b90a12 0x349e25f80950181) (w 0xf02733cec51d79 0x72c0f789890e62 0x31f407283330286 0x2f843b8896d0626)) (q (w 0x128442e82f10fd2 0x399c3f287cb081a 0x26e444286b91352 0x271c4d283c7078a) (w 0x26d44df8e791362 0x9921e2cebd1262 0x1aec4a88bdf0456 0x16c032885d05e2)))) (q (q (q (w 0x399c3f48be1078a 0x24c431386b91352 0x271c4d289b9110a 0xf164b689b5137e) (w 0x176a1e3c4ab0d61 0xfcc217485d8456 0x26260f483a0910b 0x13b24d2c5770b55)) (q (w 0x7741d049a98806 0x25b41e28e749363 0x25b62608430878b 0x19824dac07302b9) (w 0xcac37b49b98e36 0x271e044815c937f 0x332733c5890e09 0x18642f44e6982e6))) (q (q (w 0xd041d04e7587ea 0x27dc36b8a149cf3 0x299e0728a669d27 0x2b0264cc3931931) (w 0x1fd2560c3ff0142 0x1a2274cc0ed01ee 0xb645644ea9856e 0x298e29c8a629593)) (q (w 0x3ac60f881dd109d 0x2a6a5adc1ef16b5 0x3ac3a64eb98e42 0xc7c36f4ebd81b2) (w 0x221a764c6031d8b 0x225c004800f0026 0x3b762a68edc912f 0x3bae25484b5001d))))) (q (q (q (q (w 0x36aa776c32b04fd 0x3972514ca290012 0x9c12e4dab839a 0xd2c59d4e5d8062) (w 0xa3614686f49677 0x3bbe161848b0809 0x2bb41a4828d05fd 0x9e41b4428d94ba)) (q (w 0x88c748427984e2 0x3bc62848a689d23 0x3bce28486d31209 0x1ed63da807d11cd) (w 0x23aa77ac6d511dd 0x3bd44934ef78d76 0x3a4277cc71b1deb 0x2ace47583411566))) (q (q (w 0x23cc0ee83810d76 0x23ac5a888a29df7 0x88c0ac86bb03e6 0x2d467798efb118a) (w 0xb4c428808311cd 0x2d4435a89229de7 0x239a5a8c0cf1df2 0x2c0c7484efb8c42)) (q (w 0x72c35d88eb0682 0x3bcc49180cf02b2 0x246c77c88f30dc2 0x2d44493870f0e2e) (w 0x23ac73b88e68dc3 0x2f841d38e910666 0x293c401890d0f82 0x72c24f85390b62)))) (q (q (q (w 0x14540aa88fd1202 0x3be447982230a3a 0x8f44864b0382b6 0x14e40748a4f11d6) (w 0x99447e89011146 0x1b9428e8515040e 0x2144473815b02aa 0x1b8458182c705a6)) (q (w 0x1c5c387891b1246 0x23cc1118b51124e 0x243211ec0cf1df2 0x1c6477a46e18d6e) (w 0x23ba11ec23d1212 0x4843da46e58db6 0x1ed602386e5120a 0x49447786db1209))) (q (q (w 0x81c1698850949f 0xcfc39188a31236 0x3a441d283a11246 0x1eb452c8aed0f6e) (w 0x72c1128379061e 0x1c3c3698926844b 0x57c11288ee8e47 0x43452788c50f6a)) (q (w 0x1e9a112cef911e6 0x1ed674885391b7a 0x15dc3da87231245 0x2414484890103ba) (w 0x894284851b0a2a 0x293c4628ef911e6 0x896067823d1dee 0x4f211ec8130ce1)))))) (q (q (q (q (q (w 0x293468a46719ada 0x1752391c90d0c7e 0x21461118813879e 0x247a526c6cf11dd) (w 0x1b45604a4f8d9e 0x2c0e31388e69583 0x135a5a8cefb0e45 0x12842d84d158a72)) (q (w 0x9ec5288c809adb 0x293a55bcab71996 0x1002527c8ef0d76 0x2692200c5e7090a) (w 0x19ec1e349a583ae 0x320633a8dd8878f 0xbfa6dec5170dcd 0xa8432e4ef397c2))) (q (q (w 0x14dc6894ef788ca 0x23f4428890c9df3 0x3bf657e8bb69df7 0x301c181822510f1) (w 0x89652788eb0446 0x17125edc2db17b5 0x11342a44eff88fa 0x32063078c808a93)) (q (w 0x2aca780caf309ad 0x142443c4ab3949e 0x293c475831d0dce 0x2422781c6e5120a) (w 0x1c242b785890f6a 0x1b944828ab306de 0x23ac78186b91202 0x1ed635a8923149e)))) (q (q (q (w 0x2414559c5010dcd 0x3bc44624f058dca 0x1ed40f781dd10f2 0x1b944828f051212) (w 0x17123dacb030e2e 0x3bd2462ce471682 0x123c58247b58f6a 0x18f41e086b30396)) (q (w 0x202418285d70666 0x39243f487e517c2 0x23f429c83cf01ca 0x248c486890910f2) (w 0x1adc28085090a0a 0x1ae437386b51202 0x23ac11182ef0c4e 0x1cc43728905149e))) (q (q (w 0xc1647387b511e6 0x248a3dac539165d 0x1adc35a890d14be 0x293c47583051236) (w 0x3bea52fcbe11082 0x24042f786210c56 0x17fc4284b038d72 0x1ae448083051236)) (q (w 0x1adc282890d11fa 0x214637289050dce 0x14e4376863f0dc1 0x1c9c39989231212) (w 0xc1448d8b0310a2 0x1e9440486b91202 0x297c4798be11082 0x14e45a846e191ce))))) (q (q (q (q (w 0x1c9c39989231212 0x24042f783051236 0xc4447747a58d72 0x8943d288f310a3) (w 0x293c47586b91202 0x214474847a58dc2 0x293c47586b51246 0x303447e4a5f8dc2)) (q (w 0x246c35b890d0c56 0x1ad44918223060a 0x249a5a0c6b91202 0xeec56486d10716) (w 0x8245a083330782 0x185c4888c831146 0x23ac11189150442 0x1b8435c8901149e))) (q (q (w 0x23cc35a89230f4a 0x28c2110c8e714be 0x202c48688fd160e 0x239c58186210c56) (w 0x2404110887901ca 0x88652788eb0d72 0x2404603831311dd 0x293c47586e10d72)) (q (w 0xfd41e6842c8f4b 0x23f448885d70112 0x17fc2f8880711ce 0x18fc37687231076) (w 0x242435b8539121a 0x142435a8dff1246 0x241411187a510f2 0x2404182891b0dca)))) (q (q (q (w 0x892111c2210d72 0x240452788eb10a2 0x88c47986e10d72 0x1ad47488922844b) (w 0x88c47982251e06 0x293c47586e10442 0x88e03e815e8443 0x1b7a112c1211571)) (q (w 0x12ec35943058c06 0x16c5f945d78ca6 0x1b962ac8ca88dc3 0x3482391c36315dd) (w 0x1e960cf84df0d86 0x8861108a4d123d 0x2a7a232c4650cbd 0x141c112465f8e22))) (q (q (w 0x1c8e3958722844b 0x3752428c71d1391 0x14147514879862e 0x239e27f8e7e9147) (w 0x2462475c12b1581 0x150c69b48ef8bfe 0x126e005849a91e7 0x3b5247ec1d91abd)) (q (w 0xc4c5334901862e 0x23ee00188fa920b 0x3622326c6350c99 0x13e46b5490983d2) (w 0x244638f8ab6921b 0x33fa48ac2d11b5d 0x1ca474749198bfe 0x23ee03a88fa9237)))))))) (q (q (q (q (q (q (q (w 0x247e21680331b65 0x248e4a3808710dd 0x249e4a380751389 0x10da4e4c0c709e1) (w 0x67a526c5310a6e 0xc0a527c6f71dee 0x1c4c3824a5f845e 0x127c31f8b5c94cf)) (q (w 0x130428585ba956f 0x2c0e38a8e869583 0x18fc5c38cd50ff1 0x49c09088249683) (w 0x2c001810a96a3 0x2fce32085d08217 0x3892603c53509a9 0x3bc0ac4c0d81fa))) (q (q (w 0x85c0af4c838242 0x1b645134ca98a1e 0x97267fc98719ab 0x15dc5024d21857a) (w 0x15d44724d378afa 0x261a69bcd3711ae 0x2d726afc6c90d9e 0x1b3c4c24b5d8a82)) (q (w 0x285c30089d89ad7 0x1b5451e49af935e 0x25d26d7c9831b13 0x38963668dd58d9e) (w 0x280273fc6810e19 0x3894743c9830db6 0x3a463648a129d1f 0x3a8e42781e71141)))) (q (q (q (w 0x3a8c0e881db1099 0x129425089d89d47 0x3bd677f85be9dab 0x170277bc58909e9) (w 0x31ca77dc4bb0ab6 0xd0c3784eff8722 0x372e0f58dca9e07 0x66415f829d1dd9)) (q (w 0xa760e18acd032e 0x3bb6029805709e5 0x3c16023804b09e5 0x3c1e2c5812909dd) (w 0x702784c3f518b1 0x1f041cf4f0b8406 0x12c40044f0d9082 0x11342d54f0f897a))) (q (q (w 0x8840b14f118b5e 0x1cfe110873e82c7 0x1d0a000c2210001 0x8843a647438442) (w 0x1d1611087448e9b 0x1e623a5c2210e95 0x8843cd47998442 0x1e5611087948f37)) (q (w 0x1e423a4c2210e91 0x88413747918442 0x476110811c84df 0x2b7a6b3c2211acd) (w 0x8843f84adf8442 0x33861108ce08fe3 0x1aca110c2211d79 0x124456f4ebd891e))))) (q (q (q (q (w 0x3b4e1c08ed29e27 0x3c5644d84fd1401 0x3c5427d85151119 0x2784284888a8a2b) (w 0x3b407b89c49e2b 0x1d2c3c7824a9e2f 0x6ac020874c8f1f 0x39c0c080d70352)) (q (w 0x6a402081aa81af 0x152406c822102ce 0x1e4c3bc87ed01ae 0x16bc788846f086e) (w 0x1edc3c086370b56 0x1e62020c7bf155e 0x1e1411940d78e96 0x1f6c1678ade81cf))) (q (q (w 0xb3e35a889c8303 0x152636e85151e29 0x1b543bcc6b912e5 0x1fb636a86c91306) (w 0x2d3278ac6171c5d 0x25ea78cc31d01ca 0x1b4437d86631e2a 0x3c561c0857d0daa)) (q (w 0x182630486b51435 0x182478dc6b71429 0x359c347868d0ba2 0x11bc020826904d6) (w 0x16bc788853909a6 0x294c5578cf10b56 0xe845a687b90f7e 0x18dc3318f15011a)))) (q (q (q (w 0x1fb41e286d10df6 0x260c1c081dd0afa 0x972020c6d50d92 0x1ad44c2426b8106) (w 0x1ae44b985390c13 0x211c557857d0b56 0x21243e083a10622 0x1a360ee83810082)) (q (w 0x275a347c6b913d9 0x1ae444547ed8da2 0x359e29c82ce908f 0x1a3478ac3111305) (w 0x21243e083a1063e 0x1060ee83810082 0x1a36034873f0eb9 0x1a6a3aec74b0f11))) (q (q (w 0x1c40ae4849893e 0x2400788f69e3b 0x31d2505ca0b0026 0x1b3c4404c7598da) (w 0x98c014825e9e3f 0x39406e88b28053 0xa8414f819e9e43 0x49c78281569e47)) (q (w 0x3bb47828a969e4b 0x8c5324a97824e 0x2da532c2ff0602 0x3bb603b8cdf0122) (w 0x11ec20186750999 0x9441ff85e89e4f 0x3a1619f8e849e53 0x137a795c5391d3d)))))) (q (q (q (q (q (w 0x3cb61ec80ff0a26 0xf6426f80270851 0x3cc631f8a709e5f 0x179a3d4c7a91061) (w 0xffc75d4f338c0e 0x574063815e9d77 0x151431f8e0a9e6b 0x3cde0e981429c17)) (q (w 0x2b7a79cc3cd09b9 0x187c6de46478c8e 0x36f638d87068c3f 0x32a279dc12102b1) (w 0x18543734ca981fe 0x484078815a9e7b 0x3dc07683ca9e7f 0x28ca7a0c20702ae))) (q (q (w 0x28b430b8dd90daa 0x25fc4a1863b0d9e 0x250e04384308c77 0x552516c0230461) (w 0x14047524a33824a 0xcd419e879a9e87 0x26a675689a89e8b 0x1bb27a3c1ef0749)) (q (w 0x15c75f4f498a6a 0x205e3cd88169d7f 0x287a334c66915bd 0x18ee4bf863b0db2) (w 0xf3c2d38da70ff1 0x287e07287a092ff 0x3ec0ac4f4b863a 0x190c3208ade9e9b)))) (q (q (q (w 0x30b661683a69e9f 0x2b127a8c06b02b9 0x374c2e84f0d9e1a 0x13dc2de4dd38baa) (w 0x301a7a9c5570b16 0x1d0c3cf4f55879e 0x1e7e16b806300be 0x4723e6c4ff0f99)) (q (w 0x130c2de4f579aa2 0x3d6e29186ec9eb3 0xe7a7aec33b0ddd 0x3d861a18f5f85a2) (w 0x16c273cc1ef1cf1 0x11dc2bf4f638a6e 0x1e363c8878c9ecb 0x3d9e23684730815))) (q (q (w 0x1e62125c78d0495 0x1b7a1bac37f06ea 0x3fc0ad437f922e 0x245e2838e8a8f1b) (w 0x3a12745c2091e99 0x3ac3a24f4d97c2 0x11dc236869a9ed3 0x3db638987089ed7)) (q (w 0x1a221ac4350a8d 0x9bc3d840698ec2 0x1304213434d869a 0x186c35945478c22) (w 0x1b0444e461b8c9e 0x11d4349464f90fe 0x28402c447588d6 0x1ec63038d688ec3))))) (q (q (q (q (w 0x3dbe1b9837d0f29 0x1c32219c4330869 0x67a21ac1c70916 0x19d47994f718136) (w 0x3dce3408a669e67 0x9fa528c63b14a1 0x18ec58e427f8c76 0x29e631d8a78963b)) (q (w 0x2b6a5d4c63b1751 0x18ec5bf4adb8c76 0xd5631d835496ff 0x31b213dc63b04f5) (w 0x18ec65d4c6d8c76 0x333631d8ccc9977 0x225c9c63b1725 0x18ec5e140098c76))) (q (q (w 0x337e31d8cde9787 0x4a007c63b001d 0x18ec6bb40138c76 0x35ce31d8d729aef) (w 0x24426ccc63b1b31 0x18ec54449118c76 0x358e31d8d629513 0x38ea64ac63b1929)) (q (w 0x18ec5644e3b8c76 0x3bae31d8eea9593 0xa72787c63b1e1d 0x18ec63a429d8c76) (w 0x18ee31d8eec98eb 0x24a448e8f331225 0x22da776c229121e 0x23e27bac209042e)))) (q (q (q (w 0xddc3cc4f778012 0x2400988449ef3 0x3df600988149ef7 0x342625a84a91a11) (w 0x24009800f115d 0x8040fb884c9eff 0xd645284cfb99f6 0x3e0e1df83c11f03)) (q (w 0x9ec7c2ca510775 0x3e0e7c182d905c6 0x3dde009800f1eed 0xeec1e082e314a1) (w 0x1c00688449f0f 0x4c3ea4f898022 0x2b241df4f8b8012 0xd841a98f8d94a2))) (q (q (w 0x3e3e10b87151f0e 0x293a7c8c39504fd 0x1bdc35e8a670d3e 0x3944404a4f8b82) (w 0xda7cac94d1f27 0xd0437a4f97811e 0x240078f7c9f33 0xcd419e87989efb)) (q (w 0x3e761a288a69f37 0x3e7e44780e512b5 0x24ce28c80891265 0x2eec43a80e910fd) (w 0x39fe1ca8e7e9f43 0x21360f981fb1099 0x21344508207109d 0x3e8e041815e909b))))))) (q (q (q (q (q (q (w 0x229a7d2cb7f0ded 0xc644404ae995d2 0x2647bd43198646 0xf4c26c4099908a) (w 0xd441af8f8c87a7 0x2da1a8c7211f0e 0x28c05b4f8d85b6 0x3ea602e81409f4f)) (q (w 0x3eae07680f711ed 0x24c7d6c16d04fd 0x3ebe5bf819f0332 0xd427d8c37d15bd) (w 0x121438243518422 0x1a7c33e8fa49f67 0x93405380589f4b 0x4c007801480b3))) (q (q (w 0x5ac14e4fb58012 0x3ede1638ace853b 0x3dea7c5c00f1f15 0x47c14e4f7b801e) (w 0x3ee61718a78853b 0x936126807104b9 0x3eee06a80e30e99 0x170214ec0110539)) (q (w 0x1b2c4494fbd895e 0xa4123825e9f7f 0xa2e14582329f83 0x3212226c44d0815) (w 0x32f42a28c858696 0x3f1636b895e9f87 0x100630b84010bd1 0x3f1e45f80df1135)))) (q (q (q (w 0x257a7e4c6d7115d 0x3f3630b8fcb8da2 0x2a82569cad312c9 0x29dc5694fcf8a2e) (w 0x176c232803695a7 0x3f460e888e088cb 0x24661e780651231 0x265a7e9c56f1969)) (q (w 0x1c647e74fd58dae 0x25e04b81949faf 0x179a4e3c51d138d 0x153c4524fd98cf2) (w 0x12c425e88a49fb7 0x326664c827e9fbb 0x17126b6c1f11ad9 0x127c5544fdf898e))) (q (q (w 0x1b46884aa9976e 0x3f862708e8e9a23 0xeda65fc2d3197d 0x1cbc3734fe3841a) (w 0x185c3408dd89fcb 0x1f403888149fcf 0x14ec0f48aa89fd3 0x3fae3e088229553)) (q (w 0x3f827f6caa5176d 0x95472e4fef8d76 0x3fce36d89709fe3 0x25ea7fac6d3130d) (w 0x3fe636b8ff78db6 0x34427fdc6d713ad 0x14e46194d1185ca 0x265c38d8a269ffb))))) (q (q (q (q (w 0x191632286469fff 0x4a323c7251f9d 0x1352392c54f0ab6 0xe92800c63f1056) (w 0xe4472250039fd6 0x401e7f78b8ca00b 0x11be34e846f0d29 0xe92804c01f09b1)) (q (w 0x35d40a0500b8596 0x40361608b7e9aeb 0x3332807c7cb0821 0x146c7744d879b0e) (w 0x404e33f8a66a023 0x22927edc55b1fb5 0x2a8280ac5830b1a 0x19f456d50178a3a))) (q (q (w 0x3e6280ccc6d06be 0x32f42a28b07107e 0x407602f813ea037 0xaea80fc7191745) (w 0x4086216843108f6 0x1c3280fd01f1fc1 0x2292811c1c71dde 0x47c4125025896a)) (q (w 0x18ac4eb411f8246 0x15dc74f50278c2e 0x3a7e3e38be68aef 0xe9a05ac1f10169) (w 0x318a814c5b11562 0x22ac0678859040e 0x406c5e580b512e2 0x25e44c087df1c02)))) (q (q (q (w 0x1c5c3d585390db6 0xd047f0901f1746 0x2b145064ba3a00e 0x284c5f087171082) (w 0x223c18e86d30602 0x407c17b8f9f140e 0x2e8c80383411fc2 0x406c5e78b56a037)) (q (w 0x3a125d1d0071746 0x2e8c5ec501b95e6 0x9525d1cfe10d6e 0x99413082b38566) (w 0x3a145468f98a03f 0x1b444cb4a8d8a8a 0x2822816c9a32057 0x14d456f502f8da2))) (q (q (w 0xd2c3f345358a86 0x40061e790008fcf 0x7b4818c4a50b61 0x2e8c6178fe0a067) (w 0x2ec61c98bb09747 0x30b2617c7451edd 0x30b60f5806505a6 0x169a81ac6d51305)) (q (w 0x1712552c4d7154a 0x12dc35950378976 0x40ee1898982a073 0x25bc1a0831d1dbd) (w 0x1b4c07286b71346 0x146c5aa90071fc2 0x3f845d18fcf1dd2 0x393628b8e4ca07b)))))) (q (q (q (q (q (w 0x40fe64086d71125 0x410681e8fe12022 0x138474983cf1dbd 0x3fec18e834101ca) (w 0x3f3c6408fd5200e 0x3f8481e8ba30d6e 0x45c5cb4e93a082 0x3f565768e849dbf)) (q (w 0x1b9a749ce9317b1 0x2d145624ffb8c2e 0x1b9c30b8ff8968b 0x2d5c7f08ba30a36) (w 0x3b0e2c88ec2a07b 0x2b14820c6b712f1 0xc044c08be11082 0x3947f083410db6))) (q (q (w 0xbdc600875b200e 0x2f64803903d1d26 0x40f629c90009d27 0x401c700c3411c01) (w 0x410e3d58ff30a72 0x2e8c821901716ad 0x1b6c82050439fc2 0x410e7f090432083)) (q (w 0x401c8218bcf0f55 0x1d6e5ec875b1d26 0x382a749cc6d1f0d 0x37fc440504381d2) (w 0x3fdc30b86db12ee 0x3fde7f0875b0dae 0x41164bd8c81130d 0x411e1048c6d0781)))) (q (q (q (w 0x411275ec63d1d79 0x3a4a824c6d30db6 0x41246234e938412 0x1b5c7fb903d1fc2) (w 0x14e46428b52a07b 0x22c447f8e9296a7 0x32047f3874716a6 0x405c4eb86d313be)) (q (w 0xefa5abcb570b8e 0x3a4e749838f05b2 0x29446de8e391c89 0x2d5a6dec2e305b2) (w 0x401c7fb903d0dae 0x2d5e7f0875b1746 0x38e6113822904bd 0x91a7fbc6d72091))) (q (q (w 0x1f7c2e8503d8052 0x1f9440485c70db6 0x3fdc80380e509b2 0x3fcc5ab8fe1079e) (w 0x41247e787aaa093 0x3f82824cfe11746 0x32544554ff79fee 0x26945a98859119a)) (q (w 0x1f7c47889812066 0x2a8c3fc8ff70db6 0x394824853909ae 0x2e8c80385c716ae) (w 0x37fc448475b8eb6 0x188437349a5940e 0x3f843ad904096a7 0x2d5e1048e928eb7))))) (q (q (q (q (w 0x1a6a3adc75b17b1 0xb4c1d24ba3894a 0x1d641cf4e9383e2 0x1f263e486928eb3) (w 0x3fde17282db04fd 0x12940f88a951d25 0x41060f883a6952b 0x2292824c6bd1431)) (q (w 0x3342825c54d0ab2 0xdc47bc4cd185a6 0x413604382649ef3 0x1d6c827c6b51fc1) (w 0x414628d85c28eb7 0x2ff63498bfd0b5d 0x7dc5d48fb90775 0x1a8e3518d769f73))) (q (q (w 0x21a446d8c951171 0x19545284c95921e 0x2f7c2e684d89aef 0x25dc28b8970a0a7) (w 0x29e053827ea0ab 0x19d432f8d770d55 0x17fc51a4d779512 0x1a0471050579432)) (q (w 0x41660448b0e9c43 0x388282dc87b11fe 0x388665d836114a2 0x1f6230dc4c10c35) (w 0x41760098009001e 0xa2e5ef828b18f9 0xa2a82fc6bd134d 0x17dc50a428b8f0a)))) (q (q (q (w 0x26c45245f7942e 0x26e0cc819f02de 0x22da0ccc1750a59 0xe4c7c8506183c2) (w 0x18f41f58b6e9f23 0x196437b4b6f891e 0x3e6a831cb7f04fe 0x199c33450658596)) (q (w 0x19a607b8c168ccf 0xdec60bcb3f073d 0x276017809ca0cf 0x3c2274cc0fb1d31) (w 0x164c27a4f0989fe 0x3bfe3908efea0d3 0x2a5a2ebc7290bad 0x13f479f4a978a0e))) (q (q (w 0x3d4e0fc8f529e7f 0x186a726c72f1c99 0xd5464c461b8e52 0x35de38f8d769933) (w 0x39e231dc0070c75 0x1c447d24e79863a 0x191631a86449f4b 0x36f27a7c6351e9d)) (q (w 0x18dc3334dbd85de 0x186e30d891a8c6f 0x419a333c55d149d 0x17fc5a0491b8622) (w 0x2d0638f9018949f 0x18ea688c1f51a21 0x3b414e463b8426 0x199e3898666853b)))))))))) (q (q (q (q (q (q (w 0x2b3a5a0c3631681 0x81c0af4acf8f82 0x419e28e86e6a033 0x50a3adc5f10eb5) (w 0x136a835c1eb00ca 0x172426c44db879a 0x41be2ff9048a0db 0x19ca838c1e10279)) (q (w 0x5bc0e14673902e 0x41ce2c68de2902f 0x41d60f481ef10e9 0x7c42528c691d25) (w 0x41de03b815698d3 0x22aa3aac7551111 0x3a44aa507981d2 0x3a445d507b9162))) (q (q (w 0x41fe36c8a22a0fb 0x1e6e16882cb0f35 0x24f2837d06f1469 0x21fa840c9350c02) (w 0x2ef435950838646 0x421669e813c977b 0x244a843c5f31171 0x275a844c90f0be6)) (q (w 0x2852845c6010be6 0x17ee84589d50bf6 0x35961148d651251 0x420a2fbc9bb0bed) (w 0xcd453249bb863e 0x1ad44c1426984d2 0x420e523813c94cb 0xe926a1cd430285)))) (q (q (q (w 0xdd4832c3a120ca 0x23c082819ea117 0x6d478780b8a11b 0x2940e341b582de) (w 0xa414d8246a11f 0x9bc1c3509184be 0xad615a827e84df 0x1db21c3c3811699)) (q (w 0x41ac03284a3201e 0x424e1688374a01f 0x6d284ac29704fd 0xc020dac08f03f2) (w 0x424c1d350979f36 0xd1c3cc50938742 0x11541f343398672 0x426600f85d4868f))) (q (q (w 0x422c84982671f35 0x422e1648f4684cf 0x10c2849c6b51135 0x3d4271509b8986) (w 0x427607a89c489c7 0xcf41838283074d 0xc1e5238b868507 0x246e19e82d11235)) (q (w 0x39ca84fc2031ce5 0xc744cf4e73841e 0x17c3a550a18642 0x42961ba8f46a147) (w 0x385e182849f1c2d 0x4a853c1eb1d8d 0x46c62250a9963e 0xc142b68cc2988b))))) (q (q (q (q (w 0x3ebe0fa8faea157 0x2e2856c2d310a9 0x11fc00750af8142 0x8411950b188aa) (w 0x422635e90888043 0x2e5a859c0891655 0x260208bc11701ba 0x1944ed50b58d9e)) (q (w 0x1b6c42250b790de 0x261c189889ea173 0x317662e8410a177 0xcfc06e8af11cbd) (w 0x42f62888aa095e3 0x360a85fcc811225 0x186477150c18b06 0x430e25485ba9dc7))) (q (q (w 0x404a083c0c7020d 0x1440e350138b1a 0x126429f85b080a3 0xe841688f788a7f) (w 0x32bc3ea50c5874e 0x552657c1f51a16 0x12b47c54d0b80d6 0xce418050c78972)) (q (w 0x8a485988fe8673 0x8a41358852a167 0x44003800d044e 0x15b62b686de84d7) (w 0xdfa442c4ad1109 0x34c3a650c9867e 0x224a866c0e12197 0x8bc84c50cf8da2)))) (q (q (q (w 0x180c4b8422f98ae 0x1b4444f50999302 0x12ac25b8008a1a3 0xc8c0f090c8a1a7) (w 0x43562248436a193 0x23fa7acc20f1eb1 0x23da86bc90f0c02 0x1d243ce50d980e2)) (q (w 0xf3c6d350db85ae 0x14a62948564a1bb 0x67c0ca84570b6e 0x13fc27645b78182) (w 0x1c746c150df8b12 0x438e1a08d8aa1c3 0x1e32414c8290dbd 0x20ac518478d80fe))) (q (q (w 0x439627b84ec9057 0x439e4b08c5b1331 0x394a33bc6770bc9 0xe048714e538422) (w 0xf3c82150e383aa 0x43ae072813ca1d3 0x3662876c6150bc9 0x16b2877c3b90662)) (q (w 0xde448450f18af6 0x43ce36889e69213 0x38aa87ac1f10b5d 0x1e8c18050f78c4e) (w 0x1e8e1a580e90a8a 0x5da87cc7131b75 0x6bc065832d0312 0xa6c0648036865b)))))) (q (q (q (q (q (w 0x106c1e582750542 0x13b4756865d082a 0x6bc19686f70d7a 0xa8627780c98196) (w 0x280476e81af09dd 0x106e2a685bf209e 0x106a87dcfeb0d31 0x31cc502441b8d6a)) (q (w 0x1b245024c738d92 0x6c42778c72a1fb 0x106c366852d035e 0x38920d8c54d0b7e) (w 0x1a720c4c1891dba 0x27fc16985fd1052 0x14b413982a113ee 0x1bdc35e863d0cba))) (q (q (w 0x86c36089bb0312 0x6c424785bf087a 0x16ec26184c1209e 0x5da0c4c3990a9a) (w 0x13bc06580c904fa 0x6c421e8edd0193 0x16fc10585bb0982 0x413c6ea427d8a9a)) (q (w 0x31ce38490fc8837 0x6260c4827d0835 0x16fc2d1827d1615 0xea4639441b8a9a) (w 0x1d2c19c4b0ba09e 0x1a7401e8061059a 0x2f8440e8dab0286 0x1b7c418882d0ee2)))) (q (q (q (w 0x9d40bb80c30642 0x197429689f70bfa 0x10f437b86bd0c7a 0x27fc4fd89ad11ae) (w 0x2c2c3608959116a 0x223436082111776 0x123c2df81cb1322 0x413c0d8854d0b76)) (q (w 0xc8418a8880859b 0x130406485be862b 0x23d415040c98b76 0xb3476e80c90422) (w 0x16fc21e81890836 0x16ec260904f0362 0x1b2c43540c98a9a 0x219478485bb0986))) (q (q (w 0x15342dd84c30192 0x3ab420140c9a09e 0x26a46c18d5e8313 0x16ec2df8215099a) (w 0x32421e854d0882 0x360c36589f88543 0x133415086c9140a 0x16ec21e8441042a)) (q (w 0x324827854d0b7e 0x13bc756812c8543 0xb362a68b1f0362 0x241c87e8fa50e09) (w 0x16fc10d82cd209e 0x16ec26382a10362 0x32c09642cd8a9a 0xce676e84ef1d5a))))) (q (q (q (w 0xa8482781b1111a 0xce60d883388837 0x19430083cf1825 0x27dc4ac832113a2) (w 0x3e8420d833910ca 0x131c16686c10422 0x123c2df81cb0d7a 0xa84827854d0b76)) (q (w 0xa0c7b742cd8192 0x256220dc3232192 0x17c3a2841b0d82 0x2f840a18cf300c6) (w 0x37c41887c10ee2 0x22d41918603060a 0x26b44fd89ff13a2 0x413c4c888d7111a))) (w 0x837 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979735667294212),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(16,1315106069726666765),(20,1044931881915957381),(21,8560262142083443769477),(26,108312969494662),(32,4685909879624235917343),(39,113260906135695),(40,67102725648525156399890567),(44,59848285192545700758487175),(52,15089760920264280948740),(70,1376313),(75,56825896815999337094086789),(76,65894057934701073666195510),(77,41210530509533317509903960959219826808),(78,108313439338637),(83,6862963503626974257287),(89,1121523314164293729),(90,34156139369260889183625233),(93,4219248806174810695723536633364614),(94,62870636662092569238446220),(100,5192923324204974725048292544028757),(107,262463237744553761983627837444),(115,1747451633954234372),(128,1950091627557322772),(131,6641530511650326749316),(133,954862087519248519),(139,215419702789224431900055281689),(142,212945636025492529259076435972),(143,9371662145907978174590),(151,14020088501504192389180),(157,227806659411078104409348145160),(177,2150128559605231334346751075393563),(178,1157562006385262647),(190,544759509646406076895413289100),(192,1248986025796747394734326425294449235749904430),(196,69521425955105635424600263),(204,999920078253678749),(216,77380587521269540861968543),(218,557121078272726585324201902213),(220,1153058409375604889),(258,9408852908468805836959),(272,15089819494550180372486),(273,7969754636150751002757),(274,1040449724912705683),(279,7221231096757792288393131177746437),(280,1315079681447600132),(281,1315106069726666756),(286,14462751817976295047214),(290,1026915284316102788),(291,1026919682631049348),(293,32040297616812779986280454),(294,6494042136800291659911),(297,1044962120431894662),(298,126455515504774),(307,8194885799887981708993058002346016),(308,6247229765882245932744864742653958),(309,792726454089752592),(311,311992928758686608703401328670),(316,1135012671898681519),(317,869298644079460514),(318,5192923324204974725048293484208281),(319,102266259734690),(321,792374714829082662683344633876),(322,1711436584655921197),(325,960734561463297070718536327172),(326,15385147558008480768045),(329,136901277941812),(334,67103500276667713489936531),(336,5192923324204974725048289322803285),(338,11437233557518913232918),(340,86441664311034065799340054),(345,126455716831366),(346,860289795288826018),(349,1035945575865442438),(358,5192923329040788697483700656349269),(359,136899399221272),(377,9445818439364976574609),(386,1693419987928686648),(387,10367579129515149434912),(394,83571004350517),(396,83571004416057),(406,103914654621847),(412,633901772974240078741246763160),(419,1026935627428962436),(422,307041168638452088749129302044),(424,9408852893622244491421),(426,851279847053607069),(438,1135011022027219100),(442,14905541226988472623148),(447,36573843258877928788131872),(451,314456417236916847111951343636),(481,80273342496835),(482,67),(483,77380661380308926490812592),(484,887298196832829572),(485,896305396087570564),(489,1531279404347588613),(496,8449599696438547349637),(497,1026937276964864197),(498,954875284611965060),(499,1026932878649892996),(500,1026937276964839556),(503,12027736550504854511622),(512,75264155630653002701127814),(513,1035941177416278150),(514,1080995317645164718),(525,344405636504794161732563055042034743812128),(537,12839492374438441771036),(538,77077212287150924137488534),(539,15053020595190753755202),(541,923326993851793540),(543,932334193106534532),(545,1121515617717125216),(546,986377388634980484),(547,119860593524899),(550,99135754550044025355288644),(562,5111761501465224958596606862622853),(567,13577312604388730724400),(570,13577312604388730724423),(577,118761685901462),(589,8486475169636828758163),(595,277323052425788736680382013444),(621,1531345382561980436),(625,66498779238544706425299091),(650,977398225181523992),(660,9298167940976408625307),(661,136899801677854),(666,2535563671855448907461402672087084),(671,12986944719391476154397),(675,72846304040972138493558980),(676,1121515609998917656),(691,1135030266232471708),(694,194071923327032),(696,122408425186410819356295234),(699,12986944727638753157151),(703,2555846082063747991168796903096350),(731,343040685466027991641699281211697637982344),(745,13134590746619634556964),(747,9335137996365679403184),(751,7969714103204348756103),(752,1121523314164293758),(763,1080990369707925609),(765,1035953272043544681),(772,16711122998),(781,5132046386948807711423298992128176),(783,1153058409174278345),(793,1876136),(795,279808000370424893023302664236),(796,1135037413527748780),(797,58337533764408135539343493),(802,309519165997544756919495245870),(803,1139547610023534761),(804,1950149352387682324),(805,1004420922859765790),(806,307042076661112988414421516332),(807,83571205636120),(808,77380144830940816776732848),(813,1135039063399366828),(814,1080994217999302828),(815,1148557009375518910),(816,1144046262788087982),(819,631425892895669301145259712660),(820,66497856775238581711151237),(824,160950945671164970507236982804),(825,311994441502579288907440308268),(827,1085495069048955078),(834,1144046262788341934),(835,1013428127551529110),(836,1144046262788145326),(838,21763099804354644795244548),(839,136905304703060),(849,9408924973208125710498),(852,117659824807988),(855,77380144857966262831538351),(880,10330901836137660358676),(882,77380587521266241387331744),(913,1139543210634780829),(914,1013431426018943123),(927,1751936540138848260),(928,16711147644),(929,1769950938648330244),(930,1787965337157812228),(931,8855464086055177527368),(932,1751958533056086060),(933,1823994134176776196),(934,1842008532686258180),(935,62870636653085369849487502),(936,123159664394295),(937,2531609),(938,7379400274594278998037),(939,117660629598263),(940,2292179711696147481845634343305264),(941,6235508460303348850773),(942,1319590975911280644),(944,59847953106111429574983815),(945,15436415097),(946,1531277205727518788),(949,3449113),(951,3514649),(952,3547417),(955,3318043),(956,16710795318),(957,309519165702374326594508857369),(958,3514653),(959,3547421),(960,3383583),(961,3547423),(963,3252517),(965,263407994123715282749315435502526718220154641978753055),(966,7969952817074343690373),(967,30830043577577798159613956),(968,1769972931565568044),(969,14352044320389790793794),(970,1783483730447679532),(971,14499618272979467206722),(972,1819512527466643500),(973,15089945617330784911409),(975,18610672720312785016853349397329739785),(976,1878034033720860692),(977,4612172453920146628637),(978,544758907139040309621623595156),(980,1697887849401319444),(981,15033172055),(983,3547447),(984,1148550411634647238),(985,1040453574143320214),(986,37782510914146418796437524),(992,3547457),(993,14794766178158820032578),(996,12138466567739165966416),(997,3481929),(998,68010194889103605864071327),(999,14942340130748496445506),(1000,80273342496875),(1001,14610298737421724516418),(1002,92368775725188),(1003,1026900988382969956),(1004,900800198816596040),(1005,2271892346101135253292025345753104),(1006,1153061708514443471),(1007,1080989263283986486),(1008,229254349103124),(1009,1391681011582509109),(1011,562996686222499865),(1013,37782326356634788933599264),(1014,126457260007496),(1016,168797668150216573936684183442075429158916),(1017,37782916814591228576866364),(1018,954843394345042004),(1021,96718677547953526690521113),(1023,562996686424023069),(1024,864771401797632064),(1026,1878060425221546052),(1027,3449189),(1028,3481957),(1032,12987079838376621940768),(1033,13134550210373489336356),(1034,1134987379439861884),(1035,67103463518288104782012566),(1038,3481969),(1039,972865490711134341),(1042,1143994578694602878),(1044,202868016349240),(1045,32644834507272615811907604),(1049,1080944183911415920),(1050,963850593599782998),(1051,186926976696405),(1052,9298023808193998979227),(1057,38387453493361538668937248),(1058,80273342496822),(1059,136899398893592),(1060,111225344864159682557190192),(1062,725163654659670032),(1064,9408924968811891458255),(1065,657604719426961424),(1070,1062977070777794597),(1071,1134992872366907445),(1084,11437274089914821238809),(1090,70126220906301878401376392),(1091,684627416702812184),(1099,981897982155882520),(1105,9187518998432538239112),(1106,1117012568181407864),(1111,1035908187637710950),(1122,29232887570074888927572314586964311839036055978040),(1128,711649014467035166),(1139,8302025743298712903840),(1141,8523364128893101547655),(1143,111225787599526599590420497),(1145,1878069770868924493),(1147,1008886589873487968),(1148,810728206269186100),(1149,8523422693281852891271),(1150,11806208971939372064785),(1152,11806208974138932191257),(1154,84628017489329076144701465),(1156,37782510824072227158482973),(1158,631424382328659081766752018552),(1160,9408924951217087725728),(1162,37783101241484723672686624),(1163,7933005268139210096788),(1164,309519165702374330993159118865),(1165,38387564029689350561570836),(1167,574473094970082794893888102536),(1169,1117003217701371920),(1171,9150490364358582894712),(1177,8892344063958369771673),(1185,70125667467947571225632913),(1193,9445881505702947012766),(1206,72846340934460285912645768),(1207,9371972920119111884869),(1215,309515538777382077359308013641),(1220,96717644530288698296041501),(1221,139642339319839),(1229,981897982156210240),(1234,75264192587187691981635608),(1235,1080989263015518262),(1236,8486502191785355886792),(1237,9371972920119112179817),(1239,1080989268317249641),(1240,96717644530288698296041503),(1241,1026930674324283446),(1242,7969898751338826875015),(1243,8855464092651978825812),(1244,77682671469783947396260014),(1245,810731503931105337),(1246,810733703222796349),(1247,9445872506202152755387),(1248,77380144799411771899838671),(1250,1116972980930379896),(1251,9187383865151929393302),(1252,972895730300788883),(1253,1121523315238314152),(1254,1878069771674361916),(1269,7822288786995836600404),(1278,981902380337037398),(1285,1008926177124515936),(1295,15384967396431199903769),(1300,1080983771162443888),(1302,1315079681447600149),(1304,1531279404348022804),(1305,7932820615056929751176),(1312,563009333223923780),(1313,96716463916146683877253149),(1314,14056855885013754445856),(1315,2892057),(1316,2535541389236973126433771408793622),(1317,4612172462718655832137),(1318,123314344747336099095494722),(1319,309519165702428384634584989728),(1320,1148524020670759074),(1321,3416421),(1322,11363577188362517651481),(1323,1148536666665377990),(1324,3383607),(1325,10367349423391681855510),(1326,3416445),(1327,11363649243757330726917),(1328,194072191795292),(1329,4612172460519766794272),(1330,16979525686),(1331,1148557009174143198),(1332,1148536666664984729),(1333,3383679),(1334,4612194980716792684617),(1335,136905372737737),(1336,37783101313563760603562032),(1337,37783101322573159686963280),(1338,11363464596172608610329),(1339,12147720312),(1340,869299742987010207),(1341,7969862721992052097160),(1342,9150310206077084893214),(1343,227799103182078234648912281620),(1344,3121473),(1345,1157565308677881920),(1346,1157562001888608320),(1347,37783101282028116576018457),(1348,9408924972108614082722),(1349,77077323035185857238147232),(1350,37782916742518789185642525),(1351,1026913082406740077),(1352,12581116359116990316576),(1353,1148536666664984726),(1354,34155733495837677100400657),(1355,8191322753158112985223),(1356,1148550411030372511),(1357,1153061706769375391),(1358,1157494381789249600),(1359,1153061708514517182),(1360,1153058408301666473),(1361,3416405),(1362,3579091739247865626644),(1363,1873550777474744352),(1364,34155881083312061513474077),(1365,227799103071321209012989624332),(1366,1044962121573015718),(1367,3514721),(1368,2892097),(1369,1153058409375604951),(1370,93391917921215851992055840),(1371,309519165702428384634585186336),(1372,1040450275608436886),(1373,3449173),(1374,1121520016703086742),(1375,8191327264457543041159),(1376,77380144799411771899814089),(1377,65287639638491245748404252),(1378,1711436585461653564),(1379,1153058409979486409),(1380,869296994543542434),(1381,8117540287063462060180),(1382,67101249760377172994998414),(1383,15975740591099185856544),(1384,98960409042969),(1385,8322482228),(1386,16711122996),(1387,139104864895060),(1388,16979525716),(1389,633901471333153050184327233708),(1390,16979230772),(1391,262470492037476332793191841836),(1392,11275272244),(1393,9445818439365111021737),(1394,7933005284632488460420),(1395,9445881489758954447001),(1396,756693258352181276),(1397,8560262140434176327816),(1398,3416373),(1399,9445872508949925167261),(1400,240180014732215574428498731030),(1401,2793781),(1402,3136252768095167610900),(1403,25692182716769110367436820),(1404,977391630326628438),(1405,977365239832690760),(1406,2924885),(1407,7969952819276588228755),(1408,229253879201812),(1409,9408979018054733668509),(1410,29319845709414273399390228),(1411,3514709),(1412,6641553030194527731764),(1414,8892375584755768656008),(1415,127554691555464),(1416,176479737282616),(1417,8302007728899599098006),(1418,77380587521269540660576461),(1419,8560329678483520290951),(1420,9445881489758954578080),(1421,72846562326919316090921136),(1422,77379554463061318557016224),(1423,999920078253432979),(1424,1896074823731028036),(1425,7969862734086948462728),(1426,689133764974657566),(1427,229256563884124),(1428,77380144857947019029061768),(1429,8892235973167320187016),(1430,1715904447135522836),(1431,4612100382582213353492),(1432,4612122898381125427225),(1433,3121509),(1434,169882935853116),(1435,37782326334113491791937556),(1436,14020088508101866258492),(1437,1711436584387518493),(1438,7969952819276588228756),(1439,1445688469493293076),(1440,5172611206156221633643797888123037),(1441,7969898751338826875025),(1442,37783101313563761207443516),(1443,4612172464368527114300),(1444,68725181423645),(1445,9482747966750613733440),(1446,19647332235249631598215188),(1447,7969714102104837128325),(1448,9371914347487110922366),(1449,1153058409174204585),(1450,139648177987608),(1451,77380661164101506740494489),(1452,5497692734500429561909),(1453,711652310518341665),(1454,37782916796570231319560221),(1455,3449161),(1456,17281931571695996191091094772619878421),(1457,257520848090832965900962103304),(1458,11806641322452408827960),(1459,229256563753020),(1460,194072191664188),(1461,4612122918174146920480),(1462,229256563884092),(1463,71636566447463096423882820),(1464,12581147876616525348872),(1465,75263048623324056102576276),(1466,231453372358724),(1467,194069977014340),(1468,1139531116677685405),(1469,37783101282031965672218649),(1470,9445818464106941358256),(1471,1139514621251829917),(1472,229254349103172),(1473,563000536661000252),(1474,117657945169944),(1475,12987016787981905764384),(1476,14362771508),(1477,8412616123095850721344),(1478,12080308276),(1479,4612122919274463854624),(1480,136903559659604),(1481,77378373754332164943773841),(1482,176480005750844),(1483,18135953568264067204956180),(1484,1531292598487195668),(1485,37782916652441848634540064),(1486,16107167856),(1487,1376383),(1488,3514697),(1489,111225344864159682556985361),(1490,17047691348),(1491,139652339056695),(1492,9445602257235269116061),(1493,12987016787982039638033),(1494,1040449724777824310),(1495,4612172460519162552345),(1496,77077212197062438848536726),(1497,139650056773684),(1498,17047126068),(1499,1531279404817883209),(1500,12080635956),(1502,7140042078631990643846256572203040),(1503,3121493),(1504,19647332235249631598247968),(1505,77380661164111952100982929),(1506,99136086640974748803276808),(1507,37782326446708430479990809),(1508,8412616116498780954676),(1509,563009333223923732),(1510,563000536660934676),(1511,4612122914324849532953),(1512,4612100385330992422932),(1513,1026930671908069430),(1514,11806713380046446723104),(1515,4612100396326712680473),(1516,16912449623),(1517,62870599741582824055120008),(1518,66497856896837421320347788),(1519,11363577185613537116185),(1520,3547445),(1521,1711436585461653596),(1522,17281931566742120413765248071967703065),(1523,99136086627470547662479430),(1524,3579091739247865233428),(1525,34155733486841473699938324),(1526,99136086640987943144570948),(1527,563009333559468052),(1528,4612194980717128228884),(1529,13134590744420476887108),(1530,41210733388109899868707539066578862216),(1531,17047404630),(1532,15301861476),(1533,1445724207111176252),(1534,279807698323500492044639010848),(1535,16644374583),(1536,105565196328985),(1537,15348159487672958091272),(1538,1157562001888608368),(1539,1531292598890307652),(1540,139654687867004),(1541,2695449),(1542,7969808679346279424133),(1543,1148538865956675741),(1544,10330793705214771929108),(1546,900799097895395409),(1547,19647332235249631598346260),(1548,10367362937489166041120),(1549,756683907134595081),(1550,1265564827779727392),(1551,240188175866946180767973277704),(1552,186930197864468),(1553,1265562078530797588),(1554,154487088513044),(1555,67102393472023290916814995),(1556,16913186940),(1557,14362337334),(1558,279796514173050885457527865361),(1559,2150098845719631791801134055735300),(1560,176480005619772),(1561,27808430049848174638710804),(1562,45640344274198570702413844),(1563,154487558414356),(1564,1711436585461260333),(1565,11843061914494528831508),(1566,160950945523554989120541605908),(1567,1376343),(1568,472918787079029052231194509337),(1569,702614874425565238),(1570,86867257270295),(1571,16107044951),(1572,1013428677844263110),(1573,1753215),(1574,1753256),(1575,14362673207),(1576,972865490711117959),(1577,314474552304843223513531080736),(1578,37783101264017566357487648),(1579,84626873647068671813681157),(1580,1013430327178879174),(1581,1711436585125814325),(1582,2109568691251538389290972765929480),(1583,84626873647068671813795859),(1584,1148548761762881695),(1585,9187383865151929393300),(1586,1927573629621936148),(1587,39881383643390443131807643919503704200),(1588,34155733486830477845659665),(1589,16711483516),(1590,869298643609600157),(1591,4868332964281059952614886513688712),(1592,29319845709414272392757277),(1594,77379554359460933263442077),(1595,1153058409375522969),(1596,42540407589477549259031706479166587036),(1597,117661971939383),(1598,11363577188362450542617),(1599,1148541614534877334),(1600,140204444623079),(1601,7969961813278951940243),(1602,12581242467603137863709),(1603,77379554463065167451390111),(1604,77380144799408473029337248),(1605,77380144799408472357863581),(1606,77379554476576516559077533),(1607,7969898751339095335045),(1608,1153058409979633880),(1609,1121528813870391512),(1610,77379665039883584414122000),(1611,9445800424966467199136),(1612,77075699505508196780597405),(1613,1013431976379195542),(1614,103366240837765),(1615,841874186793285181288087486549),(1616,127558852092039),(1617,5213094309532466471032427897823368),(1618,99136086640974748669124625),(1619,15436415031),(1620,8301994206003068993669),(1621,77380144857962415681773744),(1622,67102393539577835217404049),(1623,515043811359164435578936770705),(1624,1711436583582269469),(1625,14020088505352013185053),(1626,140202632265839),(1627,19647258430257288647573536),(1628,72846082459336082153635976),(1629,1139516821281816738),(1630,1531292598487392285),(1631,2535581005434108737882547497992209),(1632,9445881511752878506183),(1633,106389641527147772022104089),(1634,1134992872366907446),(1635,9298194926832661831741),(1636,140754602934335),(1637,9445818439364506919072),(1638,77380661294708645384437919),(1639,9298185943824139460677),(1640,111225344855152483302383633),(1641,7047444454062500708488),(1642,139653412798519),(1643,102762421323924269040902169),(1644,99136086640987943144554504),(1645,227806659411186194648897060872),(1646,29319587378422851043532808),(1647,869296994543485073),(1648,14647012062339038109700),(1649,123314603042287727034376258),(1650,12986944727639021322271),(1651,3023129),(1652,968373436358566035),(1653,9150454357554480742416),(1654,1531277205324406809),(1655,869299739899117598),(1656,12986944727088862855199),(1657,84627943571735746252578835),(1658,77078171589914098054824056),(1659,227806658968459833280643145748),(1660,1148557007630377119),(1661,725166955476254736),(1662,1148536666665377993),(1663,17047535742),(1664,9150589481488032718968),(1665,136354877923448),(1666,9150553444994096554104),(1667,77380550582729448008679454),(1668,9371959419221405409406),(1669,5903647236803349586055),(1670,1148557008100139198),(1671,53199119357155448965939336),(1672,6383334645262242160775),(1673,12987016787981905797152),(1674,1531292599292960788),(1675,869283249304879120),(1676,8191327264457543114887),(1677,12987070831176964505632),(1678,114857251049340192068108348),(1679,15385147569556574478372),(1680,8818336396986193051784),(1681,7969961827575153287318),(1682,9150553421901131186296),(1683,72845344589573134576918664),(1684,1040453574210543817),(1685,999917329072070806),(1686,1148557009375576286),(1687,1148557009375445182),(1688,208915598762076),(1689,7708107968795103761109580081635360),(1690,1711436584052072507),(1691,1144031963700273247),(1692,8228216236355917185054),(1693,84627943571735745849860101),(1694,3088665),(1695,9298163434072474353694),(1696,77380661380308928101482672),(1697,36573843218329037118275592),(1698,9445881516150925017278),(1699,1071984270166909129),(1700,1148550411634532553),(1701,881451090740431394915691765796),(1702,96718677547955176494858271),(1703,99135754568056224505602065),(1704,1531274456545304595),(1705,631425591512805177070622081214),(1706,1040449725718405270),(1707,999917878962077719),(1708,36573843258876829008003104),(1709,999917325984645255),(1710,9371815281487770419216),(1711,2080889),(1712,72845418376549429549342860),(1713,65894390187793823386845316),(1714,1085495069048594558),(1715,9187163149183272787992),(1716,1148550411701772486),(1717,16912449657),(1718,12986944727637813633041),(1719,15975132587005468393480),(1720,17281586718731998022265428224231284744),(1721,9408924967160811716770),(1722,2109568691251464602314677927723016),(1723,77078356138428975969476770),(1724,1040453574143418569),(1725,41209272787183186882486129329675902996),(1726,72846304000439192561197192),(1727,9150670547930928717944),(1728,4612122919272316141597),(1729,1153061708514517214),(1730,1148554810352263390),(1731,9445881505701604638879),(1732,139654620708919),(1733,37782916652445147639250976),(1734,8228216247351033626654),(1735,8228216240753963761694),(1736,1148557009912316094),(1737,111225787599528250737033264),(1738,8855446076609772716231),(1739,12987070831177568526368),(1740,1085473625552068770),(1741,9445602263833278390417),(1742,122060219670551),(1743,309519165960714329613964541969),(1744,240188780329855988082560630792),(1745,1134960438653132854),(1746,1040450275608019079),(1747,1878069770600489028),(1748,869294244891959444),(1749,84626873647068122326442006),(1750,70125667467949770584162437),(1751,17047683192),(1752,972895730905194655),(1753,574473094970082794893887996036),(1754,574473094970082798742581878982),(1755,2535581007550171788193751384850464),(1756,1080995317645164735),(1757,9445881515601102094542),(1758,77078208514915346291171490),(1759,65289669010057028514799751),(1760,1153061708514181295),(1761,53198639737299335484866695),(1762,7895918079571503816727),(1763,37783101282034714451451940),(1764,871608923411475773052359835680),(1765,96716463916146683206115345),(1766,12986944721041146249247),(1767,15347943288499343638548),(1768,1148538315999994054),(1769,107605171312670934074556420),(1771,12544240884268098854917),(1772,1148554810150944999),(1773,1076486768202145926),(1774,1076488417469587590),(1775,1121528812863561921),(1776,12986944728737324933137),(1777,77379554490087314904653984),(1778,15436415103),(1779,17047027815),(1780,37782916828106975731023932),(1781,1884328),(1782,1035950524204638342),(1783,17047027833),(1784,7969898762884168753285),(1785,1376377),(1786,99135754586077220420763656),(1787,1035941177416278153),(1788,756692158841544836),(1789,17047535784),(1790,309519165813126863475016474677),(1791,1121523865665151129),(1792,37782658519637950900740149),(1793,14295564408),(1794,15436415063),(1795,1878056576125411401),(1796,27808430103906765410574356),(1797,309519165813126859626725482516),(1798,4612122919271846379549),(1799,77380661344274631443931270),(1800,14362673255),(1801,756692158841544807),(1802,123709487833241),(1803,36574175444404036694376480),(1804,1044961020786016365),(1805,756690505009897493),(1806,999917878962168015),(1807,1080989266169765993),(1808,9408979015304142626978),(1809,1589824000480419869),(1810,1753209),(1811,7969714102104837202053),(1812,57430433512784046031290513),(1813,1148554810352271576),(1814,756691059329900678),(1815,1121527164670107745),(1816,1535784654316535844),(1817,15436791976),(1818,5903665252851260727429),(1819,1121515618656649288),(1820,127555161366691),(1821,77380661294719090073788573),(1822,16711483476),(1823,10810269458237556883522),(1824,7139982645419444634745590923362336),(1825,37783101322570960462381136),(1826,1148554809076883646),(1827,77380144848956865694474416),(1828,12544240884268099248148),(1829,940931148534558564588303261728),(1830,9187564039927510933664),(1831,77380144799411771564171424),(1832,1531276106215890964),(1833,75263934305763913476087965),(1834,227806659411186194648897077268),(1835,9187491980684071280793),(1836,7969754636151019479173),(1837,12986944727638283100185),(1838,792726454291046533),(1839,84628386334138555909193748),(1840,96716463925153332906426393),(1841,96716463893624286150385689),(1842,12544222866020157857817),(1843,1153061708313141463),(1844,986374640124461203),(1845,1535760462040702996),(1846,9445881516150320775343),(1847,77380144799411771899830473),(1848,8117540287063193264261),(1849,76473450434700800018325649),(1850,1040449724912836774),(1851,1031427680908943508),(1852,96718677692073663508422681),(1853,1148536116774953113),(1854,4462669916623847844076646281920645),(1855,1148544913472086175),(1856,9445881514501254799550),(1857,207264116547652),(1858,11363577191111296720925),(1859,16644751480),(1860,7969862721992052097172),(1861,7969952812676565639318),(1862,70126220906306276448305288),(1863,2031830),(1864,139653010104416),(1865,96718234970215894479208465),(1866,77379554490087314904318097),(1867,237502900961340),(1868,707149264137011284),(1869,1148544913069760719),(1870,7969862720892540469396),(1871,125732454658992389506015302),(1872,12986944728738600050713),(1873,711654512695975969),(1874,1148554809748234456),(1875,77379554490089513994952861),(1876,1144046262788145329),(1877,77380661308242536426627217),(1878,122060287959175),(1879,1026923530653311108),(1880,711647912471830561),(1881,8191327264457945718919),(1882,96717644530285399425548319),(1883,93091900179186579986096153),(1884,1148541614467588255),(1885,1040453574142976135),(1886,9445818460804647592017),(1887,118761685573767),(1888,1121523315305422983),(1889,77380661308244735986753693),(1890,1693419987324641333),(1891,84627500849877976820662289),(1892,13872496541111801094197),(1893,11363487116369903132692),(1894,11363487114170745462804),(1895,999917328668999815),(1896,68010268698602297154412704),(1897,96718751334932021088870425),(1898,1080973868241920017),(1899,968373436022988947),(1900,77380661308244735987212496),(1901,8302007728900203028615),(1902,1139534415481462938),(1903,215419702789224431900055248916),(1904,1148541614803345562),(1905,69823436013043914066174105),(1906,1153058409979510953),(1907,111225344864159680946511889),(1908,1121528813467664553),(1909,1013429776953188487),(1910,734156016010969188),(1911,131957436235919),(1912,1148554808606843033),(1913,1950091627758788644),(1914,9445746396616225054880),(1915,1148541614467629206),(1916,12987016787981436035104),(1917,77380144799411770892746909),(1918,1607840598483181641),(1919,140202833617055),(1920,169880721203220),(1921,1711436584052072493),(1922,999917878961578119),(1923,1013428677843869843),(1924,1040455223679312073),(1925,68010268423848631332905102),(1926,309519165702284252952962465840),(1927,1013429776952729733),(1928,1585320401457225760),(1929,17614238560735380151456110419145769004),(1930,1116958682648092725),(1931,9150292209824074612856),(1932,25692072022796618007052313),(1933,136904633532516),(1934,7969754636150751019143),(1935,10201538584),(1936,954848886466486293),(1937,8744747577974843482260),(1938,67103352950413652806238343),(1939,631421661064923781390836826246),(1940,1044962121572753543),(1941,106390084249006641368277023),(1942,990909029500002437),(1943,66498890031625530464845957),(1944,37783101295547712826638384),(1945,1148550411634647206),(1946,972865490711109768),(1947,84626873547985631385362440),(1948,1531332181376016404),(1949,7969961801733610045587),(1950,1153058409308422345),(1951,968391028141875336),(1952,4381493223491685054086858595696774),(1953,1148554809748234455),(1954,15089914069593136472110),(1955,96717644530288698027540505),(1956,1711436585126027349),(1957,15384967399180247408665),(1958,15975263209538684624925),(1959,279807395833728110513388732462),(1960,7969714099905612619911),(1961,8302003224201131188381),(1962,12544348975607361216585),(1963,462799306878925532512718438117670727499780),(1964,68010268698602296885616785),(1965,1711436585126060123),(1966,1711436585125765173),(1967,96718234826099057001693229),(1968,96718677764131257546375213),(1969,12986944723789992796192),(1970,2555858464788871334371309776289822),(1971,12101532538946816909380),(1972,119989023840511190087385094),(1973,13577312602189103489072),(1974,1148557008301703358),(1975,14610298723676822274079),(1976,66498484090646673965162644),(1977,9408979015306290380975),(1978,869283249036984348),(1979,981897982156111924),(1980,14905446628856175190060),(1981,119860593524790),(1982,1135026966690889852),(1983,1035947774888738918),(1984,9408708777335999340706),(1985,77380661164108104280064160),(1986,77380661164111952772087968),(1987,77380661164111952570761376),(1988,1335350),(1989,119860593524904),(1990,52896740328292604724740232),(1991,77078356066349937293803673),(1992,1148522919883980959),(1993,684593876228808725),(1994,810731501515096085),(1995,59243416400319521383055493),(1996,14020088505352482988085),(1997,14905446628856040955950),(1998,756690507694350397),(1999,8264952076524132671509),(2000,810733705034899477),(2001,7969754636150751002769),(2003,53199193144132843315757192),(2004,84626873552489231146950663),(2005,8264848494286016135264),(2006,6420241645857945133211),(2007,626464157218677831915835392145),(2008,17614096554156082120668585983861948447),(2009,1153061707239252167),(2010,981897982155915292),(2011,11806776492014082392096),(2012,77378373745318368619258013),(2013,15089819494548301324294),(2014,77380144799411771899764896),(2015,126454038732824),(2016,70126110063690805182537894),(2017,563009332753899549),(2018,126455917502516),(2019,9150287705672744869909),(2020,1035908187637710935),(2021,126455917830196),(2022,9187527986387922968628),(2023,1153058408905646249),(2024,9150296695278269636637),(2025,140200484135007),(2026,15384967399179978973213),(2027,1148554809278275753),(2028,1085495069048692902),(2029,9150598491985956544632),(2030,9150598490336890331256),(2031,77380144799410672119316625),(2032,2031703),(2033,7121298999746992775313),(2034,1121528813937500376),(2035,1148554809680715945),(2036,9297920205609078169724),(2037,3023169),(2038,1589826199973699657),(2039,1482839),(2040,69519728665474377203105925),(2041,13422485576),(2042,17046364214),(2043,837766848812695697),(2044,1884247),(2045,1153058409308422313),(2046,309514329408669435185888149524),(2047,9482747976646218530880),(2048,37783101295547712826679369),(2049,13613989894462047125536),(2050,1148554809076883615),(2051,712756),(2052,1531270603892400133),(2053,96718234826099056733184032),(2054,9335128966624020021405),(2055,2292169798806289161905283971317777),(2056,1121528813467279513),(2057,1148557008704381135),(2058,9408956494009484279928),(2059,1153058407294771353),(2060,7969700589106596290696),(2061,12581062299976127127581),(2062,84627500849874128328622087),(2063,8560325171035266678918),(2064,574473699433001609407595872390),(2065,631421964071222995437049077910),(2066,74961702832839809687953528),(2067,1121524411662123080),(2068,240188175866986728559863005216),(2069,126456723136576),(2070,139653413339200),(2071,126458870620256),(2072,12987016787981905428497),(2073,12987016787981905371153),(2074,16644038776),(2075,77380144799410672119685280),(2076,77380144848956864352297136),(2077,1116958682111189017),(2078,574473093641755076055350427813),(2079,9408961006400438984728),(2080,96717644530287598515912721),(2081,309519165813126859626725679133),(2082,1121528806822953014),(2083,77378373691277921869865113),(2084,139104864895076),(2085,9335169517714511872120),(2086,8560194570494699405457),(2087,2072663),(2088,77380439947316950446899353),(2089,6896781868043797128414516916461588),(2090,1121515610669908022),(2091,9150666049822886010953),(2092,1044945625811280025),(2093,1044928033221836824),(2094,981897982156275784),(2095,1139542655241101366),(2096,8264843959344669401113),(2097,633901772789696058665725083805),(2098,8194885795656482901275589967519776),(2099,1153058409375408281),(2100,1148538315932745878),(2101,84627500890423567606513681),(2102,12544276920213017632788),(2103,9335169525954070257737),(2104,84627205701971148200394772),(2105,77380661308242536359862432),(2106,702645111263600673),(2107,65287897906426778783719557),(2108,702608274738290709),(2109,7379508363184359145493),(2110,8486204891529061244949),(2111,136354877866039),(2112,1026930677478531177),(2113,13023653535211940134932),(2114,13909097250749998612500),(2115,8412417925680926089244),(2116,1139537160501665897),(2117,792310943992125014241544708113),(2118,66498779238544706290983045),(2119,67103020796430335752716433),(2120,71637415128336662732808358),(2121,139098422444056),(2122,851282595832701090),(2123,1000348642941700096957031497748),(2124,1080973869852729398),(2125,70125999545369695016329352),(2126,74961259836229473207877752),(2127,76473450434700800018342033),(2128,1116998264529788953),(2129,122406432757867286043369476),(2130,67132504472680230207845412227055452185),(2131,84627500890423567606530065),(2132,8191345273908451582099),(2133,299615645240548861401681559577),(2134,756683909819277361),(2135,62870046294216368882516103),(2136,1076480171736342663),(2137,8892199931175758929992),(2138,16107118704),(2139,9150485859658302169097),(2140,80273342496855),(2141,1143997876692000821),(2142,1153058408100339881),(2143,1148554810351706214),(2144,9445881516150925041883),(2145,77379554490089514531938505),(2146,8194885795656482901274490455908384),(2147,981899631222128785),(2149,123615100264518088329838596),(2150,15089733919008555704326),(2151,126454038781976),(2152,139648178118680),(2153,1085487370991116421),(2154,15053466460350761779266),(2155,1026930677142986857),(2156,67706081587047164143501408),(2157,33853833920188962826453008),(2158,15385147562959034818633),(2159,1148541614467653830),(2160,1148550411634614494),(2161,314474552895139031673011953689),(2162,1013431976379195590),(2163,14020390286112150356075),(2164,309519165813126859627061223453),(2165,84627943571747291191779350),(2166,1121527164602753222),(2167,77380144655278989490012314),(2168,106389051208812818512216095),(2169,126458065313876),(2170,12986944728737795022865),(2171,1148554810352140457),(2172,77078356133924276428062926),(2173,11843318662559812943920)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722931,get4 s2722931 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722931 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bdc13a86bd0cb9 0x13bc065832d02ee 0x864107841b1dba 0x32415082cd099a) (w 0x72c2dd843d0882 0x3260d8854d0b7e 0xce4150c6b51401 0x2802166c0c9209e)) (q (w 0x32482786b504fa 0x404449c441b859a 0x324c6d744c79402 0x133426389a91b06) (w 0x32416682150836 0x16fc21e8441209e 0x2b62064c54d0b76 0x13346c189f30d92))) (q (q (w 0xce410a89a90d7e 0x16fc2dd843d0882 0x2782166c0c90a9a 0x32435f83398d9a) (w 0xb360648ad9059a 0x16fc19684ef0671 0x153435f8ad90a5a 0x9f419c432d8192)) (q (w 0x32416686bf15b2 0x32c27789e084fb 0x1c220bbc1770d9a 0x1a744f98823159e) (w 0x8444c782d30d92 0x9f4445832102ee 0x1bdc31e865d04ea 0x2b7429689b7065a)))) (q (q (q (w 0x218c4f686bd15b2 0xb3426084c30d7e 0x72c24781b10192 0x153421e85bf0b76) (w 0x5046ce84108193 0x20c441787711742 0x43c089874c82ef 0x1b3c4b941b1886e)) (q (w 0xb365798a3084fb 0x1954196c3610ded 0x106e8278a008673 0x131e4318065139d) (w 0x430a32ac3f109d9 0x340c51e465d8b0e 0x26de1e785d0935b 0x19562c384ff0ca9))) (q (q (w 0x378a4fdcc1b1269 0x151a567c4ff0b0e 0x28a47bf83c91ac6 0x13fc00780130012) (w 0x11ec007840295bb 0x24b435a8bfe9617 0x304e2c38e949777 0x260a639c6cf1b11)) (q (w 0x1ad4639cc731abe 0x324e5dd82771f1e 0x322681c6d51089 0x1b3c4904d9d8b02) (w 0x140c3728cbb11e2 0x1b9610b872d0d6a 0x111c4528f8f1abd 0x367435a8c930dca))))) (q (q (q (q (w 0x1b962818bbb0e5a 0x170a5ddd07f1305 0x161c10b872d1c3a 0x40d2372c5030dca) (w 0x357c51e4c938d92 0x3756001812c9977 0x38c0a1801f09b9 0x1fe455188030ee2)) (q (w 0x3a562a88c0e9bc7 0x3b7633f83fb0bc9 0x3e3e0a0801b0279 0x392e7258d350f29) (w 0x3db27d2c6cb1411 0x15c7994f6d8b12 0xb2c3ed50c38f62 0xf2c27647db8592))) (q (q (w 0x3c361bd8f0ca193 0x29742dd852f1f31 0xe7c3ac87b9091e 0x20942c487191992) (w 0x3326280863f1e1a 0x3c3629c86c70fe9 0x10287ed04f12e9 0x31b445950ff867e)) (q (w 0x2d8e2508b62a203 0x1a4a881c6d113e5 0x31b41dd46378c6e 0x140477451058422) (w 0x436603e90d8a20f 0x18b2884c6271619 0x97413082ef0d8a 0x442e11485e88c5b)))) (q (q (q (w 0x3dda886c90707ea 0x419a887c5990b26 0xbbc71c50678c4a 0x22473a901ea223) (w 0x8a411388e90c56 0x20c17a5113801a 0x34139825f203e 0x445613b8229044e)) (q (w 0x208c48587c12081 0x441698ee71992 0xd04188800d000e 0x2c940ae50418bfe) (w 0xe7c1d383790396 0xb1c34a88230f82 0x4104429826b0106 0x142427085ff0c7e))) (q (q (w 0x3400388450622 0x243a820c3410022 0x1c3ea90410d6e 0x1ad44928011001a) (w 0x445e87b87d4a083 0x3400390411066 0x445a820c5090022 0x445e00680070022)) (q (w 0x294c73d89b71205 0x1a741bc8819118e 0x3324485849f0eb2 0xc4400680070022) (w 0x1d6631f85f90682 0x9ae16382d304d5 0x1d6488a8621121d 0x2474474826b0bba)))))) (q (q (q (q (q (w 0x23e44228925222e 0x444c3ec86b50d76 0x1c00888010a12 0x185c2f3426b801a) (w 0x198c474826b1226 0x8a435d88f92082 0x1c88987d91002 0x24a2135c011001a)) (q (w 0x9ae13588f10daa 0x2492310c6170fa9 0x1b5c48347598d6a 0xd041cf48c784d6) (w 0x332631f8b949253 0x231e49088c710f5 0x4162820d0170fa9 0x8a400684010c2e))) (q (q (w 0x9ac46389130faa 0x1c008887b1242 0x443ea426b801a 0x170a463c00d000e) (w 0x1b3c42250598a06 0x1136228844ca227 0x299a228c1dd06fd 0x4488951158b12)) (q (w 0x1f5288bc00d000e 0xfb420551198c32 0x3b462ad8ed087db 0x9aa7b4c0d91ed1) (w 0x1cc4833426ba22e 0x446e36c8f88a0cf 0x169a88ec6c111d9 0x162482c511f8af6)))) (q (q (q (w 0x1b6445750598e42 0x400e8018848a243 0x179a1bac57106e9 0x1ad449051238c42) (w 0x449e35c87f4a24b 0x10043ea51298a72 0x25fe29c897ea257 0x44b688b86b71241)) (q (w 0x27124bfc49f12fd 0x4435c912f8d9e 0x44c67c4800d000e 0x23a2899d04f120d) (w 0x104c163805b04ba 0x18fc3e388190d3a 0x127c114822721ba 0x44c448183cf0bfe))) (q (q (w 0x1c00887d70eb2 0x1c008912f001a 0x1d668968f89001a 0x1b9a7c4c6cd1389) (w 0x18542f485e71372 0x8a4135911b1226 0x39488e49b984ee 0x446688c910ca23b)) (q (w 0x23fc36686cb1226 0x4400389c50eb2 0x14cc376512d801a 0x44d631e86eea263) (w 0xbd2842d0850dbd 0x44de1308e39010e 0x249435b863f0fad 0x44b400680070022))))) (q (q (q (q (w 0x89c1399136a273 0x240a139c2770452 0x1ae425281ed1b6e 0x38e404382c710a6) (w 0x44e4463862b04c2 0x1c00886b5124a 0x23fc1148227001a 0x26e26dbd12d0eb2)) (q (w 0x44b46db887b0a3a 0x26e6345875911fe 0xe644dc85ef04e5 0x1f54345875911fe) (w 0x9ce00680070022 0x198420e871b0dcd 0x23a471785e9161e 0x1adc3eb85f11226))) (q (q (w 0x26e42f7827311ea 0x1a2c3ac88ff225a 0x8a400680070022 0x1ccc7e7427384ee) (w 0x1d662c48c9a883b 0x179c2f48ea50cc1 0x140413b82290d16 0x16fa4dcc2731216)) (q (w 0x18844dc4b0f88ae 0x26e600680070022 0x1c6433086212215 0x9cc48582770d16) (w 0x9de00680070022 0x26e44638aa10801 0x9de006822904ee 0x8a413b85172255)))) (q (q (q (w 0x1c00882731216 0x8a489189b9001a 0x9ce00680070022 0x3400380112241) (w 0x441398277908a 0x16fa139c00d000e 0x2712200c5810a96 0x440038273222e)) (q (w 0x7ac1d34273801a 0x3e46d4462185a6 0x21ee113887b04d6 0x231e2aa854b088d) (w 0x1f32485c6cb115d 0x140427649b98986 0x36de36489c49b53 0x2c4e28181251625))) (q (q (w 0x271271cc6c91049 0xf2c6d4910ba226 0x340c412512184e6 0x448689085892247) (w 0x16742848db71049 0x9cc1e584f509e2 0x77444b88d1164a 0x11148908a0b03de)) (q (w 0x1384139843b087e 0x44ae2ce84f4a243 0x3de2592c8d1164a 0x26da896d0c50686) (w 0x205436287d70c7e 0x39447c836f1eda 0x4214182882714a6 0x180c77b810d0646))))))) (q (q (q (q (q (q (w 0x36a44e290df0fb2 0x432428188872242 0xf2c2c490e50fea 0xcdc40a513784e6) (w 0xb2c19987950cce 0x44dc1d283a105a2 0x17c4298745041e 0x1f043b8814100ca)) (q (w 0x35407188311f6a 0x421418280cf01be 0x140c30188870646 0x4343ec89c50fea) (w 0x437c6d490e52192 0xf0c3e885891dee 0x10ec21f83cb088a 0x2292333d12104e6))) (q (q (w 0x1ad488548538d6a 0x214e88988529def 0x22927dac6bb11f1 0x111421f91130d76) (w 0x1fd289bc2730876 0x142427d8887179e 0x15bc89485aaa273 0x1efc557913909da)) (q (w 0x44dc47c83410742 0x199c50591210796 0x444c4528ef7102a 0x9cc21d8445087e) (w 0x3ed418888449def 0x10fc88988a51dee 0x3bde13984450876 0x397c0a080d52145)))) (q (q (q (w 0x200c48a87711ef2 0x1f643fa8b871bc6 0xf0c3e8850509f6 0x10fc3338a0b2242) (w 0x432408684450876 0x13d40928887062e 0x234413983cb0b3a 0x3c348978ef706f2)) (q (w 0x10ec21f86671416 0x44ba1e1c273088a 0x16741e188151b22 0x3bdc1b7837911a2) (w 0x44e489743c3908a 0xde4468859d2192 0x10fc3338a0b108a 0x3bdc13984450876))) (q (q (w 0x4212333c3c311f2 0x1f5c3fa85fd01ca 0x1ad44e286bd0d7e 0x199c40a9121021a) (w 0xf0e1e188f9063a 0x167446883791089 0x9cc1e583c309ea 0xde459243c39dee)) (q (w 0x9cc27083cb108a 0xf0c44345fd9dee 0x1d2a1e1d1230bfa 0x23e22fec0d501c6) (w 0xaf434446678d8a 0x31b23e8c5e90bca 0x75c8754b258146 0x405c4bf87d89b23))))) (q (q (q (q (w 0x1fd435b87d7011a 0x1c6c35a86b9102a 0x16245059113114a 0x10fc1e1899b0ade) (w 0x2094139843b088a 0x142488547d99a06 0x9cc1e587d909da 0x199e19086668fb3)) (q (w 0x10fc33386b71149 0x221c139843b088a 0x4dc2d846678fb2 0x43743e387f919b2) (w 0xf3c2ff849f0a72 0x1ad419089c49def 0x3bdc40a86c111f2 0x199c3eb87d9110e))) (q (q (w 0xc8436388f88ccf 0x2112786c6b9138a 0x2a840464fb58636 0x3ed4452871b0a0a) (w 0x3c343fa866720ba 0x340c41287d9110e 0x111421f83c31336 0x2712333c2730876)) (q (w 0xf2c2c48da91f6a 0x3c343338a0a9e1b 0x111421f87d9110e 0x340c41282730876) (w 0x75c08a8a488ccf 0x1f662b7859d11a2 0x13d472283910259 0x23e440a88450fb2)))) (q (q (q (w 0x199c1e586bb0d6a 0x209409886b90fea 0x10fc1e1899b1a06 0x199e139843b088a) (w 0x41723ecc5891b51 0x1f5c2b7897f2082 0x205435b90c90fea 0x225c35a85090d72)) (q (w 0x1c6c3ec8a0b0cce 0x10fc1e1899b0796 0x2094139843b088a 0x27f2333d10b1a06) (w 0x10ec21f86672172 0x2092333c273088a 0x437474f48978da2 0xbf437748d1893e))) (q (q (w 0x294c52e8a310bb2 0x3ab22ecc3cf1546 0x1604756499b8b0e 0x282e10b8a8a93fb) (w 0xdaa524c0e5172d 0xdae1958271071e 0x3b0a064c7130191 0x243334a8b8e32)) (q (w 0x3bac0098a299452 0x17142c18d03896a 0x145c38c85bf1dea 0x1be03790ae9d3f) (w 0x36d2761c0e51dbd 0x2c5a76fc61507e6 0x14f42d84b1780da 0xfec33b4eeb8932)))))) (q (q (q (q (q (w 0x30424080b68cef 0x2f027dac20d1e1b 0x3bcc4064bc18682 0x13b2779c63f0ba6) (w 0x209a244c5e50912 0x1140a04b27964e 0x1544004404580be 0xfec62450418abe)) (q (w 0x41762c084ee9893 0x272851c555206d 0x7cc14e409d8532 0x65c41c819e853b) (w 0xd140f283a69073 0x12bc39785ba83cb 0x174c080880ca15f 0xfd42a341018c7e))) (q (q (w 0x98475f901e8a8f 0x3afe35a9048901b 0x3502824c6d11449 0x48427850b98e3a) (w 0x448e19186dea243 0x358e6b183f10011 0x1f4421c847f1dbd 0x115c7bb5129a1da)) (q (w 0x24aa23ec52708fa 0x12c47bb512fa022 0x156c73e5137897a 0x39644544e7d887a) (w 0xde41d181cb039e 0x256470a88cb129a 0x8540af51398da6 0xb4c13288570062)))) (q (q (q (w 0x44e289dc07d058e 0x18fc37788410f82 0x82c72c5139a276 0x146c4959139137a) (w 0x37fc4a786b712ba 0x3a944b4513995aa 0x258a752c51b2272 0x55a752cea5225e)) (q (w 0xb0c055513981ee 0x2fee5fd81e48587 0x44ee752862b1255 0x25642c48e0f0fb1) (w 0x3a940018719200e 0x3f347524e0fa276 0x383e4958e0f12d2 0x3a964b485891711))) (q (q (w 0x3a9289dc8ef12a9 0x3f346ff4ea59772 0x1b9c2f7869c9f9b 0x151437a883d103a) (w 0x1ad44b3863f137a 0x123c42b88a905a6 0x16ec4a782150416 0x257428d8e570b7e)) (q (w 0x255c4b18ea50d6e 0x2074550913a9caf 0x1bd45fd883d011a 0x215c45489bd05a6) (w 0x168c58482150416 0x1adc4ae863f0a36 0x18fc1698a709613 0x123c2f7896312ba))))) (q (q (q (q (w 0x36e430a84cc94e3 0x1b9c3828e4508fe 0x3f344954e458a36 0x29c44a78e4512d2) (w 0x146c37386b710ae 0x14bc584905108ae 0x29c672b8ea512c6 0x255c35b8a6d12b9)) (q (w 0x414453884c312aa 0x258c72b852f1612 0x1ae435a89671d4a 0x29c609088f892cf) (w 0x29c24b3d12f12cd 0x3a9435484ef024e 0x1c644b4851b1c1e 0xb0413f46a992ce))) (q (q (w 0x29c636c895e92cf 0x41aa584cfcb12d1 0x432260ec4a1183a 0x383e277812b0252) (w 0x3dda179c20d05e5 0x44da722c4af0976 0x395e2df85c50b02 0x153c609855b1eed)) (q (w 0x335a72bc20f1cae 0x26f42a286f3177e 0x246442b8e571152 0x2efe3998e668de7) (w 0x395e25181d31ae9 0x399e38c8ffb1255 0x13b41f883f51b75 0x13fc38c8ea58b12)))) (q (q (q (w 0x44be35b895c9f9b 0x399c2768ead1bb5 0x2efe2808bbf0b12 0x2efe5df841d1255) (w 0x1acc358829f12cd 0x14045c449678656 0x399e2ff912e9bb7 0x3fec5848bbf1711)) (q (w 0x2c260468ddb0e66 0x376e1e083331705 0x2a8c31e87f91779 0x72c1e784d51496) (w 0x18f44db4a4b9bb6 0x1f9424788090d66 0x21fc73281e317ca 0xf3c80389590a12))) (q (q (w 0x1ae44ae89570bea 0x150431386e70d6e 0x14e45254bbd95aa 0x1ae44ae8957079e) (w 0x1cc431382ef0d6e 0x292e56a8b0912b6 0x2564465812509e9 0x15bc2be83eb10fe)) (q (w 0x25fc4688ef7200e 0x1adc35c895d12ae 0x14e45364ddb95aa 0x292c6ed89629ccb) (w 0x292e4b28b0912b6 0x2c244ad897f0525 0xa4e56a86b712ba 0x75c42b84a117c9)))))))) (q (q (q (q (q (q (q (w 0x2ea45a088cb05e6 0x189c4768bbd1152 0x2c244ad853905de 0x21fc2038bc915aa) (w 0x255c80389590a12 0x32044af85f50d72 0x43dc38d86b712ba 0x18f477e89b6977b)) (q (w 0x16a26edc5f50d66 0x1f1c3fc8413026e 0x2a8c5b08e489def 0x21fc6ed848f1dee) (w 0x401c5e489590a12 0x257c4ab85f50a72 0xbbc87b8c810d72 0x101c14989630c4e))) (q (q (w 0x1adc4ae8b0912b6 0x2b52149cad50e36 0x101c35b8bc91b4e 0x2024115881296c3) (w 0x1f9489dd1091def 0x4d45c38e4912c6 0x1fe4209805b026e 0x25742fa8b610f8e)) (q (w 0x2c244ad8ad50a72 0x4d620386b71792 0x13b43828ead1bb9 0x4d443f85090dce) (w 0x15bc203900712b2 0x390a09ac71b0526 0x258c73387050cc6 0x257409a895f1902)))) (q (q (q (w 0x255c56a85390ade 0x2c244ad82930d72 0x258a09ac71b0d6e 0x25a409a849f177a) (w 0x2594584895b1496 0x255c2b7897e826b 0x1adc35c870512ba 0x183c717413795aa)) (q (w 0x4d609a892a8527 0x18fc525c5f10ba1 0x1414550892a9613 0x25a45c489550e36) (w 0x4d64b281351772 0x2d8629c8b690b4d 0x2a625dcc2d91255 0x2df48874a998b3a))) (q (q (w 0x19d46c28a890c1e 0x35c25dec71b11da 0x215c4a680650942 0x25545e482f30bea) (w 0x14145a0895d12ae 0xbbc35b86270d72 0x4d40eb892b21ee 0x232c5df895b0e36)) (q (w 0x2ef44af88ed1532 0x411a6b8c9651712 0x1b9c3518b199632 0x35c443f85090412) (w 0x2e244b2871b11da 0x2c661048b189ae3 0xe2c66f8d9f10ad 0x256c35c89570a72))))) (q (q (q (q (w 0x142437385ef177e 0x2e2435b895d0c7e 0xb1c56a8d7112c6 0x23b44b2871b1632) (w 0xeec15b8c6c9b3f 0x82458c8d9f0e0e 0xade4b2871b11da 0x2b5434c863f225d)) (q (w 0x44be564892a9b3f 0x20746cf86630e0d 0x215c25290330ffa 0x23b463683bb041a) (w 0xb1c6b889630e36 0x1ae44ab8ad50a72 0x2efc4ad82b710fe 0x2ee65dc89651712))) (q (q (w 0x23b45dc838b225d 0x367e2828aa09773 0x44be86e87f9170d 0x14e40eb8d9f12aa) (w 0x2ea44ae89571196 0x2ee449586b70d72 0x35c44b182b710fe 0x23b45c48bbf12b6)) (q (w 0xade4b2871b15aa 0x399c7218663026d 0x257456a8541093e 0x4de35b8d9f12aa) (w 0x33743f2805b2275 0x14242fa887f19ae 0x258c5de90f712be 0x25744aa8bc9026e)))) (q (q (q (w 0x1c6c09a86b71b3e 0x22a45df895b0a82 0x2b5435c8957056e 0x15fa09ac92b12ca) (w 0x4d45c44137892a 0xade3988c90826b 0x3b92476c2711f81 0x4d45d94bb98e62)) (q (w 0x145c79e4135929a 0x324624b85a6977b 0x37426b8c6cf1299 0x122c16141898312) (w 0x122e1b981a48587 0x18c721c05f0e89 0x108c36183e69ccf 0x16c21f3c4df08aa))) (q (q (w 0x2c940e244238ada 0x29745f1456d876e 0x25742ff8f30964b 0x215c4aa82d30d6e) (w 0x391489b84a912c6 0x115c297848f1eee 0x259456a8135129e 0x3e845e64e459ae2)) (q (w 0x152c2a78957137a 0x253c354852f1c8a 0x35c44b28ad5026a 0x18546dd49bd92b6) (w 0x1b9c38286a10992 0x25944de85a30882 0x1a8623e84571ae2 0x25945e6c5091711)))))) (q (q (q (q (q (w 0x2f246d34e459ae2 0x1fe480389590a0a 0x391443f81ef1a36 0x1a8435b86b912ae) (w 0x259456a89bd091e 0x2ed46b88135129e 0x1e44322823c8d43 0xac469a86ed1e06)) (q (w 0x6b437d86d108f2 0x1fdc3c18a5d14d6 0xe042d688030ff2 0x13ec276423d8afa) (w 0x1a8435c85648563 0x26f42d186e908ae 0x11e66b8896515aa 0x365422082b10ac9))) (q (q (w 0x2ed2158c4570992 0x168c23c82b10e2e 0x11f456a86e9137a 0x2e344ac8d7112ca) (w 0x11e61fa8a708563 0xac4282894d09da 0x35c44b28b8d12b2 0x4a447c42b188fa)) (q (w 0x15960928a7a88fb 0x3aaa322cd7112c9 0xd421646a18986 0x1bee2c490f8806b) (w 0x1e4633d85991a59 0x1142303c6070ced 0x52c276467786f2 0xfc1f7414b89ea)))) (q (q (q (w 0x25921f7c40b0826 0x1fde4a686b90d9e 0x2b7a47cc04b09e1 0x4ac23e49bd8ae6) (w 0x29ae2be8ea088fb 0x344402c8fad0381 0x1660fa812b0142 0x3b1a0e0ce430fa5)) (q (w 0x31b45ee4b8d83da 0x351216fc2df19be 0x11c456f4bdd8e3e 0x337e10785bc88e3) (w 0x2aa6a2c4911b99 0xcbc15a42bf857e 0x1396272870c9ae3 0x16ec2df820f1e4d))) (q (q (w 0x2062381c7030dfe 0x18fc2ff869316da 0x36561bd8e6096db 0x82c00280f71cf9) (w 0xbc23083e49c87 0xf965518a30805f 0x2241fa86191b65 0x13c4065819688c3)) (q (w 0xfd401a49c99392 0xad201ac507044a 0x37da148c32b0522 0xad624184f1083e) (w 0x4fa037c4b900dd 0x44c617441f93f6 0x44c3a249fb821e 0x10744a44745821e))))) (q (q (q (q (w 0x20ce3338832985f 0x23626fbc2731239 0x22d2722c86703b2 0x27844ac8a030ffe) (w 0x27743ff88b09cc3 0x1ffc45f4ea1939e 0x25964f789651476 0x1b7a755c1dd2005)) (q (w 0x3e2a741c3cf1d06 0x2d1a763c54b0aaa 0x144c3c64ee58682 0x20cc308842c8a27) (w 0x10c23c6c3cb0792 0x304a781c3d5096e 0x19641964f278432 0x19660918d0a865b))) (q (q (w 0x243a685d11714a1 0x447447f86bd1462 0x17bc6b29088921f 0x243c55188272246) (w 0x247437c86bf1206 0x14cc789490384e6 0x243e78885ab0b5e 0x28c248eceeb15bd)) (q (w 0x3c4602f87890bfa 0x3c4e2a585551149 0x37da139c2731dd9 0x35946fb4eeda17e) (w 0x3cc635a841a9acb 0x37da79ed0b31bed 0x160c0644f77a222 0x18ee13a863a8193)))) (q (q (q (w 0x39ca334c2070cd1 0x85c82c4e738aba 0x197627f865c9f5b 0x151a4dcc2031371) (w 0x166470e454789fe 0x3f062b190629c3b 0x10d26fac6011be9 0x1473e44358b3e)) (q (w 0x12261fd84889cfb 0x2b724b3c29112cd 0x10e476f4add888e 0xb7e10682de9dbf) (w 0x1f6a578c31d15e1 0xd145fd426d84da 0x2fee0f68c1c8fb7 0x60260ec0651cad))) (q (q (w 0x34c4725418184da 0x8f60ee823c84db 0x2b2a580c0e51601 0x14642174d3181ea) (w 0x17cc50d45198112 0x134c5b345f3944a 0x18d48734e4b8682 0x395e38e90c08c6b)) (q (w 0x42e26e5c3431b95 0x1c847534a899512 0x416629186f09d4f 0x3f7a831c58909d9) (w 0x4647dd4fdf8e5e 0x3d8a844c1430282 0x1fc472f44998932 0x4224031805f19c2))))))) (q (q (q (q (q (q (w 0x14e40f787d3086e 0xda7b1c5370a62 0x115441c819f052e 0xc4c180403788ae) (w 0x29d61a58a74a167 0x42e6090812711ed 0xc2a305c60b1559 0x2540374aad81fa)) (q (w 0x162438985be80df 0x43062c48eaca17f 0x5fc2a287551865 0x72c7c147559112) (w 0x22c43ff875512aa 0x413c4ee88ff06a2 0x23fe7a688408eab 0x321e2c58b0f190d))) (q (q (w 0x1a127a6c6d1130d 0xff40e3848d0582 0x5ac78542c18256 0x12c42c385bc891b) (w 0x17ee35e85fa8d0b 0x5ce0b981210199 0x4132785c31f0ffd 0x7cc40b504d85da)) (q (w 0x1b6451250e78b2e 0x162427683f521f3 0x444628086d5147e 0x394166c2cd18f9) (w 0x1ae450d89f1223b 0x43e2891c9dd0d6e 0x156c7be513787f6 0x21c410785bf191a)))) (q (q (q (w 0x28dc50d85ff201e 0x44dc2018c810d6e 0x448c42f871901ca 0xfac2808ead0622) (w 0x403e2c489dd1b52 0x403c891c6b913e1 0x1b9c20c8ddca01f 0x3df462c8ead0e0a)) (q (w 0x16fc82884571c3a 0x227428085890e32 0x25248088a368833 0x2bb43dc839d05a6) (w 0xc4442f83791d0a 0x23044d088e310e2 0x82c10b81ff042a 0x1ae44f884190396))) (q (q (w 0x4444807439d913a 0x28dc2f78ca48833 0x2d4c87b86e7199e 0x36ac3b687cb1292) (w 0x14044388c2f13ba 0x268418981150e32 0x14bc67b4b538832 0x7345a982190b7e)) (q (w 0x162438c85011182 0x39420c89a10626 0x3df470e85c2839b 0x394c2a7855b0422) (w 0x2d4e2c487190a02 0x26845a981cd2245 0x377455941cd8832 0x1c143ec85011d5a))))) (q (q (q (q (w 0xe744c24b538b12 0x106456a439d95aa 0x341c0e68bbe8833 0xe7438c86f90d76) (w 0x73420c89a0839b 0x4fa0e6c39d130a 0xe760328ca51816 0x106651286d91309)) (q (w 0x28fa5dfc3111699 0x1b5451f4c2f8da2 0x30a44c281cd1b57 0x377610a8fa2839b) (w 0x36560f582d31b29 0x36d203fc07f2271 0x1a82729c42708ba 0x358a350c5170e32))) (q (q (w 0x153c2964ed19da2 0x35bc4114f7d82de 0x3e8e33a8e2e9adf 0x3502807c5970e11) (w 0x75c8424d418e3e 0x19660fd8658a223 0xac13286a71a8d 0x407a353c629203e)) (q (w 0x1a9e31486a707ea 0x29da891c25504b9 0x141c4da4a779ad6 0x48463f49b5824e) (w 0x76c2d84c7f8a06 0x1a6a89cc4a5226f 0x20bc55785a71fa6 0x2b027e9c82d103a)))) (q (q (q (w 0xb4c0f24ac18e3a 0x2d0e1098b4283cb 0x20ca89dc1ef1a35 0x5746478f3500aa) (w 0x14e43fb8956a27b 0xf761ee84de8fef 0x256289fc5fd09ad 0x45064959007220e)) (q (w 0x255c4ae863f0de5 0x4d44a786b90d6e 0x1404354887f0dba 0x45044b1900712b2) (w 0x2a844aa46a995aa 0x401c4ac85010d52 0x1c645da46a99256 0x11642ed46a98d52))) (q (q (w 0x298e0ee8a628de7 0x21c803c8a314e1 0x255c29c8c6910ae 0x256c56a83170d72) (w 0x4d44a783790d52 0x95413151418dba 0xf5c123828f04e2 0x10bc218880d07ee)) (q (w 0xf5e31580891146 0x36b28a1c47d09dd 0x16744b44dad8102 0xfd44af86d12286) (w 0x36b423ec47d09e2 0xf5c43f91411196 0x1f6a1ebc6b70c56 0x27244ab88a90a72)))))) (q (q (q (q (q (w 0x87c1e183170d72 0x2bac044807510fe 0x1aa44ad847d08f2 0x1adc4ae863f0c56) (w 0xb4c22d82b115aa 0x253c1eb84b910ae 0x401a10fc6dd026a 0x1f4210fc21f0102)) (q (w 0xfd424484ed221e 0x87c538868b0c56 0x258c87b8bb2843f 0x44b4805421f843e) (w 0x17c733874b04da 0x297472f814101aa 0x200c3fc87c10ee2 0x2b52158c317170e))) (q (q (w 0xf5e354895b0fee 0x13b210fc21f1299 0x25fc468856f07d6 0x1c5c3ee89a888f3) (w 0x253436a89691902 0x1adc4ae847912c6 0x87c4aa86b912ae 0x11f656a86a912b6)) (q (w 0x232c3edcfed1e55 0x1b7409a894f0b3a 0x255c35b895d07ae 0x256c10f89550d72) (w 0x11f42b78ad50d52 0x3d0210fc94d1766 0x24aa23ec3f7010a 0x91a10fcb89043e)))) (q (q (q (w 0x98c130828f0062 0x2ce315891f0166 0x7a41a285412051 0x1f765e6821e851f) (w 0x3d1a3fbc7f90931 0x33843ca82cb06ee 0x1f0448a8de30562 0x1fe452e8d351006)) (q (w 0x253456881ef170e 0x255c5da8c8112c6 0x25845c484fb07ae 0x255410f8ad512a2) (w 0x253c354895b10fe 0x255a158c6dd026a 0x2b5427d83d7225e 0x1aa44ad81ef043e))) (q (q (w 0x22a636e8135129e 0x1fda158c7dd0561 0xac47e547f791e6 0x23461588fc49197) (w 0x376a48fcb772275 0x215c495862705e2 0x1c5c48f848f0942 0x22a44ab89631792)) (q (w 0x23444ac84fb07ae 0x21fc10f88cb12d2 0x253c354895b0fba 0x257456a86dd026a) (w 0x1adc158895f12aa 0x4d42828b88826b 0x34f48534135843e 0x396a10fc9bb060a))))) (q (q (q (q (w 0x44c7dd42b18a82 0x1f4c73381430282 0x12646a28cf3086e 0x3dc83b43d799e2) (w 0x1f761bb87488d53 0x2d5a42bcdc91ec5 0x75c1eb487f8e3e 0x126024825487af)) (q (w 0x337a454c1192039 0x11046dd48cb8aae 0x247e27f8ed091a3 0x358a09ac1350c89) (w 0x328c13d4645888e 0x244648881349257 0x4d22c6c58d1f79 0x1844544427b84f6))) (q (q (w 0x1b1409a494d8982 0xcfc55a83008d8b 0xd7409a494f81d2 0x407c02b842c86bb) (w 0x37f411583cd04c2 0x4d429c83411de6 0x1ae435d89f513c2 0x24e4044862b1fae)) (q (w 0x1ad450185dd0be2 0x2be435b89f7140a 0x1f045b249519402 0x1bd4059884118c6) (w 0x27d449c85390112 0x1b9c09a87190682 0x1ae430a89e10d76 0x27dc31f895113f2)))) (q (q (q (w 0x281435a8a030d6e 0x22d24a8caf91402 0x2cc5b986f511fe 0xde44fa88d70a72) (w 0xc4450289511fae 0xd0435c89e10112 0x1aec09a86b51406 0x18fc36a8a0115f2)) (q (w 0x28042e386b51406 0x27f44cd800e91ff 0x100627b840092a3 0x2c524aac53b13e1) (w 0x3a5478749578e52 0xb7c7d349599ea6 0x38a463642df98da 0x31b24adc1f5031e))) (q (q (w 0x166467a438d871a 0x257e2aa83dc92bb 0x1a5a4b0c1271b49 0x24f44a4849f0c7e) (w 0x14e46384697928a 0x28e483389de92c7 0x25a464089d692d3 0x2bec4ec86d30dae)) (q (w 0x24d24cdc6dd0a3a 0x276439886e70c4e 0x405c4a2499b9336 0x26ee4cd90670e36) (w 0x2e72039c0730bbd 0x26ec4b4899b20ce 0x25a635d81348bbf 0x23424cdc7331779))))))))) (q (q (q (q (q (q (q (q (w 0x2a844a249bb8b26 0x141462389fe9393 0x3d441949c99392 0xbb41324a71820a) (w 0x2ad65ce8a389513 0x27264ec89c90e36 0x2cac88482b92129 0xf041958967084a)) (q (w 0xbbc7bb8aa1077e 0x3b0a568c6250e62 0x1b4c47289eb03ae 0xccc5288a7917ee) (w 0x2d840f6886295ab 0x15d47304b159086 0x30a41b782f7162a 0xe445d38cee8aeb))) (q (q (w 0x32047194b158342 0x388c2d44b2b9a6e 0x2d864f088b50a72 0x2d9676186db19dd) (w 0x2d9446a81171165 0x2c547518b2b16c2 0x30a435586630aea 0x2b541af8361053e)) (q (w 0xccc4b3848f098a 0x23431283bf0782 0x14143988ac715a2 0x3ff45ec41179bbe) (w 0x27ac0f680e5209e 0x2fdc62286d31aba 0xe26046838b0712 0x34522bac0e50f69)))) (q (q (q (w 0x39485987a7160e 0xd4c6148937125a 0xbac1c483bb0666 0x2b1c56881171b32) (w 0x45e6ef85050e62 0x45c48386db11e1 0x401208bcddf0a0a 0x75c67b42eb8b3a)) (q (w 0xe2629c80e506a7 0x45e4e4811712d1 0x25c43dac313165d 0x1cc417783c10666) (w 0x1ad44ee853901ca 0x272449a86b9139e 0x21f208bc969022e 0x177c08b888915a2))) (q (q (w 0x107443e41179392 0x25b24b3c88f1112 0x130458e8ded0096 0x12c640894a8097) (w 0x171435b8e531c9a 0x252a4b6c6250982 0x24ec726896d0b12 0x2b442218ad10e62)) (q (w 0x24d408d87548887 0x277c398850113a2 0x25b677489348eab 0x110c4e789d30eaa) (w 0x45c35c89670626 0x110e2ef89691392 0x17142c4804b1ca5 0x1304726894d0c3e))))) (q (q (q (q (w 0x1cc44bb88f120aa 0x29bc509404b8c4a 0x110c35c89710096 0x24ea025c1171392) (w 0x272408b8ad114de 0x140436989d08887 0x274c02589c912da 0x25c2025c1170886)) (q (w 0x45e06e834b2166 0x277215cc2b904a9 0x273a08bc1170d6a 0x1ad44ee86b91732) (w 0x37408b87a7160e 0x110e1898388822f 0x25c230fc57d17d1 0x27744e989cf0886))) (q (q (w 0x7dc46986b90d6a 0x12c08b88b10422 0x31342828dde822f 0x1b444fc4755822e) (w 0x1a7c5948638929b 0x312a34fc4b7084a 0x44224b3c7311b3e 0x25b60018075048e)) (q (w 0x259e08b89670ea9 0x1fa43b88905130d 0x27cc50980e51a2a 0x1ad4614841d140a) (w 0x24163988d9f217a 0x10aa12ac07504a9 0x18e44b68ded08be 0x954884829b1ae6)))) (q (q (q (w 0x1a7c84886b1057a 0x367c3128f7705de 0x320435b87311542 0x31b4807821c84ab) (w 0x294412383b921a6 0x110c4fa4247898a 0x3fe446b897513c2 0x91c14b83b90722)) (q (w 0x1aac212867d2212 0x1adc64082550d66 0x259c35a8c29120a 0x42f47bb8d9f1542) (w 0x18943aa841d05de 0x12c0e585df022e 0x2232025c2f70e62 0x2d543988d9f207e))) (q (q (w 0x21f43988d9f111a 0x12e2ef804b1112 0x1b44510411792d2 0x95608b89c8848f) (w 0x34aa212c5851ef9 0x36c482046398252 0x346431c88331ce2 0x2c7c572463989f2)) (q (w 0x155c2df469f8b26 0x1b3c51a47558422 0x164c277490584aa 0x25b62aa8aca92cf) (w 0x37c464189b51065 0x27ae62888329393 0x245a4e4c5071391 0x2602563c0ef0242)))))) (q (q (q (q (q (w 0x18bc2184905920a 0x257c797802707ea 0xf6427f84b50aaa 0x18441fa802a804f) (w 0x1974872856a9597 0x18f45e5456b8b0e 0x11041f8856a8cbb 0x149c2e2456b8872)) (q (w 0x3943d445278b86 0x18f41e6885c8f53 0x2b462c08e6e90bb 0x25b2308c6112219) (w 0x1b1c09a496d8a16 0x2b562b984368d8f 0x2ab258ac3211661 0x150445942418482))) (q (q (w 0x1c6c3444aad8a72 0x2a0462d46898e62 0x2f3c44049299252 0x2ca687d83a6963b) (w 0x27b252ac33514a9 0x2cae44c8a37179e 0x205a5aac5051d19 0xf7c00448178b2e)) (q (w 0x2d860e68a1087bf 0x3d1a2c1c5830e11 0x1de25b2c31d1876 0x138c3334b738a72) (w 0x3e545e54b77a11a 0x18fc53689710a3a 0x2dcc35b89790ef2 0x26044bb89850d76)))) (q (q (q (w 0x18fc415451d8d6a 0xf3c7f78bd91f2a 0x25cc4ba90fd0bfe 0x143428d850120aa) (w 0x1adc4bc851d0b46 0x2eb43e8450d9302 0x1b4c4ba848908f2 0x1ae44c3897712e6)) (q (w 0x3fec4c2871b0e66 0x1adc4bc86170d6a 0x1cea28ec50d1302 0x405c71784ed0dfa) (w 0xfd409a8bcf1102 0x25ac28686170d76 0x20ae4c289770a3a 0x15dc0e590311099))) (q (q (w 0x2abc059815f197a 0x20ec41f80891576 0x4d45e78f991102 0x25e431f84d10d76) (w 0x20ac4ba85390d6e 0x25ac2868981130a 0x2ce35a851d12ee 0x1ad42bbce651309)) (q (w 0x1adc4bc80b312e2 0x2ce3bc89771302 0x13667ca8bd309b1 0x44a44c383f51855) (w 0x1adc30b86b91fae 0x2d12286c0b30a1a 0x25cc31f834117a6 0x1aec35c81cd026a))))) (q (q (q (q (w 0x25e44b885ff0d6a 0x25ac059850d0d6e 0x1712059c9810a3a 0x30940a1450d897a) (w 0x20ae3e38ca48a3b 0x2b12059c0b31259 0x20fc3774b45965a 0x1bbe31f8a31160e)) (q (w 0x7325b9c3411cd5 0xfd48944b898d6a 0x44ba5cec6150a0a 0x1bf45ce4ba78a72) (w 0xfd471784ed0dce 0x22225d6c6150a0a 0x22442688bad1cca 0x277c7328a3e9767))) (q (q (w 0x2ef635c8bac976b 0x2f262ad854f0011 0x316c297863d1189 0x2f843dc88410de2) (w 0x23161a084c115da 0x30aa1c3c1d5070d 0x17744969045220e 0x38025e6c9770166)) (q (w 0x1ae44b989690a72 0x411c5a488aa97d3 0x1aec14981350cf2 0x2fa44b5873105de) (w 0x2cc44086b912e6 0x1adc4bc88f1179a 0xccc7dc4293925a 0x2cec37888cd1156)))) (q (q (q (w 0x2c1c3fc883f14d6 0xf3c07284dd1546 0x411409a89730a72 0x177439886bb0d72) (w 0x1adc4bc88f10166 0x29ae5e68293125a 0xa4c4b48bcf0ef1 0xa4e535896b179a)) (q (w 0x12ae25584b71ef5 0x2334247810d0479 0x10f42ca8db51572 0xfd44be83c50a42) (w 0x211211ec9730a72 0x168427880470252 0x12ac6be8acb1dbe 0x168c30786b7047a))) (q (q (w 0x1a2c12a896b179a 0x1414640898707ea 0x2cc149897112ea 0x14141fa84ed0d72) (w 0x8f6149897112ea 0x2cc11e8c811fe9 0xb1c01440b38c12 0xa4e35c89f2847b)) (q (w 0x2814255c6db0165 0x183e3998ffa8a43 0x24a2294c5290329 0x2874472863f06f2) (w 0x1adc35a8e15039a 0x140430789a30622 0x1de6059894b0a42 0x1bbe07283410ddd))))))) (q (q (q (q (q (q (w 0x1bbc502c6b71439 0x227c35a81cd14d7 0x140430789a30ef2 0x1de64a589df0a42) (w 0x2b2e5098bb51409 0x2abc42b47798ef2 0x206c410877116be 0x206e0f783c51046)) (q (w 0x1a4a3bcc6b50ef1 0xf3c2ff8b051036 0x3022410c1ef093e 0x1ad45654857979e) (w 0xc41e14bb58b46 0x377458b82651e6a 0x140430b8083042a 0xf0c535889e8787))) (q (q (w 0x2ed450986b5039a 0x277c29082d310e6 0xf0e3bc82c71296 0x2b2c3bcc5010c1d) (w 0x14841e189a30d6a 0x1b841e043c39296 0xc04115833304ca 0x1fa43b88be117be)) (q (w 0x227c85d80e51c92 0xadc29c8a1d0a12 0x1cc41778a3f0d6e 0x185c05985210d6a) (w 0x1b8442b89a28dc3 0x277c4a583c31472 0x21cc041901890af 0x230c06787f91ada)))) (q (q (q (w 0x14e43ff8b2f1b4e 0x1adc51f896f0682 0x215c44f85090d6a 0x148437089a30622) (w 0x28e44a580b313be 0x83c46146e18786 0x21cc29785451fbe 0x1da4583906b09ba)) (q (w 0xd0463e8a1f0f4e 0x1ad40e689a301ca 0x1de44b7889f2176 0x284c35b90110a02) (w 0x252c1e18a390dc2 0xf0e4ef85210166 0x25a2370c1151839 0x2f3c4d143c38786))) (q (q (w 0x2ef4345804b180a 0xf0c35d8135080e 0x14841e18d9f0a42 0x2eb401a86a68097) (w 0x227c044846111f6 0x1aec30a84d10096 0xd629083c30a0a 0x1dbc47281150271)) (q (w 0x21cc3d38f0703d6 0x21c63e80e5104a 0xd0444f805b00ea 0x3b8c015842f0622) (w 0x1ad468489a3147e 0xd45098f090ef2 0x185405986bb026a 0x14841e183f50a0a))))) (q (q (q (q (w 0x97a015c6b71296 0xa4a01ac24f05b2 0x41041ee402b8056 0x1efc699404b8012) (w 0xd0c3b4876f14ba 0x78c8808f8680eb 0x42c421741398396 0x2232149c42d0bd6)) (q (w 0x1b5401543c38956 0x14862ce8e0e87bb 0x2ca353c71907b9 0x1b6c2a448578daa) (w 0x185c05986e714d7 0x29ae53580b29597 0xde4755823d0fe9 0x235409085e10bfe))) (q (q (w 0x29a427784ed139e 0x12ac4f08bbd1e52 0x38bc4f286630dfa 0x1c644f18a6b0d6e) (w 0xac640868f1596 0xc4442386b910ae 0x8f64b486170166 0x3cea535cc7b0165)) (q (w 0x396479487f51d32 0x82453586170a12 0x1fd611e898f1116 0x273c24f85ff14e5) (w 0x2ef4331868f0c7e 0x1adc71782b713ca 0x1fd45568a6b0a12 0x1ad46ff89f113c6)))) (q (q (q (w 0x8f430b888b131e 0xf74059423d8d72 0x127c1a58b6c8d1f 0x27dc57d88b50cc6) (w 0x3fec5ab81351bb2 0x1a3c38d86bb0d6e 0x1ad461486dd0956 0xf0e1e186171eee)) (q (w 0xf0c2558c8113fd 0x3f0a1e1c0b307ba 0x2d5c45b47f58c7e 0xd4443a4a6b911e) (w 0x1c6c7bb8a6b1bfe 0x22646ff8a0c86a3 0x4d44d283510fea 0x1a3c64086bb0d6e))) (q (q (w 0x185c35a8c290786 0x32041ee4351847a 0x1fd625589f48787 0x185c44686a70371) (w 0x2cc3fa86db0166 0x274424f8b6c8373 0xac64089ff11fe 0x26444fb83410daa)) (q (w 0x38bc33186b70dba 0x2cc35d81350c2e 0xd4425586b51852 0xf0c05941b98372) (w 0x2cc0dc8b8486a3 0x1fd66b3823c8373 0x31c22d832b0339 0x3f9c381839702e2)))))) (q (q (q (q (q (w 0x3ab4277812d1f9a 0x13b438285bb0e12 0x1c642c48a8b1902 0x1ffc43a88570056) (w 0x223c28086b516c2 0xe640dc823d0fea 0x2cc35d81350622 0x1fcc444419d8a5e)) (q (w 0x22647e688910c7e 0x67411e8c810d6e 0x6e435d81350682 0x2d5222dc0b307ba) (w 0x22445368889010e 0x226426a83cd0d6e 0x7c42ce884b1b0a 0x1f0455d83a116b6))) (q (q (w 0xac30b88411076 0xd0422d888f0daa 0x1aec09a819d0622 0x1bc4059823d0372) (w 0x1aec09a819d0682 0x1fce1a08e968e07 0x18fc3fac6b71121 0x212c03d8520911b)) (q (w 0x2224668850516aa 0x185c1e683cf0b9a 0xe6413581b9047a 0x2aec1bc887709aa) (w 0x3e6441e881d1076 0x1fcc5f082ff111a 0xac3818fa31132 0x8f418883410daa)))) (q (q (q (w 0x185c22d888f0166 0x1fd435d8135033a 0x217c65b419d859e 0xbd40af81cb040e) (w 0xb1c11582370062 0x20cc03e802904c2 0x13b427785e10242 0x32046ec8fe70dfa)) (q (w 0x2cc18883990056 0x3ca428486e70d6a 0x178c47640298c2e 0xa211bc6611d52) (w 0x4d40ce80b30daa 0x8f2014c1b90d76 0x223c35a889d1766 0x6e401488830ef2))) (q (q (w 0x2cc1e186b71132 0xb3e11b87d0833b 0x26744c684791505 0x2eb4167871b132a) (w 0x8f42688e2f06a2 0xa435b86e70d76 0x185c0ce85090912 0x18fc2ec42f58372)) (q (w 0x1a9c4c9445b8bfe 0x185c28480290dce 0x6e40ce82f50166 0x396485c81588053) (w 0x410c45b8f751f56 0x2e744e983cf0bfe 0xadc38d89a5141a 0xbd45b080290ef2))))) (q (q (q (q (w 0x1adc35a81351e52 0x67428486bb0dce 0x185c11e84d10372 0x6765998be28053) (w 0x6e60148dff1275 0x1f6211ec1271065 0x1ccc1ee85891982 0xa405981b91276)) (q (w 0x24ea0dcc02910fa 0x313c05942f58052 0x6e601481b90b9b 0x24ba2ecc02910f9) (w 0x1786059802b06f6 0x178e28d8b0f20a1 0x2322330c67f1d01 0x178c7c546a78b22))) (q (q (w 0xde435388c903fe 0x1c642c18661125e 0x178449d836f0166 0x7fe2ec81b90052) (w 0xa405983c31289 0x178611e84ee8b07 0x3b1c5e48e1b126d 0x3c9460985bf0faa)) (q (w 0x24e4067858918fe 0x72c5f086db0602 0x24a46c58841215a 0x18fc1a0808d158a) (w 0x1aec09a86b7127a 0xac059851b0e32 0x1ad45b0858310ae 0x176417a802903fe)))) (q (q (q (w 0x6e601481b9125e 0x7fe2f0812109dd 0x348a17ac029125d 0x32744f5451b824a) (w 0x2c8c07c835b1906 0x399449e45838412 0x142415b86b7128a 0x24d449b81b90052)) (q (w 0x252401486b91396 0x24e215bc0290d6a 0x2e4a15bc2b70052 0xa44a245d99f02) (w 0x17662ec8bc28bc3 0x21f417a84ab056d 0xa42e642b78052 0x178e01488c885eb))) (q (q (w 0xe64135852107b9 0xbd428482b70166 0xa435488a68cc3 0x6e415b81e90396) (w 0x198442a82f50a12 0x7c417a8029024a 0xa443e82b70372 0x3bc417a46618bc6)) (q (w 0x1adc5478d8a85eb 0xd0417a802b06f6 0x23435d81350bc2 0x178c15b80b30052) (w 0xbd6014887d0cc2 0x2b1429c86b913c9 0x1ee452e86b70de2 0x23409a83410742)))))))) (q (q (q (q (q (q (w 0x77405983790052 0x1aec0dc82b705ea 0xf746408029128a 0xa44a441b98166) (w 0x5f2014c6b50372 0xf3c49b417d8ac6 0xe540e241b9926a 0x24c64c41c58146)) (q (w 0x371215bc1c5032a 0x3284216411b8236 0x3e744a442f587f2 0x11c029829287f3) (w 0xa4e1fc892e80a7 0x153c2f0c00f1451 0x17822f1c55b0e4a 0x83c28645e18026))) (q (q (w 0x323460985e08a1b 0x337a330c20f0a1a 0x11d420546a7897a 0x1aa640c87c70926) (w 0x1c0e4a285ff1279 0x2642392c3e51b9d 0x1c123f9c9930a02 0x232242fc67f0b32)) (q (w 0x3b54436488d86a6 0x23fe71b893891db 0x24a6614850513b9 0x26962a985630bc1) (w 0x18c62b875314bd 0x39419a82cc93d7 0x27ae07089ea859b 0x107a514c3351699)))) (q (q (q (w 0x278220fc52f186e 0x30a42558991179e 0x1d4435a89690052 0x29ce38d868e94d7) (w 0x36d2535ca6b0165 0x1a9630a90ed0d4a 0x1a247fd8ec104a5 0x43b430a85e9057a)) (q (w 0xc1f482f48d13 0x1b9c35284ce85eb 0x43b46da847f010e 0x1adc35c82f504a6) (w 0x165409642538c2a 0x245358ab909da 0x1a241298db3000a 0x4c48768db508fe))) (q (q (w 0x1adc35c82f50052 0x38bc3a842538c2a 0x1c6c11b42f58166 0x31344b482f71ff6) (w 0x2f3c4c882550d16 0xbd43a884ab13c2 0x94c1f983f51852 0xa405989690d72)) (q (w 0x1adc30a84070d6a 0x94e37e802a846f 0x1a2c717871b059d 0x25a417b82551ff6) (w 0x10e435b8615080e 0x4a421d42cf846e 0x8a40408c810b42 0xfd44518bbd09da))))) (q (q (q (q (w 0x23ec5358e751572 0x1adc4b482f70d72 0xb3c11b843d0872 0x94a114c0b30ea2) (w 0x351c37384ed0daa 0x1854059822907ea 0x8a44e585cd0453 0x8de3ab80b28453)) (q (w 0x27fc63e872f1189 0x2cc18984ab13c2 0x25a41a086150052 0x94e35a8229039a) (w 0x235c43286a107b9 0x2bb43dc89010c42 0x94c25589e118fa 0x25a418982370682))) (q (q (w 0x8a40e680290166 0x1f4211bc6b90d6a 0x272c24487d9220e 0x8a430a823707ea) (w 0x4ba114c2291336 0x4134432412f8a7a 0x1fe45ef90330456 0x1fa4551825517c2)) (q (w 0x2f3c0728d151322 0x27d44f089390a72 0x145c30a80290166 0x8a449485050a22) (w 0x1b6c4b484070d6a 0xc4c59842298166 0x8de01489690166 0x50c26e84090b61)))) (q (q (q (w 0xc4c3b78b07155e 0x277401480b312d2 0x2a22129c6b50452 0x1944a488710c2e) (w 0x8a44ee802900b6 0x1adc66742cf8d6a 0x268411582cf19ba 0x94c3d38e8517be)) (q (w 0x78c11b89f10a76 0x8a435a80b30626 0x8de4b4802901ba 0x2cc4b483130ffd) (w 0x2af446a42538052 0x263c838810d022a 0x278c4f089370ef2 0x1e9c3b780dd04a6))) (q (q (w 0x1ad411b8b6114ea 0xa405989690626 0x94e3078936846f 0x281a11bc6b9046d) (w 0x338439242f58d6e 0x212416582cd0f2a 0x208458286431036 0xb3651b849f0bfe)) (q (w 0x34fc6308ff704c9 0x16c08a887111c6 0x1dc40a1813d20d6 0x28c457b87e90456) (w 0x185c66780e5124a 0x8a44ee8a1b1292 0xa405989690626 0x1b540f7802b0d6a)))))) (q (q (q (q (q (w 0xb321f9c0b30052 0xac1f986630cea 0x26840f786d513d6 0x28bc0598313078a) (w 0x25a401480e513ba 0x8a435a8ccf1436 0x35d411582ce859b 0x17fc08a81d715ea)) (q (w 0x320451b8d07093e 0x277407286f90e36 0x2cc4b483130452 0xb341ee86b50052) (w 0x8a40598a1b199e 0x1adc35c86b513e2 0xb3e8418d1a859b 0x1b540158d391b09))) (q (q (w 0x266418983c507ae 0x1fa455187f90ee2 0x8a45e7898d1c92 0x2cc014853901ca) (w 0x39944ce43dd92d2 0x263435b899507ba 0x8a44b48029179e 0x1ae44c743dd859a)) (q (w 0x1f8c17f43f387ba 0x34c73344098682 0x1dc472f84898282 0x1e546708ac51082) (w 0x27b431f8409045a 0xdec1bb802b1f46 0x27ac1a083c506e2 0x27a44e7831303de)))) (q (q (q (w 0x2cc01489690452 0x3384022830e8813 0x372421b87d30e9a 0x4bc37885cf0a66) (w 0x27ac4f483c51b16 0x34c5e08229139e 0x7bc1a08313169a 0x29743db8a590166)) (q (w 0x1eec3b58b5f0f72 0xa473c87bf155e 0x172c6c5412f92d2 0x2cc1898bc1025e) (w 0x25a41a0802903de 0x4bc30b8408825f 0x1adc35c89e5126e 0x4be16683dd07e6))) (q (q (w 0x93c16c903d0069 0x454167403584e2 0x3e1c24f88db0396 0x32046368a1705d6) (w 0x39449e8617006a 0xbdc4ea89e51172 0xb3405989690626 0x3bb401482290d72)) (q (w 0xf76347871b0bba 0x19468b8cfb1141 0x72c09e8143022a 0x1c6c7c343f38732) (w 0xb1c33186968813 0x32041de870b0e06 0x1c6c35a83910b3a 0x133e2ee8eed0812))))) (q (q (q (q (w 0x144608a81d71ca9 0xfcc20484cf1192 0x2f8440e90b30666 0x39243f487e50ee2) (w 0xc4c0728539079e 0xa416680b312d2 0xf742ee868f1dda 0x1a4c2638d6e899f)) (q (w 0x2354331820d022a 0x102424f85ff0c7e 0x31b44f682eb1bb2 0x185c01a8c810272) (w 0xbdc26788b3126e 0xb3405989690626 0x3bb401482290d72 0xf74347871b0bba))) (q (q (w 0x45460a82ce8273 0x102446981cb041a 0x14e4597833305d6 0x22c449a825501ca) (w 0x25a41898139139e 0x8a435c82cd0166 0x17743478eed0052 0x4be11b812f0d6e)) (q (w 0x274c280860f1269 0x107c77a41398452 0x1c0c6ba42cd9e4e 0x123c25d811503a6) (w 0x17144648c1b10aa 0xc4c2ad8c870a1a 0xb321eec93d079e 0x3e2c2c383fb1aae)))) (w 0xc4c1088c8d07ba 0x25a407282290166 0x229c39985010052 0x166c1391276))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805979735667294212),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(16,1315106069726666765),(19,41210936212205936385465825583246409861),(20,16711999512),(21,139654688727166),(23,116561655931021),(26,70126220960337375939387561),(27,343039356096065244229504787093834630758533),(32,4685909879624235917343),(34,84627500849881825581146119),(36,126455515504777),(37,65894427121817113412665477),(39,113260906135695),(40,67102725648525156399890567),(41,574474001738252496559116836999),(44,36890438091371539232572340068531896455),(52,15089760920264280948740),(55,61964864567030738534408327),(57,7969898751339229552775),(58,84931650928313030515466272),(63,65289410570969868984828037),(70,1376313),(75,56825896815999337094086789),(76,65894057934701073666195510),(77,41210530509533317509903960959219826808),(78,108312969576589),(83,6862963503626974257287),(89,16711999542),(90,34156139369260889183625233),(93,4219248806174810695723536633364614),(94,62870636662092569238446220),(100,1148557008301678808),(107,262463237744553761983627837444),(115,1747451633954234372),(128,309519165776233357734404456468),(131,6641530511650326749316),(133,954862087519248519),(139,1121528811319328840),(141,963857185367072791),(142,212945636025492529259076435972),(143,9371662145907978174590),(151,1121523315237462102),(154,1474612),(155,171521090423769054592253014266890599022622),(156,9187518998431732072520),(157,227806659411078104409348145160),(165,999917328065110169),(177,2150128559605231334346751075393563),(178,1157562006385262647),(185,8080642264526599913619),(187,62644372528641823097257367925462081544),(190,5131989433544352968066905574359180),(192,152464114477142015958780081212701322723377),(196,631418941461512557183219908808),(204,999920078253678749),(206,1607853794032132188),(216,2150158270771006118226982751887364),(218,557121078272726585324201902213),(220,954873083440439365),(224,17614096554156082378927485722017472516),(226,77077212143019243320066193),(230,138555177050236),(242,96718677764131257143500817),(255,8855437073259546484868),(258,9408852908468805836959),(271,3651210099003418768215774062624785),(272,15089819494550180372486),(273,7969754636150751002757),(274,1040449724912705683),(276,16711999689),(279,7221231096757792288393131177746437),(280,1315079681447600132),(281,1315106069726666756),(283,136904700510237),(286,8855405513423243591812),(288,846776247359053957),(290,1026915284316102788),(291,131956831412336),(293,32040297616812779986280454),(294,6494042136800291659911),(297,75264155680201397581127764),(298,136902150586440),(307,8194885799887981708993058002346016),(308,6247229765882245932744864742653958),(309,12886237208),(310,8032775134194596046447699812532256),(311,311992928758686608703401328670),(313,89618654216292),(315,1035917534291869828),(316,1135012671898681519),(317,869298643609600052),(318,14228070484),(319,102266259734690),(321,792374714829082662683344633876),(322,1711436584655921197),(325,960734561463297070718536327172),(326,15385147558008480768045),(327,37782510891631169438613533),(328,105016045478050),(329,1135012670489198653),(334,8191345248066774179987),(336,139102583193686),(338,11437233557518913232918),(340,86441664311034065799340054),(344,12987070831176628543513),(345,126455716831366),(346,8597218685024631701641),(347,347124904149781452896249896242654462771345),(348,126456656355462),(349,1035945575865442438),(351,927846537203146886),(352,345766766297050945559740203866483701432455),(353,131402243891334),(358,5050891988524120468522520533442588),(359,2535541386516705564848573328310292),(367,36557684857128993526488914619855372424),(373,1148554808607121567),(377,9445818439364976550033),(378,136904230862944),(386,1693419987928686648),(387,10367579129515149434912),(394,83571004350517),(396,83571004416057),(406,9445872497405053116589),(412,9445872508950931841197),(419,1026935627428962436),(422,307041168638452088749129302044),(424,16712081639),(425,240188176051413634149855207444),(426,851279847053607069),(430,139101174472756),(437,9408974489714014150812),(438,1135011022027219100),(442,2576128492272046993798201755557932),(447,36573843258877928788131872),(451,314456417236916847111884185620),(452,309514329408669447832150990873),(454,7121303503895436451997),(462,2292169798806215334379549855219729),(481,136905372786743),(482,67),(483,77380661380308926490812592),(484,887298196832829572),(485,896305396087570564),(489,1531279404347588613),(491,58491711151697928791387780509860093977),(495,1031444175261311109),(496,8449599696438547349637),(497,1026937276964864197),(498,1878056575655550996),(499,66498890031626076663390340),(500,1026937276964839556),(502,99135754595081671299113028),(503,6653437518339196800118881595760708),(505,5679552582539589591846744880259092),(508,1134999475543613501),(512,9445746396066402181280),(513,1035941177416278150),(514,1080995317645164718),(524,16913318012),(525,139104865665144),(526,1121520015763841193),(529,36573843403009610880581664),(530,123709756268701),(537,12839492374438441771036),(538,9408771827179080376470),(539,15053020595190753755202),(541,923326993851793540),(543,932334193106534532),(545,37782510914143669815861273),(546,986377388634980484),(547,119860593524899),(550,12101532537847171063878),(552,299612925157333125248449970207),(557,126035128889805807785943093),(560,4685801184391377315352472852832388),(562,5111761501465224958596606862622853),(567,13577312604388730724400),(568,2150158271677700482952799449350159),(570,13577312604388730724423),(572,534855081346283545791690350665),(574,4381532849361518494536726897410193),(577,118761685901462),(580,65968618546274667738533336743011336213),(581,708121349692666187896366219278),(582,557140118928181498678174949518),(588,12986944723789791436832),(589,8486475169636828758163),(595,277323052425788736680382013444),(597,16711999575),(611,7822320286348798533641),(620,102767107283359983127404598),(621,1531345382561980436),(625,66498779238544706425299091),(626,9408911453614627152062),(646,77379554481080115515334801),(648,1967621538213623217330177058218004),(649,959377231817392261),(650,977398225181523992),(652,70125999509340898131779737),(653,7969961827575153287321),(654,25692182676224067458203656),(656,9408812373319756275844),(659,9445746396066469249184),(660,41875225674209645930340890209701494924),(661,136899801677854),(666,2535563671855448907461402672087084),(671,12986944719391476154397),(675,8892371098751414640836),(676,1121515609998917656),(690,7969961819875954598024),(691,1135030266232471708),(693,77380550627777544346738844),(694,36889991858555333887445759131617804433),(696,122408425186410819356295234),(698,37782510914146418796437529),(699,76166496054799190748373046),(703,2555846082063747991168796903096350),(705,72543519138697627913396377),(710,77380661380305079072579744),(731,343040685466027991641699281211697637982344),(745,13134590746619634556964),(747,9335137996365679403184),(748,77380661164108103810285713),(751,1121502420355907656),(752,131956026753228),(753,1080987620459790493),(761,9298194966416557285481),(763,1080990369707925609),(765,1139537162984693865),(766,14942245541958624911366),(771,1085494519158989007),(772,16711122998),(773,1040457422434017446),(776,1085494517279514710),(781,5132046386948807711423298992128176),(783,38386973855492673059938324),(784,96718234826097957221376017),(790,5030607094577097779253734966329480),(793,1876136),(794,1711473423597674603),(795,500914421643819640010504582637496452988972),(796,72543740499637508886487197),(797,7121222419309793493125),(802,8043748803320638677191),(803,1139547610023534761),(804,1950149352387682324),(805,1004420922859765790),(806,307042076661112988414421516332),(807,83571205636120),(808,77380144830940816776732848),(810,123709488226505),(812,716156463324733575),(813,1135039063399366828),(814,1067421837338255380),(815,1148557009375518910),(816,633897843965317322347839201425),(819,80273342496881),(820,8117414155484079988869),(824,160950945671164970507236982804),(825,311994441502579288907440308268),(827,299612925157333124148669898783),(834,68010194893611054184792209),(835,1013428127551529110),(838,21763099804354644795244548),(847,5172559208745083154613084496306308),(849,9408924973208125710498),(851,68010268698602297154052241),(852,125732454690528032190963780),(855,77380144857966262831538351),(866,1876020),(867,1744948),(880,2292169798806215334396043133657105),(882,1139534415212847257),(887,309519165702374330993159348249),(889,8560320689428623818916),(893,77078356133924276428005582),(913,1139543210634780829),(927,1751936540138848260),(928,16711147644),(929,1769950938648330244),(930,14647012049144898576388),(931,8855464086055177527368),(932,1751958533056086060),(933,1823994134176776196),(934,1842008532686258180),(935,62870636653085369849487502),(937,2531609),(938,77379554490087315307241629),(940,1148541614467752086),(941,6235508460303348850773),(942,1319590975911280644),(944,59847953106111429574983815),(945,15436415097),(946,1531277205727518788),(949,3449113),(951,3514649),(952,3547417),(955,3318043),(956,9187519003930767401129),(957,309519165702374326594508857369),(958,3514653),(959,3547421),(960,3383583),(961,3547423),(963,3252517),(965,263407994123715282749315435502526718220154641978753055),(966,571993587560425658023180025988),(967,30830043577577798159613956),(968,1148557009375387855),(969,14352044320389790793794),(970,1783483730447679532),(971,14499618272979467206722),(972,1819512527466643500),(973,15089945617330784911409),(975,18610672720312785016853349397329739785),(976,1878034033720860692),(977,4612172453920146628637),(978,544758907139040309621623595156),(980,13909227868335211053081),(981,15033172055),(983,3547447),(984,1148550411634647238),(985,1040453574143320214),(986,37782326334112942036033556),(992,3547457),(993,14794766178158820032578),(996,12138466567739165966416),(997,3481929),(998,68010194889103605864071327),(999,14942340130748496445506),(1001,14610298737421724516418),(1002,92368775725188),(1003,1026900988382969956),(1005,2535551293664313977727450777919519),(1006,117571946960034927953240108),(1007,1080989263283986486),(1008,229254349103124),(1011,562996686222499865),(1013,37782326356634788933599264),(1014,126457260007496),(1016,168797668150216573936684183442075429158916),(1017,9187455935386055524416),(1018,136899399024664),(1019,37782658542155949306093600),(1021,96718677547953526690521113),(1023,562996686424023069),(1024,864771401797632064),(1026,1878060425221546052),(1027,3449189),(1028,3481957),(1030,70126184012818126881456264),(1032,12987079838376621940768),(1033,13134550210373489336356),(1034,1134987379439861884),(1035,77077101530108795473338518),(1038,3481969),(1039,972865490711134341),(1042,1143994578694602878),(1044,202868016349240),(1045,125732454672496590512660497),(1049,131951194325124),(1050,963850593599782998),(1051,186926976696405),(1052,5111711971772587458231506138464396),(1057,38387453493361538668937248),(1058,80273342496822),(1059,136899398893592),(1060,111225344864159682557190192),(1062,725163654659670032),(1064,9408924968811891458255),(1065,76472601798895115888017540),(1067,16711999615),(1070,1044961014946766885),(1071,1153061707843297487),(1084,11437274089914821238809),(1085,99516742344728),(1087,77077913200363785579372697),(1090,70126220906301878401376392),(1091,684627416702812184),(1094,3407836031785740520791084726689812),(1099,1143994578694602855),(1106,1117012568181407864),(1108,84627500849890621204365319),(1111,1035908187637710950),(1123,1013431426489106595),(1125,68010268680586249578455185),(1128,9445881515601102094555),(1139,8302025743298712903840),(1141,8523364128893101547655),(1142,8855337954478413062225),(1143,111225787599526599590420497),(1145,1878069770868924493),(1147,1008886589873487968),(1148,972895727079465095),(1150,11806208971939372064785),(1151,1121515615501860936),(1152,11806208974138932191257),(1153,77078355953743450713104409),(1154,131954348261448),(1156,37782510824072227158482973),(1157,1035908187637710969),(1158,631424382328659081766752018552),(1159,479138343962291102634094280808997119688736),(1160,9408924951215812640820),(1162,37783101241484723672686624),(1163,7933005268139210096788),(1164,309519165702374330993159118865),(1165,38387564029689350561570836),(1166,3925101313739088702876491449669232917922283552),(1167,4564091872093458728512109260570781),(1169,1117003217701371920),(1171,9150490364358582894712),(1173,42705668583689965552067585973433802888),(1177,8892344063958369771673),(1185,70125667467947571225632913),(1190,126458199531606),(1191,210469454010731880316336865309),(1192,1013428677844238471),(1193,9445881505702947012766),(1194,9298113844446847803421),(1195,76473450434700799750308045),(1196,631417430045956568927079374981),(1197,3914975527847423274356054047203469),(1198,9408956492909435781240),(1199,8302007727800557142149),(1200,1040450275608043655),(1201,37782510914157413711216669),(1202,76171477175644285463101496),(1203,1148538315999994006),(1204,2039860),(1206,1013427027905683604),(1207,9371972920119111884869),(1215,37783101282034715055530057),(1220,96717644530288698296041501),(1221,139642339319839),(1234,1139542661952815261),(1235,1080989263015518262),(1236,8486502191785355886792),(1237,9371972920119112179817),(1238,139654621610104),(1239,1080989268317249641),(1240,96717644530288698296041503),(1241,1026930674324283446),(1242,968384431541919879),(1243,13134568226422340100169),(1244,8302025743298309906577),(1245,9445881515601102069975),(1246,17614238573113873849913672600012554271),(1247,9445872506202152755387),(1248,77380144799411771899838671),(1250,1116972980930379896),(1251,9187383865151929393302),(1252,8855405539813536039065),(1254,1878069771674361916),(1269,30528070422134866594439173),(1277,2150098845719631791801134525636612),(1278,1013430327178879111),(1282,139654687866980),(1285,77077323035185857238147225),(1295,15384967396431199903769),(1300,19647332230746031970844692),(1302,1315079681447600149),(1304,1531279404348022804),(1305,7932820615056929751176),(1312,563009333223923780),(1313,96716463916146683877253149),(1314,14056855885013754445856),(1315,2892057),(1316,25691887528330433447272470),(1317,13134590746619634556996),(1318,123314344747336099095494722),(1319,309519165702428384634584989728),(1320,1148524020670759074),(1321,3416421),(1322,93090424349585392206782489),(1323,1148536666665377990),(1324,3383607),(1325,10367349423391681855510),(1326,3416445),(1327,11363649243757330726917),(1328,194072191795292),(1329,37782916796577929578946591),(1330,16979525686),(1331,1148557009174143198),(1332,1148536666664984729),(1334,4612194980716792684617),(1335,136905372737737),(1336,1080981019094589574),(1337,141303956168897),(1338,11363757330148387692569),(1339,16912916604),(1340,869299742987010207),(1341,7969862721992052097160),(1342,9150310206077084893214),(1343,227799103182078234648912281620),(1344,3121473),(1345,1157565308677881920),(1346,1157562001888608320),(1347,37783101282028116576018457),(1349,77078208492412194178457757),(1350,37782916742518789185642525),(1352,12581116359116990316576),(1353,1148536666664984726),(1354,34155733495837677100400657),(1355,8191322753158112985223),(1356,1148550410560610463),(1357,1153061706769375391),(1358,1157494381789249600),(1359,1153061708514517182),(1360,1153058408301666473),(1361,3416405),(1362,3579091739247865626644),(1363,1873550777474744352),(1364,34155881083312061513474077),(1365,227799103071321209012989624332),(1366,954848891298914397),(1367,3514721),(1368,2892097),(1369,1153058409375604951),(1370,17047617648),(1371,309519165702428384634585186336),(1373,3449173),(1375,8191327264457543041159),(1376,77077913344508114606137545),(1377,65287639638491245748404252),(1378,1711436585461653564),(1379,7933005274737353629843),(1380,869296994543542434),(1382,67101249760377172994998414),(1383,9445746393866841956512),(1384,77380144799410672321093833),(1385,8322482228),(1386,1010191112170186327141122588703),(1387,139104864895060),(1388,16979525716),(1389,633901471333153050184327233708),(1390,557138912068617926376648736870),(1391,262470492037476332793191841836),(1392,11275272244),(1393,9445818439365111021737),(1394,7933005284632488460420),(1395,9445881489758954447001),(1396,756693258352181276),(1397,8560262140434176327816),(1398,3416373),(1399,9445872508949925167261),(1400,29318849450111458238210070),(1401,2793781),(1402,3136252768095167610900),(1404,977391630326628438),(1405,977365239832690760),(1406,2924885),(1407,7969952819276588228755),(1408,1878047778421514265),(1409,9408979018054733668509),(1410,29319845709414273399390228),(1411,3514709),(1412,13134644792563942072388),(1413,8486484173537817460935),(1414,8892375584755768656008),(1416,176479737282616),(1417,1013428126947205273),(1418,4612231007312170688537),(1420,77380661164105355031191705),(1421,72846562326919316090921136),(1422,45943793268270233488375861),(1423,999920078253432979),(1424,1896074823731028036),(1426,1878069771674361948),(1427,207266331328604),(1428,2292184664665230442980263334379552),(1429,623994323171112632275012427829),(1430,1715904447135522836),(1431,4612100382582213353492),(1432,4612122898381125427225),(1434,169882935853116),(1435,37782326334113491791937556),(1436,14020088508101866258492),(1437,1711436584387518493),(1438,7969952819276588228756),(1439,1445688469493293076),(1440,5172611206156221633643797888123037),(1441,7969898769480768733329),(1442,37783101282014371540017172),(1443,4612172464368527114300),(1444,68725181423645),(1445,9482747966750613733440),(1446,19647332235249631598215188),(1447,7969714102104837128325),(1448,9371914347487110922366),(1449,9445881520548568817864),(1451,77380661164101506740494489),(1452,5497692734500429561909),(1453,711652310518341665),(1454,37782916796570231319560221),(1455,3449161),(1456,138555176222816),(1457,257520848090801439051752808456),(1458,1967554682499624905647561659039764),(1459,229256563753020),(1460,194072191664188),(1461,4612122918174146920480),(1462,37783101322569309785497660),(1463,71636566447463096423882820),(1464,12581147876616525348872),(1465,12581242443961221947412),(1466,231453372358724),(1467,4462657532085520261415322724122737),(1468,1139531116677685405),(1469,37783101282031965672218649),(1470,9445818464106941358256),(1471,1139514621251829917),(1472,229254349103172),(1473,563000536661000252),(1475,12987016787981905764384),(1476,16711950460),(1477,8412616123095850721344),(1478,84628386370167902683971601),(1479,4612122919274463854624),(1480,136903559659604),(1482,176480005750844),(1483,18135953568264067204956180),(1484,1531292598487195668),(1485,37782916652441848634540064),(1487,1376383),(1488,3514697),(1489,111225344864159682556985361),(1490,17047691348),(1491,37783101282034714451451936),(1492,9445602257235269116061),(1493,12987016787982039638033),(1495,4612172460519162552345),(1496,77077212197062438848536726),(1499,1531279404817883209),(1500,1121528812863496361),(1501,16644882552),(1503,19647332235249081842401300),(1504,37781330218940710730891296),(1505,77380661164111952100982929),(1506,99136086640974748803276808),(1507,37782326446708430479990809),(1509,563009333223923732),(1511,4612122914324849532953),(1512,4612100385330992422932),(1513,1026930671908069430),(1514,11806713380046446723104),(1515,4612100396326712680473),(1516,16912449623),(1517,62870599741582824055120008),(1518,9408924972110560370878),(1519,11363577185613537116185),(1520,3547445),(1521,1711436585461653596),(1522,17281931566742120413765248071967703065),(1523,99136086627470547662479430),(1525,34155733486841473699938324),(1526,99136086640987943144570948),(1527,563009333559468052),(1528,4612194980717128228884),(1529,13134590744420476887108),(1530,41210733388109899868707539066578862216),(1532,15301861476),(1533,240188175608732309326825422865),(1534,279807698323500492044639010848),(1535,16644374583),(1536,105565196328985),(1537,15348159487672958091272),(1539,1531292598890307652),(1541,2695449),(1542,7969808679346279424133),(1543,1148538865956675741),(1544,10330793705214771929108),(1545,77379554463065167384281233),(1546,900799097895395409),(1547,19647332235249631598346260),(1548,10367362937489166041120),(1550,2292169798806215334382848591446033),(1551,240188175866946180767973277704),(1552,186930197864468),(1553,1265562078530797588),(1555,67102393472023290916814995),(1558,279796514173050885457527865361),(1559,139654889177191),(1560,176480005619772),(1561,27808430049848174638710804),(1562,45640344274198570702413844),(1563,154487558414356),(1564,1711436585461260333),(1566,160950945523554989120541605908),(1567,1376343),(1568,472918787079029052231194509337),(1569,702614874425565238),(1572,1040455223477985487),(1574,1753256),(1576,972865490711117959),(1577,314474552304843223513531080736),(1578,37783101264017566357487648),(1579,84626873647068671813681157),(1580,1013430327178879174),(1581,1711436585125814325),(1582,2109568691251538389290972765929480),(1583,84626873647068671813795859),(1584,1148548761762881695),(1585,9187383865151929393300),(1586,1927573629621936148),(1587,39881383643390443131807643919503704200),(1588,34155733486830477845659665),(1589,16711483516),(1590,869298643609600157),(1591,4868332964281059952614886513688712),(1592,29319845709414272392757277),(1593,2081016),(1594,77379554359460933263442077),(1595,1153058409375522969),(1596,42540407589477549259031706479166587036),(1598,11363577188362450542617),(1599,1148541614467260563),(1600,140204444623079),(1601,7969961813278951940243),(1602,12581242467603137863709),(1604,77380144799408473029337248),(1605,77380144799408472357863581),(1606,77379554476576516559077533),(1607,7969898751339095335045),(1608,12986944728738600443921),(1609,2031743),(1610,77379665039883584414122000),(1611,9445800424966467199136),(1612,77075699505508196780597405),(1613,1013431976379195542),(1615,841874186793285181288087486549),(1618,99136086640974748669124625),(1619,15436415031),(1620,8301994206003068993669),(1621,77380144857962415681773744),(1622,67102393539577835217404049),(1623,515043811359164435578936770705),(1624,1711436583582269469),(1625,14020088505352013185053),(1626,140202632265839),(1627,19647258430257288647573536),(1628,72846082459336082153635976),(1629,17047683198),(1631,2535581005434108737882547497992209),(1633,106389641527147772022104089),(1634,1134992872366907446),(1635,9298194926832661831741),(1636,1445724207446794300),(1637,9445818439364506919072),(1638,77380661294708645384437919),(1639,9298185943824139460677),(1640,111225344855152483302383633),(1641,7047444454062500708488),(1642,139653412798519),(1643,102762421323924269040902169),(1644,99136086640987943144554504),(1645,227806659411186194648897060872),(1648,14647012062339038109700),(1649,123314603042287727034376258),(1650,12986944727639021322271),(1651,3023129),(1652,968373436358566035),(1653,9150454357554480742416),(1654,1531277205324406809),(1655,869299739899117598),(1656,12986944727088862855199),(1657,84627943571735746252578835),(1659,227806658968459833280643145748),(1660,1148557007630377119),(1662,1148536666665377993),(1663,17047535742),(1664,9150589481488032718968),(1665,8855450585157538005193),(1666,9150553444994096554104),(1669,1148524020670759033),(1670,1148557008100139198),(1671,53199119357155448965939336),(1672,6383334645262242160775),(1673,12987016787981905797152),(1674,1531292599292960788),(1678,114857251049340192068108348),(1679,15385147569556574478372),(1680,8818336396986193051784),(1682,9150553421901131186296),(1683,72845344589573134576918664),(1684,1040453574210543817),(1686,1148557009375576286),(1687,1148557009375445182),(1688,66498890031623881197068435),(1693,84627943571735745849860101),(1696,77077913376038258994585776),(1697,36573843218329037118275592),(1698,12986944720490987782175),(1700,1148550411634532553),(1701,881451090740431394915691765796),(1702,96718677547955176494858271),(1703,99135754568056224505602065),(1704,1531274456545304595),(1705,631425591512805177070622081214),(1706,1040449725718405270),(1708,36573843258876829008003104),(1709,999917325984645255),(1711,2080889),(1712,72845418376549429549342860),(1713,8043748802220925706402),(1714,127558852305022),(1716,1148550411701772486),(1717,16912449657),(1718,12986944727637813633041),(1720,860284847150874779),(1721,9408924967160811716770),(1722,2109568691251464602314677927723016),(1723,77078356138428975969476770),(1724,1040453574143418569),(1725,41209272787183186882486129329675902996),(1727,9150670547930928717944),(1728,4612122919272316141597),(1729,1153061708514517214),(1731,9445881505701604638879),(1732,139654620708919),(1733,37782916652445147639250976),(1734,8228216247351033626654),(1735,8228216240753963761694),(1736,693275741587137331949891428374),(1737,111225787599528250737033264),(1738,96718751551107551914565649),(1739,12987070831177568526368),(1741,9445602263833278390417),(1742,9445872500154771898583),(1743,1153058408234557609),(1744,240188780329855988082560630792),(1745,1134960438653132854),(1746,1040450275608019079),(1747,1878069770600489028),(1748,1121520017173307590),(1749,139654889177143),(1751,17047683192),(1753,574473094970082794893887996036),(1755,1116972980930379903),(1756,1080995317645164735),(1757,9445881515601102094542),(1758,77078208514915346291171490),(1759,65289669010057028514799751),(1760,1153061708514181295),(1761,53198639737299335484866695),(1763,37783101282034714451451940),(1764,871608923411475773052359835680),(1765,96718677547953526489161745),(1766,12986944721041146249247),(1768,1148538315999994054),(1769,107605171312670934074556420),(1770,711652314142883973),(1771,12544240884268098854917),(1776,12986944728737324933137),(1777,106691098164737344025075717),(1778,15436415103),(1779,17047027815),(1780,37782916828106975731023932),(1781,1884328),(1783,17047027833),(1785,1376377),(1786,99136381775375726545518600),(1787,1966243),(1788,756692158841544836),(1789,17047535784),(1790,309519165813126863475016474677),(1792,37782658519637950900740149),(1793,14295564408),(1794,15436415063),(1795,1878056576125411401),(1796,27808430103906765410574356),(1797,309519165813126859626725482516),(1798,4612122919271846379549),(1800,14362673255),(1801,756692158841544807),(1802,123709487833241),(1803,36574175444404036694376480),(1804,1044961020786016365),(1806,1148536666665394383),(1807,1080989266169765993),(1808,9408979015304142626978),(1809,1589824000480419869),(1810,1753209),(1811,7969714102104837202053),(1813,1148554810352271576),(1814,756691059329900678),(1816,1535784654316535844),(1818,5903665252851260727429),(1820,1143994578694602873),(1821,77380661294719090073788573),(1822,16711483476),(1823,10810269458237556883522),(1824,7139982645419444634745590923362336),(1825,8301958157964865118341),(1826,8264852992934283845665),(1827,77380144848956865694474416),(1828,12544240884268099248148),(1829,126035128763687424691183637),(1831,77380144799411771564171424),(1832,1531276106215890964),(1833,574473095154568256077478568134),(1834,227806659411186194648897077268),(1835,1148550411634614491),(1836,7969754636151019479173),(1838,792726454291046533),(1839,84628386334138555909193748),(1841,96716463893624286150385689),(1842,4612194980717128228937),(1843,14647043593583743614985),(1844,986374640124461203),(1845,1535760462040702996),(1846,9445881516150320775343),(1847,77380144799411771899830473),(1848,8117540287063193264261),(1849,9335137992517186986129),(1851,1031427680908943508),(1852,96718677692073663508422681),(1853,1148536116774953113),(1854,68009641239055924328562821),(1855,1148544913472086175),(1857,36573843421024009725747256),(1858,11363577191111296720925),(1859,16644751480),(1860,7969862721992052097172),(1861,7969952812676565639318),(1863,2031830),(1864,139653010104416),(1865,96718234970215894479208465),(1866,1148538315798208669),(1867,237502900961340),(1869,1148544913069760719),(1870,7969862720892540469396),(1871,77078208559968937636864160),(1872,76170148956014583069737013),(1873,711654512695975969),(1874,77380661375801479176839369),(1875,77077323035185856701276317),(1879,1026923530653311108),(1880,711647912471830561),(1881,8191327264457945718919),(1882,96717644530285399425548319),(1883,93091900179186579986096153),(1884,1148541614467588255),(1885,1040453574142976135),(1886,9445818460804647592017),(1887,16979525732),(1889,215427258723184498265894936601),(1890,1693419987324641333),(1891,1013431426489106600),(1892,13872496541111801094197),(1893,11363487116369903132692),(1894,11363487114170745462804),(1895,999917328668999815),(1897,96718751334932021088870425),(1899,968373436022988947),(1900,77380661308244735987212496),(1901,8302007728900203028615),(1902,1148545463832207567),(1904,1148541614803345562),(1906,37782916828106974120386613),(1907,111225344864159680946511889),(1908,1121528813467664553),(1909,12987070831176427577376),(1911,131957436235919),(1913,309519165776233357734605922340),(1915,15680475613773018341449),(1916,12987016787981436035104),(1917,77380144799411770892746909),(1918,1607840598483181641),(1919,140202833617055),(1920,169880721203220),(1921,72846340893926240267346056),(1922,999917878961578119),(1924,1040455223679312073),(1925,4612231000715906424861),(1926,7637744768020833730696),(1928,841887784256970507512711421961),(1929,9150598491986426708088),(1930,1116958682648092725),(1931,9150292209824074612856),(1932,25692072022796618007052313),(1933,136904633532516),(1934,7969754636150751019143),(1935,10201538584),(1936,954848886466486293),(1937,8744747577974843482260),(1938,67103352950413652806238343),(1941,106390084249006641368277023),(1942,990909029500002437),(1943,66498890031625530464845957),(1944,16980295800),(1945,1148550411634647206),(1946,972865490711109768),(1947,84626873547985631385362440),(1948,1531332181376016404),(1950,869287647755051080),(1951,968391028141875336),(1953,1148554809748234455),(1954,15089914069593136472110),(1955,96717644530288698027540505),(1956,1711436585126027349),(1957,15384967399180247408665),(1958,17046495286),(1959,279807395833728110513388732462),(1960,7969714099905612619911),(1961,8302003224201131188381),(1962,12544348975607361216585),(1963,462799306878925532512718438117670727499780),(1964,68010268698602296885616785),(1965,1711436585126060123),(1966,1711436585125765173),(1967,96718234826099057001693229),(1968,96718677764131257546375213),(1970,2555858464788871334371309776289822),(1971,12101532538946816909380),(1972,14647097636781151133702),(1973,13577312602189103489072),(1974,1148557008301646014),(1975,14610298723676822274079),(1976,66498484090646673965162644),(1977,9408979015306290380975),(1979,127556302217379),(1980,14905446628856175190060),(1981,119860593524790),(1983,1035947774888738918),(1985,77380661164108104280064160),(1986,77380661164111952772087968),(1988,1116972980930379863),(1989,119860593524904),(1990,52896740328292604724740232),(1991,10330428900450345598981),(1992,1148522919883980959),(1993,684593876228808725),(1995,59243416400319521383055493),(1996,14020088505352482988085),(1997,14905446628856040955950),(1999,8264952076524132671509),(2000,810733705034899477),(2002,126458870571104),(2003,53199193144132843315757192),(2004,84626873552489231146950663),(2006,9408852905719489896601),(2007,626464157218677831915835392145),(2008,17614096554156082120668585983861948447),(2009,1153061707239252167),(2010,62569032400989367489888392),(2011,11806776492014082392096),(2012,77378373745318368619258013),(2015,126454038732824),(2016,77380587431177754084917405),(2019,9150287705672744869909),(2020,1035908187637710935),(2022,9408961005855583166665),(2023,1153058408905646249),(2024,9150296695278269636637),(2025,7647099827424861158051550180540464),(2026,15384967399179978973213),(2028,1085495069048692902),(2029,9150598491985956544632),(2030,9150598490336890331256),(2032,2031703),(2033,7121298999746992775313),(2034,1121528813937500376),(2036,9297920205609078169724),(2037,3023169),(2040,69519728665474377203105925),(2041,13422485576),(2043,837766848812695697),(2044,1884247),(2047,9482747976646218530880),(2048,37783101295547712826679369),(2049,18777576763039185704515063686598361120),(2052,1531270603892400133),(2054,9335128966624020021405),(2056,1121528813467279513),(2057,1148557008704381135),(2058,9408956494009484279928),(2059,1153058407294771353),(2060,7969700589106596290696),(2061,12581062299976127127581),(2063,8560325171035266678918),(2064,574473699433001609407595872390),(2065,631421964071222995437049077910),(2066,74961702832839809687953528),(2067,1121524411662123080),(2069,126456723136576),(2070,139653413339200),(2071,126458870620256),(2073,12987016787981905371153),(2074,16644038776),(2075,77380144799410672119685280),(2076,77380144848956864352297136),(2077,1116958682111189017),(2080,995412629462950021),(2084,138553901179004),(2085,9335169517714511872120),(2087,2072663),(2089,6896781868043797128414516916461588),(2091,9150666049822886010953),(2092,1711436584253612092),(2093,1044928033221836824),(2094,1013430327178879126),(2095,1139542655241101366),(2096,8264843959344669401113),(2097,1148541614534877382),(2098,8194885795656482901275589967519776),(2100,1148538315932745878),(2101,84627500890423567606513681),(2102,12544276920213017632788),(2103,9335169525954070257737),(2104,84627205701971148200394772),(2105,77380661308242536359862432),(2106,702645111263600673),(2108,702608274738290709),(2109,7379508363184359145493),(2110,8486204891529061244949),(2111,136354877866039),(2112,1026930677478531177),(2113,13023653535211940134932),(2114,36573843218329037118291988),(2115,8412417925680926089244),(2116,8296198800007641905608786759065608),(2117,792310943992125014241544708113),(2118,66498779238544706290983045),(2119,67103020796430335752716433),(2121,139098422444056),(2123,1000348642941700096957031497748),(2124,1080973869852729398),(2125,70125999545369695016329352),(2126,74961259836229473207877752),(2127,76473450434700800018342033),(2128,1116998264529788953),(2129,77380144799408472895103136),(2130,67132504472680230207845412227055452185),(2131,84627500890423567606530065),(2132,8191345273908451582099),(2133,299615645240548861401681559577),(2134,756683909819277361),(2135,75264524615086170844102863),(2137,11363464595622852763668),(2138,16107118704),(2139,9150485859658302169097),(2141,1143997876692000821),(2143,77078356066364783855329440),(2144,1148541614534877319),(2145,1148550411634647175),(2146,8194885795656482901274490455908384),(2147,981899631222128785),(2148,67103352950414751847989380),(2149,123615100264518088329838596),(2150,15089733919008555704326),(2151,126454038781976),(2152,139648178118680),(2154,15053466460350761779266),(2155,1026930677142986857),(2156,8264902537481343279200),(2157,33853833920188962826453008),(2158,15385147562959034818633),(2159,1148541614467653830),(2160,1148550411634614494),(2161,314474552895139031673011953689),(2162,1013431976379195590),(2163,77077101530108245583274134),(2164,309519165813126859627061223453),(2165,84627943571747291191779350),(2167,77380144655278989490012314),(2168,106389051208812818512216095),(2169,126458065313876),(2170,12986944728737795022865),(2172,138553901154359),(2174,16980295734),(2175,4685909879623765975069),(2177,139652204650580),(2178,77379554359468629844836509),(2179,1121528813467656361),(2181,136349240836228),(2184,299612925157292575807024316436),(2185,80273342496889),(2186,1148557009174143191),(2187,1335417),(2188,69822882408029478682918998),(2189,1335399),(2190,30528513220557679123406873),(2191,12986944727638283509791),(2192,972895730300821651),(2193,69519728665474378209755270),(2194,16979878008),(2195,1121476580557750356),(2197,1148536115768320150),(2200,1711436585126076507),(2201,16980295843),(2202,208923115102268),(2203,12986944727638283116561),(2204,12987016787981905420305),(2205,106390084249001693230407705),(2206,594276508267729143855567806600),(2207,122416283436329225825755142)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722931 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28321eec2ed1b35 0x1da40158c8108b6 0x219c032813f0daa 0x3ee446c811507ba) (w 0x22dc5038c6d14e6 0x185c3bc8f77006a 0x2cc18982f7059a 0x39409c86b516c2)) (q (w 0x4e635b802912d2 0x4e4166c6b913c5 0x1ae4280825287bb 0x22f209cc13907ba) (w 0x1ae445986ef0786 0x2cc45888ad1172 0x94e4b482290052 0x27b4431881d11dd))) (q (q (w 0x3c643de89cf13ca 0x1b821e1c3410742 0x233c42d83cf0bfe 0x26344ca898f133a) (w 0x3943b4906a87bb 0x72c1e183dc8813 0x2a2c2df866106de 0x3a6c64085e30e12)) (q (w 0x215c01587190b12 0xa405989690626 0x4e412985010452 0xae35c86b516c2) (w 0x274c014911d0165 0x25a41a08a070452 0x264c16686b516c2 0x4bc35b81390056)))) (q (q (q (w 0x17fc1ce402b846e 0x3ee443289ff0236 0x31d463682ed05de 0xf3c49c8617006a) (w 0x2cc18982f713ee 0x1ccc11b88b5120e 0x1ae44f0896901ca 0x8a401589d10052)) (q (w 0x28c44fb40358d6e 0x31f43d38b070d6e 0xa405989e101ca 0x26441a0822913a2) (w 0xac5018969006a 0x2e42014c6b90d6a 0x27dc1a889ff1cca 0x280c01489f50d6e))) (q (q (w 0x8a435a802b13a2 0xae022878e8053 0x42ca014c4ab0051 0xd6189813d0ea6) (w 0x2742059c6d913cd 0x1c648838fcf1fe6 0x27543ad89d08237 0xa44eb86b71e86)) (q (w 0x46c4ec86b9139e 0x3a7c83985e28237 0x46a097c5170e32 0x26a208dc7191f9e) (w 0x25c209cc4ed1f66 0x46c31590270db2 0x8a62c481388237 0x1c1421c847f18f1))))) (q (q (q (q (w 0x1fb211bc8d11b76 0x46c129c9df0052 0x275c36889de86a3 0xf0e7a6897a873b) (w 0x4d41a58cb11a39 0x18821eec6bb0d72 0x227c439841f863a 0xf342188089010e)) (q (w 0x18fc2d981351496 0x287455086bb068a 0x18ac0148a271346 0x21aa21cc517083a) (w 0x2240438893083e 0x107c79c8430883f 0x4d44f3854501d2 0x2a8435d86b90b66))) (q (q (w 0x10e43688997198e 0x20ec3e08abb100e 0x107431583dd1082 0x7341a886b70a2e) (w 0x28e21eec0290236 0xf7421cca210da2 0x230a1eec11b0052 0xf7422dc8bb0da2)) (q (w 0x10e21eec11b0052 0xaea255c11b0052 0x3dfc435842f00de 0x163c2c28621083e) (w 0x210446e87c10b16 0x285431f8ac521c6 0xa418e86d10d6e 0x145c31584ab07ba)))) (q (q (q (w 0x7347e785b50b66 0xf344a1406f92d2 0x201c3108a4b10e6 0x2b14420883b0f82) (w 0x4d431f831d0577 0x289c35b86bb143a 0xa47e785b300de 0x18ac0e6811b0956)) (q (w 0x44f428c406f8a2e 0x434444944ab8112 0x16cc2da84ab099f 0x18ac28b806f1f9e) (w 0xf7408d802906a2 0x1bc1a0896880df 0x1074816406f839a 0x46c014806f12e2))) (q (q (w 0x1b540148cd480df 0xa408d8cd487bb 0x1ad403786d500de 0x46c014839d14de) (w 0x12ae01490ce80df 0xa4276c6d512f5 0x40aa2c7c6d10b0b 0x16ce20e85a18052)) (q (w 0x26d480f80312191 0x3cd4631862b0052 0x17c46fe45b58112 0x1aec50e81350b9b) (w 0x10c42a283cd0d6e 0x18ac10585b91186 0x268c0148a270a2e 0x404451c8089083a)))))) (q (q (q (q (q (w 0x27cc32381cd202e 0xcc81045b98d72 0x7641a08bbe8067 0x130c35d8873026a) (w 0x15447285191316 0x268c3158825023e 0x271c32381cd083a 0x33c28b80891e6a)) (q (w 0x1564c385b918c6 0x16d402a80030065 0x227c04485b918c6 0x46c014905b0b1e) (w 0xd4428b862b00de 0x21cc26182ba8067 0xc744e687b90c42 0x4d451c863f0682))) (q (q (w 0x3ba43238a1d039a 0x289c4d186b70d76 0x1074315811b0052 0x15601983510a2e) (w 0x130c2de84db0861 0x107c46e886b0406 0x3943108b730da2 0x91c1a087b91da6)) (q (w 0x46e014862b0a2e 0x46a08fc5171dd1 0x46e1a080e50f42 0x46a15dc6d11429) (w 0x91a08dc1cd023e 0x1bc08d411f8052 0x1ad4019805506a2 0xd2c59a8a7480df)))) (q (q (q (w 0x1bc2d9411b8a8a 0x1be4b4805506a2 0x1bc123c02921e5 0x2d32037c6b900aa) (w 0xc744b4441d86f6 0xcc02a806f0b66 0x2fc412a405586a2 0x1c9c014904901ca)) (q (w 0x2a8402a8029205e 0xaec12389690b42 0xaea037c6b70052 0x174c27642bb8052) (w 0xa4044880d0456 0x18fc376883b100e 0xa4867894d0c56 0x412429c86d304aa))) (q (q (w 0x1c9c35b80290576 0x1be03785a11542 0x40ba15dc3cd1495 0x1bc123441f8052) (w 0x18c2037c055083e 0x107e01486e70d6e 0x3812218c3710fb9 0xa46f244db8052)) (q (w 0x23240ea892e89db 0x14362ad850c8a33 0x14046098c8d1f16 0x16ce27d8e108b43) (w 0x24b21adc35b0269 0x16e604685b58712 0x183e074834b1c11 0x16e443e8b19114e))))) (q (q (q (q (w 0x1b8c114893b0a72 0xa4474808d0d46 0x1ad44a484070e62 0xbac46486bb026a) (w 0x24f435c8937079e 0x16e634581170d6e 0x24ec63b85b510f9 0x24dc46485b916a6)) (q (w 0x1aec35c82eb026a 0x45c2038731011a 0x45e35a89490d16 0x379c08b84db1271) (w 0x252208bc029127e 0x14bc31e86eb0dee 0x287c26e89b70666 0x17d40468aa314a6))) (q (q (w 0x140470845b581ca 0x45c014893f083e 0x16246dd45b98e66 0xa4626861599fa) (w 0x45c39985b90a2e 0x16e6014893f1bce 0x24da30bc4ed1295 0x16ce014893f0b66)) (q (w 0x18c619981cb16d5 0x190e04683911119 0xeec0e5830707e5 0x3942ba83330c86) (w 0x14e435d81350ffe 0x16cc38d8945011a 0x23fc284887d125a 0x13b44a584db1272)))) (q (q (q (w 0x31ac08b85b91276 0xfce5518d14860f 0x24fc62682eb1bcd 0x24ec0eb88c90052) (w 0x48462644db8b72 0x1ffc4538e9d0faa 0xccc59780cf18a2 0x24ec29c86bb026a)) (q (w 0x72c43e808d0b72 0x23222d9c30709b6 0x1dc42a81db1c26 0x33c74e815f0b66) (w 0xa449f8333165e 0x229c0e58539060e 0x21f435d81350ffe 0x2342dc893b09b6))) (q (q (w 0x24b40b283ba8b67 0x6540ed88c9036e 0x57c03b802510aa 0x16e449d80f7103e) (w 0x38ea012c1cb060e 0x2a944a5856f0e36 0x33c29c88e90da6 0x16cc0128df902b2)) (q (w 0x1aec09a87ff114e 0x72c04685b91276 0x59626d887d060e 0x24e4782856f1549) (w 0x199c067853902ca 0x2b0c0e5815901da 0x229c2d980251bf2 0x1aec09a87ff060e))))))) (q (q (q (q (q (q (w 0x24ec26d887d0732 0x23408b89450b72 0x1cc49a849f0342 0x37e40ac80ed0cce) (w 0x16cc01281cb060e 0x1aec09a87ff114e 0x45c4a285b91276 0x9626d887d011a)) (q (w 0x379c0b2c71b1785 0x23240ed8855032b 0x23a40e585b3004a 0x16e449d8029127e) (w 0x24fc4748194804b 0x15d44b441958052 0xccc2dc893b011a 0x4d45ac815e89b7))) (q (q (w 0x1c6c20f85d9010a 0xccc26d887d0c2e 0xc1c474808d032a 0x16e449d8539022e) (w 0x273419d8636810b 0x18fc4798c392262 0x1aec49e85ef026a 0x24c438d86b70dce)) (q (w 0x29741838029127e 0x16c43fe881d0ff2 0x16e449d8539004a 0x129430b8117128a) (w 0x45c4a2808510aa 0x21f2012c5b91276 0x1ffc4538209175e 0x1aec49e81350c7e)))) (q (q (q (w 0x16e449d808d0d6e 0x38f40128117128a 0x21684185b0804b 0x3a22012c02518d5) (w 0x128489b4117824a 0xc1e07d8b3c832b 0x136e2af84f91a61 0xe442ce8129184d)) (q (w 0x945ff45b383ee 0x1d343a28c5e8b73 0x185e2bd84370fa6 0x423a321c0f702b1) (w 0x16e4496459f8b3e 0x18c070813e8b73 0x17662ec81348c8f 0x1a228dc3f10a35))) (q (q (w 0x251a034cce3094a 0x251a344c93f0052 0x83c2d044ed89da 0x3e2c2ac90368b43) (w 0x12ec4ab468f9912 0x19f435787068d2f 0x1a8e71f8dd28d43 0x37aa352c59d1b0d)) (q (w 0x399c62b46af8052 0x3e607c81348d77 0x61e0e48187038d 0x62622085930311) (w 0x257a369c533171d 0xce2287c50f01fe 0x37414143398e56 0x38747d646e383c2))))) (q (q (q (q (w 0x44400c874a8e07 0x4f40a181850232 0x1f043b8877f218a 0x68c137472583c2) (w 0xe8483882cb0652 0x1f0448a87250ff6 0x7843bf81830ee2 0x1dfc0c241a3868a)) (q (w 0x4d2392c5451d2e 0x8d409a436586ca 0xd3e1a78134846b 0x4d21acc3590269) (w 0xbdc084430b8616 0x40e08181348213 0x4d2079c0f30269 0x3f409a40ef81de))) (q (q (w 0x1b06360813481fb 0x4d211dc23b0269 0xbdc1b442438486 0xc26184813486d3) (w 0x4d2393c2f71801 0x332c09a435586aa 0x1d4664f81348e57 0x4d21b6c2f706d9)) (q (w 0x39dc09a475399d2 0x1d6e76b81348eaf 0x4d213cc2f704f1 0x303409a47799906) (w 0x42e17b810a8f1f 0x3e823e8c2f71f3d 0x326409a47d985ee 0x1f8e7c181348fbb)))) (q (q (q (w 0x4d23f6c2f720f5 0xbdc083462d8c5a 0x206e17b8838820f 0x2592410c87b0269) (w 0xbdc31a483985ee 0xde17b80368c6b 0x4d210fc2f7043d 0x272409a485794ee)) (q (w 0xbde17b84d890c7 0x4d226cc92b0269 0x2b1c09a42418482 0x160e2c1813490cb) (w 0x279a09ac2b70269 0x62215bc9ef0052 0x6f415f487b8a06 0x42e0858c50837b))) (q (q (w 0xafe2a8855f0bc1 0x2212446c1110e95 0x21f2442c0870c32 0x228e203889b00aa) (w 0x22d627f83f520c5 0x185638984ff0c29 0x106c462c4ff1d49 0x235e5c48a3b0e26)) (q (w 0x22c0c280dd0d8d 0xaec214408b8172 0x22c44284871446 0x22e45f8a19146a) (w 0x21bc0f2831d0d8d 0x1dfc40389470116 0x1bd4420883b0f82 0x142c2de852f1e26)))))) (q (q (q (q (q (w 0xd1451a8a190c7e 0x22e4cf88bf03c2 0x79415dc3171305 0xd144e687b903cb) (w 0x121e437899f117e 0x27343dc89011305 0x80c470899f068a 0x28d4451808b090e)) (q (w 0x1b0c50c896d202a 0x248a045c8d7117e 0xdbc65a4203815a 0x1ee440c83a30d2a) (w 0x7841a2863f139a 0xe8e4cf82d3117e 0x80c4378b9503c9 0x22fc1a28a190c7e))) (q (q (w 0x198c59441e5933e 0x1b1c51185e52142 0xe8c21084150be2 0x3c4c43784df05a6) (w 0x22c24784a90986 0x22fc1a281e103ca 0x25b480a850b1146 0x28d43618a190c7e)) (q (w 0x2e6a045c99f11ae 0xb4c0f5863f2142 0x3d6443786c7133e 0x25b480a850b0aae) (w 0x1b0c50c88a30116 0x3a1a045c8d7146a 0x137c2dd841521be 0x25b480a850b1e26)))) (q (q (q (w 0x15ac74341e58e42 0x1c840f287550dd2 0x22c4b690150a16 0x340a045c6b911ae) (w 0x1ba411b41e58952 0x80e38c85170052 0x232449c8ec3126d 0x162428c86e90526)) (q (w 0x2344b482030b22 0x235c045840700aa 0x154497408b9146 0x33243104203880e) (w 0xd044a2893d10aa 0x4bc107820312d2 0x101c02a808d0116 0xc2a045c8d71146))) (q (q (w 0xf4458442038456 0x8de157867315be 0x2e6a045c08b128d 0x2342149c1eb05a6) (w 0x170c72781e51e12 0x40942e243a38b12 0x2b3c27f8fdb191a 0x2a7471086f6882b)) (q (w 0xe6437c89211476 0x4d40e283548843 0xd241168ef2826b 0x15045228b3a8693) (w 0x12a6738909c890f 0xf82285c4f919f9 0x162456043e181fe 0x39c407a843a8a2f))))) (q (q (q (q (w 0x3cbc62c81e48a33 0x1ae46db456b89fe 0x16464198517104a 0x170e56e868b0bc1) (w 0x25ec35c86cf1445 0x19542e18f090ce7 0x10a402388328b87 0x35541fa856b018e)) (q (w 0xf544b686730a8e 0x11e27f85c3096a 0xfdc2a3cdbf09e1 0x9c414a8ff08ad7) (w 0xb401384670cb6 0x177436180c71066 0x1ae44b686bf008e 0x13fc25a83d50ad6))) (q (q (w 0xa563688a3c804f 0x12d635c80470d96 0xf2a013c0270eb2 0x15ae79680f12236) (w 0x9e01385170969 0x41c0d7852d0011 0x6be01386551936 0x34144cf8eff1479)) (q (w 0x21bc31f83130526 0x28ec44d8983146a 0xa4e26086cb1432 0x4b482e864509e1) (w 0x4b627f865512a2 0x417400944b5804e 0x9c27f80c70d0e 0x1ae414985bc818f)))) (q (q (q (w 0x439436386bf035e 0x31c25a89b90b16 0x31e02386c309fe 0x24cc35c814717e9) (w 0x15ac41983c909e2 0x177436184ff12a2 0x446c0788f2d004e 0x13047a94047808e)) (q (w 0x3d44a8812d1066 0x13fc02380c71ce2 0xf642c84047804e 0x9c023895109be) (w 0x32c296404789fe 0x11c009858109de 0x9e27f80270caa 0x15542a586550025))) (q (q (w 0x19542f04047804e 0x31e01385550a96 0xf2421386291d8d 0x3c46380090796) (w 0x11c06384c10caa 0x13fc013854b0aaa 0x15342ac8d62804f 0x31e0fc8efa808f)) (q (w 0x4b638283af0e19 0x1c120a3c2131221 0x1b6415b41af8b26 0xebe36e829392e6) (w 0x25aa1ecd04f17b1 0xa44cf84b58d9e 0x85610a878e8a2f 0x9d44378ceb1a1d)))))))) (q (q (q (q (q (q (q (w 0x3eb422b8a0a8aab 0xc4420e456b8b12 0x322482585c4883b 0x294c6a58e068b23) (w 0x3b421d45c3879e 0x2cb47cc464581ee 0x1c7c17083b88cb7 0x19ce2fc90e885c3)) (q (w 0x39a3c7c5f92001 0x7c480140e78862 0x14e43c7443185a6 0x27e436c8974910b) (w 0x258a451ca010052 0xa4435548c783ce 0x392c6d348d78e0e 0x3922472c53917a2))) (q (q (w 0x1b3c45148ef9546 0x23fe07c815e91f7 0x261247dc8fb12e9 0x15a2483c8ab0696) (w 0xd2c3d0456988ae 0x24a648589c4924b 0x24ae38f8d0b15c5 0x3702499c6cd12e9)) (q (w 0xfc3a649438e3e 0x254625090f4929b 0xde04a8077006d 0xd041d3828918b5) (w 0x257e0958ece8513 0x380a4b2c5b9125d 0x127c421496d9be6 0x26460f285ba9317)))) (q (q (q (w 0x251a4c5c1ef1315 0x39483549998d96 0x26e61a08f4a9337 0x140462c89fd0805) (w 0x27263948e6e938f 0x271a4e5cce71dcd 0x3a5a220c0290882 0xcfc20e41a38346)) (q (w 0xbc22e8528938f 0xdbc697445d8ace 0x159e35789468a53 0x3acc0908c8f0fa9) (w 0x153c7c586870b0e 0x1a1e10585070ab6 0x39f47c58f09194d 0x49409087d5125a))) (q (q (w 0x38b4105868711ce 0x89463f8dfa8d0f 0x141c343807f0faa 0x1fe10589b50416) (w 0x347c48a8f990f15 0x297431f85391b4e 0x141c647468783ba 0x1e2c4da87d48f17)) (q (w 0x1e2e4a38763044a 0x2bbc350c6a116fd 0x1e2a3eac4b70ca6 0x15ec7a7478b8d5e) (w 0x23f45d58cd106e6 0x1f04557881d1d26 0x20c4417882d0a62 0x387c25286df0846))))) (q (q (q (q (w 0x24f4498808d128a 0x239e4b689370c66 0x239c3b1cd490ec5 0x1abc4a386c91296) (w 0x81c574892f10aa 0x5fc3c581cb0412 0x252a03fc07f1276 0x159c3b1c6c90ec6)) (q (w 0x27466b18a568f17 0x1b7409781930115 0x358c6948e530c5e 0x25b4474855b0a9e) (w 0x16e43c5807f0c66 0x1a52045c58909fe 0x372c7a4846f046e 0x297440e8d4d074a))) (q (q (w 0x209c41687c114a6 0x18fc70f86df1062 0x7e44a489471192 0x1c6442a90ad0396) (w 0x16ec7ac85bd0e26 0x24c404689410116 0x18cc49e896d126e 0x1e2c4a2807f10fa)) (q (w 0x13fc37c85b9125e 0x20a44a3408b8b12 0x17c438c863f0d3a 0x32449f88d11292) (w 0x130c0f290ad1e12 0x13fc2c4808b091e 0x2514319893d011a 0x22e2dc892f0f16)))) (q (q (q (w 0x3dac15783251e9d 0x3d1c6ac869d0d36 0x20b440e88310f82 0x1b7c4178aaf0b5e) (w 0x43ac360412f83de 0x42b48638967021a 0x20c44a48771025e 0x108c36f85390a62)) (q (w 0x24f4498808d1c3e 0x7bc3c589450c66 0x22c49d85b9125e 0x1fc43e896d126e) (w 0xec2454193891e 0x42140a08adf0fe2 0x2324086857b1f1e 0x14b45bc906902c2))) (q (q (w 0x42b416885af218e 0x1dc43c18aaf0596 0x20c44178949025e 0x14bc29c85310a6e) (w 0x64c21186df082e 0x250435789471c3e 0x18cc49e8931011a 0x24bc0f7878b128a)) (q (w 0x24dc045893b0b72 0x123c03f887d12da 0x215447385668077 0x16742c988c9218e) (w 0x24bc0f7878b0076 0x21f4045893b0b72 0x30c346403b80fe 0x42b416988c9195e)))))) (q (q (q (q (q (w 0x16bc0978617058e 0x135c01e853100d2 0x394875822f1a86 0x18cc49e89311282) (w 0x2a8c4188771080e 0x2abc77c882714a6 0x24dc04686df105e 0x387c36081ef12da)) (q (w 0xec35789470c66 0x16e4497808b1276 0x1fc43e878b128a 0x1a1c89881368077) (w 0x297431f913b1b2e 0x20bc5578ef9104e 0x2522034c1ef0dbe 0x251c70f80690076))) (q (q (w 0x24bc045893b0d5e 0x2344a086f90b72 0x24dc319893d1262 0x1fc43e84e112da) (w 0x37bc01dc78b128a 0xee01d894b09da 0x24f470f85f10d11 0x19a034c9450c66)) (q (w 0x1f4c3af8f6712a2 0x1fe06c8f690e86 0x17fc3b283e501ca 0x1bda045c6411546) (w 0x1c4c88a8f6d201a 0xfc04540c38aba 0x22e2ff849f0816 0x22c097c0eb14bd)))) (q (q (q (w 0x1b04061893b19b2 0x250431e863f1292 0x2f840dc893111d2 0x2abc5d088271062) (w 0x25b449b86df105e 0xec49a85ff011a 0x24bc4a58633127a 0x1fa061c6c90b72)) (q (w 0x336429b840b007e 0x174203fc49f0eca 0x1b7c4138a530186 0x17fc4b681b9011a) (w 0x18cc49e803b126a 0x19dc46440c38ace 0xccc1b3892d0d4a 0x16e4497808d11d2))) (q (q (w 0xec35789472102 0x30c4a287110c66 0x2de40ba8952826f 0x64e2a985930a5a) (w 0x1e4409b8aef1f16 0x16e406189450e22 0x4dc6d38948826f 0x251c84086df104e)) (q (w 0x24f40dc808d0d5e 0x25b449b803b0c66 0x252c2768def026f 0x2f5c4a44137826e) (w 0x82c297855d10fa 0x3e2c2c38c89215e 0x24dc39784410a02 0x30c4a2803b12da))))) (q (q (q (q (w 0x1a3a117c1371276 0x21f410585031b3a 0x24dc2298e06846f 0x24f44b6803b126a) (w 0x251c36f88270c66 0x17440468449045e 0x251c36f882714a6 0xec0dc808d045e)) (q (w 0x1124319893d12da 0x42042fa8688845f 0xabe49a8633127a 0x1b7c4a488f3104d) (w 0xa433a8947222a 0x24f44b68937011a 0x1b2c57042d18c66 0x8bc4a582d1127e))) (q (q (w 0x24ec0618945173e 0x8be01d82af026e 0x1cbc6448c8b1f15 0xec22080c3128a) (w 0xb4609b893b0a02 0x24dc04685b50811 0x24f44b681b9126a 0x82c43e89690c66)) (q (w 0x1cbc2d0885505a2 0x4dc49d80c3128a 0x37d2168c9990076 0x57a192c41308d6) (w 0x3c4443e820b0a06 0x6e452989311ba6 0x33c09b893b0046 0x2a8c319893d1462)))) (q (q (q (w 0xabc04686df104e 0xec49a896d126e 0x24fc014894700b6 0xc94351436785a2) (w 0x1b044a48c0706ce 0x6e449889410046 0x20bc5d08a53045e 0x2a8c319893d1462)) (q (w 0xa44a386df104e 0xabc04682d1127e 0xec49a896d126e 0x24f44b681b90baa) (w 0x1b7c4138a530c66 0xb4449f8029128e 0x8be01d82af011a 0x252c2c4871d0b7d))) (q (q (w 0x14bc10585030d92 0xd047a58b8110fa 0x24f44b681b9126e 0x24ec06189450c66) (w 0x251c36f8827026e 0x234168893f0052 0xd9e117803b055e 0x25243948b01046d)) (q (w 0x1b7c413822f06ce 0xb4449f8029128e 0x25b40dc8937011a 0x30c4a28633127a) (w 0xec15781371276 0x30e37584dc8077 0xee626803b12c9 0x251c61f87631271))))))) (q (q (q (q (q (q (w 0x15145c041378d5e 0x24bc7ea86c11292 0x6e401d88a70b72 0x1b7c4138633127a) (w 0x251c046896d126e 0x4de09b82af0d5e 0x24f44a483f91671 0x4dc4a2803b0c66)) (q (w 0x1c4c06489908373 0x6e2064c4ff0b12 0x25b449b89490a8a 0x2974360803b114e) (w 0x251c36f88271faa 0x229c09b80690d5e 0x2344b689370076 0x19fc2f0403b92ca))) (q (q (w 0x32488a86150ab2 0x4de35a8cba80d3 0x111c00780092191 0x16243c889570026) (w 0x13fc6ce84c1026e 0x15401241378e5a 0x1a420386cf147a 0x1cb427f8d9d026e)) (q (w 0x1a63678f30804b 0x3752012c6d5004a 0xccc5cb4137800a 0xb6401d41b98626) (w 0x8de3728e24845f 0x1b5451e901320fd 0xd4449a42af8d6a 0xabe36782ae85a3)))) (q (q (q (w 0x9435a86cf13b5 0x9435e89ae86a3 0x35dc36a89aa86cf 0x17bc01286bd21ae) (w 0xd9e01285fb06ce 0xfe645280291efd 0x11045118d831b11 0x1cb42fa83f90b02)) (q (w 0x94157835106ce 0xec2f782ef0bae 0x41ba20bc3671d7e 0xd9c1a884170d6a) (w 0xa821a8c3671e62 0x160445242a18db6 0x105e528870886cf 0x3624223c72d0b12))) (q (q (w 0x2484157904b0672 0xa8636786b50542 0xcb422386b51b11 0xa846fb872d0ab2) (w 0x30741e78a18865b 0x29f44f781150d7a 0x11044ed8a3510de 0x168c10c832d0bc2)) (q (w 0xd4415780250732 0x325a012c3130542 0x1bec22384211c42 0xa846fb872d0dd2) (w 0x1afc157904b004a 0x1b3c84986b51b12 0x1b94798402580d2 0xc2a012c025046e))))) (q (q (q (q (w 0x9436040698476 0x8de14e89c4804b 0x39241e785f51c61 0x276c57d8abe8543) (w 0x2712157c12709c2 0x2dc01d807900da 0x494743432d858e 0x108618c888286a3)) (q (w 0xea11cc2390075 0x35144de44478c3a 0x16248704449921e 0x11ae2fa89b688a7) (w 0x104c205801b1299 0x176c067865c88df 0x1ee1ed807b1f2e 0xef40e1858b0e6d))) (q (q (w 0x122e0b581f70b66 0x13b608881190e7d 0x203a296cda312e5 0x14e415b45678442) (w 0x16062ee80291476 0x168655689551181 0x26722dacc4312e5 0x2f8414545b99656)) (q (w 0x16c4167880309da 0xa2e0728313078a 0x16c2167c45d033d 0x209a22ec4a503ce) (w 0x85c11144ed9372 0x20c01d45d18a06 0x18560518f8c8bf7 0xea30bc6130075)))) (q (q (q (w 0x15e4648461d8c52 0x18ce47c815a8c5f 0x1b544bb4641824e 0x19de11d803a8cbb) (w 0xed438386811f49 0x19dc185827b0752 0x19745098969141e 0x197607e815f000e)) (q (w 0xea132c2650075 0x16002865d21b2 0x1c341da84e702a9 0xb6412e82bd0e0e) (w 0x294401d823b00fa 0x3f4003835904f6 0x19fe034803a8cbb 0x283c74880fd0cba))) (q (q (w 0x1647d80050a12 0x3f400285d10075 0x25a46db400591f6 0x174628182170ef2) (w 0x24446858bdd04ed 0x1cac4b489c50b12 0x85c3bc88330e6a 0x174441242778a06)) (q (w 0x85c281877904ee 0x17461ad830a84ef 0x9dc32ec6cf12ed 0xea343c8fb000a) (w 0x25a45074689846a 0x23ec00282770d0e 0x9de038803a800b 0x1b44509468782ba)))))) (q (q (q (q (q (w 0x94401d468f9412 0x1a5632e8a0e84a3 0x140c34346a392d2 0x1409386a3042e) (w 0x24442c1400591f6 0x160e09888210412 0x1742351d11b1225 0x3bdc3f245d181f2)) (q (w 0x9061ac82408d4b 0x279a357d1190f19 0x1fe455186cb1a2a 0x1cb6365897a8e57) (w 0x305447647378d9e 0x1d8e0fe8a328e7f 0x8f23b2ccd304fd 0x96c19881550196))) (q (q (w 0x8d452883b71592 0xd6c10485d100d2 0x1c32065cdf701f2 0x139c13d83b31a42) (w 0x1f4111806914a2 0x49c41982410476 0x88e6fb87e30242 0x13d434086830805)) (q (w 0x3a8c5c7423d8e1a 0x8f4273c56f0b3a 0x37dc199827b0756 0xeda11ec86310ae) (w 0xc2c11a825b14a2 0x5540388083047a 0x215c0658aad0446 0x1b1c6fb87e30d82)))) (q (q (q (w 0x16742c981788447 0xff41ff8404847b 0xcc411e870d09ea 0x37dc1db8ac905b2) (w 0x8d46ad825c847b 0x96e6858701075a 0x9ec18483b30499 0x49c038825b047a)) (q (w 0x88c07e80ef1066 0x88e0658df70fc6 0x8f636784d712e5 0x16c43fc824d9546) (w 0x1cac2d5425b8e7e 0x1b1423084f30ade 0x33c6fb86c715ca 0x1b3c3ef415b82b6))) (q (q (w 0x33c318875714c2 0x72c39f85b104b6 0x245c07e883284b7 0x5140ad425d90ca) (w 0x8d4120830b028b 0x21940e58d0b0752 0x84c12d80890a0e 0x215c0658aad0446)) (q (w 0x5120adc6c70d82 0x141c43281cb01fa 0x348438341458112 0x1a413d83b50762) (w 0x245c09388330476 0x2194044815b028a 0x2ab4111821304b6 0x37dc36088570196))))) (q (q (q (q (w 0x2b946d940cb8d8e 0x3cf458686c50476 0x219428380890c52 0xccc2734145880e) (w 0x24ac0adcd73155a 0x89c11a814710fe 0x1b1c06586c110ae 0x2c3430987368447)) (q (w 0xec47d80cb0446 0xe2c54f4223800a 0x259c241817b0806 0x244443f81532242) (w 0x444c00881210eb6 0xbbc573822300e2 0x1b1c06581450e3e 0x1c647d803b000a))) (q (q (w 0x1a40a3887f02b5 0x1c400380fd0482 0x23ec06586c110ae 0x357c002803b0d8e) (w 0x1c612989da80d3 0x36ba065ca6d1431 0x2daa0a2c06912d2 0x1dc43781e70942)) (q (w 0x13c20a9c5410ec6 0x24844ed8afb15ca 0x27120adc9c5024e 0x2eea111c121024e) (w 0x93c01d422792d2 0x89c34085ed046b 0x13ac4b4892104f6 0x207c1da87068477)))) (q (q (q (w 0x1a041ac8a510476 0x25a4490827b044e 0x88c6d2843a8477 0x25740bd875b0476) (w 0xd3c1ad859d0b26 0x1c344b48921044e 0x294413d82270d02 0x89e4b4892106b2)) (q (w 0x15045b581531fa1 0x28d445f80fd093e 0x32b4437415392d2 0x72c0e881e711c2) (w 0x127c0a9822316d6 0x9ec1998d73146a 0x1504490835914a2 0x215c4b4835b117e))) (q (q (w 0x15bc6c0415386ba 0x54c2ce88e103a2 0x215c45f822715f6 0x14199835d06b6) (w 0x1a447d814512d2 0xe2c571824482a7 0x1d6c0bd86c504ea 0x1b1450c41e78e3e)) (q (w 0x15bc2d487f91c0e 0x215c29c84a10396 0x24440a3886f0d82 0x25a436389ef1242) (w 0x89c3448d72844f 0x248448881510616 0x2f8c569415192d2 0x28641e78b751076))))))))) (q (q (q (q (q (q (q (q (w 0x2a8c3a84227946a 0x1b14113423b8ff2 0x5444b486c713de 0x1a40a2815315f6) (w 0x1b0442b4151800a 0x3d42120c539044f 0x3f433f42458426 0xc2c757817a849f)) (q (w 0xfdc12e80ef0eb6 0x286423c89db02b6 0x259c3628a6909e2 0x160c51a824f0446) (w 0x27bc120815115a6 0x5140a989690d8e 0x5ee47d800500d2 0x88c4e2896703cd))) (q (q (w 0x248448881fd0b06 0x79e185867f12d2 0x79c07e80ef1389 0x2c0ad40fd92d2) (w 0x8ec2d441e78006 0x43ba11dc4f30ade 0xa8450c824314a2 0x128411d83ff1446)) (q (w 0x1c7c569822b03ce 0x5e40a3886f0396 0x2c2c1812712ce 0x27bc120815101fa) (w 0x7f400281530d8e 0x24840bd8911019e 0x1a447d814512d2 0x15c316803a82f3)))) (q (q (q (w 0x101c250823b07fe 0x53c0bc815b024e 0x51c43781cb15a6 0x54407e800b0006) (w 0x54c36389ef0482 0x24840bd8911000a 0x1a447d814512d2 0x5ec07e81270c66)) (q (w 0x1b1c4f7824102a2 0x1a40a2896902a6 0x228a002c8fb000a 0x14e43ed400b8c82) (w 0xec3ab8a1915a6 0x267c2b7859d11c2 0x1d5c7038a1880d3 0x3cac07ec7f90076))) (q (q (w 0x19a0a2c99f0a72 0x1d7c2078d6d0036 0x1f1c3fc82a10bea 0xf3c7038a230f2e) (w 0x28641f583ff0fee 0x28ac1e286c509ea 0xc2c11585390072 0x15ec2b981270262)) (q (w 0x267c11381dd028a 0x21bc07e8d6c8037 0x14e400d88e10cb2 0x27bc034899f044e) (w 0x2bec2818a0f09fa 0x2e00288a30016 0x2a5429885371ec9 0x34b200dc43118d2))))) (q (q (q (q (w 0x44e442c403992ba 0x12033c977119a 0x1b0c50c40699fc2 0x1a40148ff881fb) (w 0x2ee401d4005800a 0x1ce0fe807280d3 0xea0a2cb490009 0x1a8c0a288bb16ae)) (q (w 0x135a0a2c0290e36 0x1fb44588747190a 0x1a8c35b901716ae 0x1a2c38d80050052) (w 0x1b5c0a241478bbe 0x1adc5ab88b8828b 0x53e38d80290d46 0x5140a8c0290785))) (q (q (w 0xcc01d41458db6 0x1be403780708067 0x174a037c4d10dba 0x14e431f822b033a) (w 0x3ffc5098a1d101a 0x18ac80b80890e36 0x1adc28480290732 0x1c636e81451146)) (q (w 0x274c4ef8539028d 0x23402a806f00e2 0x51445185090732 0x3a8202ac5df0dba) (w 0x1a8c4ef871b16ae 0x1437484d10052 0x228c284806f00aa 0x1c61cc81450dba)))) (q (q (q (w 0x323c4da8f351065 0x3bcc1a588c30412 0x3ffc50e880d0456 0x18ac80b80890e36) (w 0xe6435b806f00e2 0x228c2848029000a 0x177c34586dd028a 0x3cd202ac03b00aa)) (q (w 0x121a037c121056a 0x231c45c40718afa 0x2812046c6b710d2 0x53c20f41479cca) (w 0x5fc0a3814f8e36 0x1a2c732849f011a 0x5144518509000a 0x23602a84070dba))) (q (q (w 0x14240a3c0691471 0x54e36e81451146 0x514451850900d1 0x3a4477415b8dba) (w 0x2d5c2d488bd0ff2 0x237c20f8a1703b6 0x4e4175856f02b6 0x12840a9871b0d6e)) (q (w 0x142401486a3000a 0x101c36e81451146 0x54e046853900aa 0x2340a9806910d9) (w 0x1b740a288a30a12 0x107c5ab88bc811b 0xa4351871b00d2 0x1b740a288a30a12)))))) (q (q (q (q (q (w 0x14240a38055080e 0x51e36e81451146 0x126c40f82451065 0x54e10985090052) (w 0x230c0a98e2716a1 0x51c3458e65029e 0x1b740a288a30a12 0x2341098055080e)) (q (w 0x258c0e8852a828f 0x53e0928e65093e 0x107c1b68dbd2245 0x53c51c871b02ca) (w 0x20cc03b815f0062 0xa435181530242 0x42c02a84070dd2 0x84c268814702fe))) (q (q (w 0x5144518509011a 0x142403480050dba 0x23636e81451146 0x18ec06084810155) (w 0x1dc109827105d2 0x1ccc38d8a1280ef 0x20cc5a88f1c8217 0x19cc03788c31cb2)) (q (w 0x284c51c8a1d042e 0x1b9c0148005144e 0x234085841f0d6e 0x1b740a288a30a12) (w 0x28320a3c055080e 0x282445b8a070ce6 0x107c0a3822916ae 0x142401486a3000a)))) (q (q (q (w 0x42c35b8055080e 0x1b740a288a3011a 0x514451850900d2 0x42e36a808d8dba) (w 0x142401481210935 0x53e0938f1c828f 0x396422d907d1c15 0x85c368814f1066)) (q (w 0x1be42848029000a 0x101c0a3815b011a 0xf3c36e81451146 0x25dc02a85ff0076) (w 0x260408580551cca 0x3c6a02ac15b0216 0x154368810b8052 0x2363a08055811a))) (q (q (w 0x4e4724856f1521 0x129401d862b13ba 0x23042d0887101d2 0x140e582090426) (w 0x1b9c5b084d10052 0x1adc50d8399150a 0x1ad4284808d147e 0x15436e83d91146)) (q (w 0x57c15c8e5c828b 0x36f47f48833077e 0x1a2c351841f029e 0x2a14373814500de) (w 0x1ad40468a3f0732 0x1541ec88a30a12 0xea037c0290dba 0x2a1403781459b3e))))) (q (q (q (q (w 0xf644518399011a 0x28da037c6dd00aa 0x142435a806f00d2 0x1b7402a83d91146) (w 0x1be36c897280ab 0x15636e80550525 0x1bd2046c62b0075 0x1520a7c34b0a82)) (q (w 0x1cb44c140558d72 0x3cfc422896100aa 0x56e130803a82a7 0x25840a9805520fd) (w 0x10b20b2c1530d9e 0x1a8c1e483cb0c3a 0x3cfc0b288330d5e 0x1aba0bcc50709c2))) (q (q (w 0x5ee28384e1044a 0x2df20cec0290d29 0x1c120f3c7071f6e 0xc441d0423b8b3a) (w 0x29441de42418682 0x140c38142438e3e 0x17e43018a22848b 0x23640ea888e84b7)) (q (w 0x774450425d96b6 0x4184447426183d2 0x3ac47224271a0ea 0x212c0f7886684eb) (w 0x7ac0f8888e8527 0x23840ea889a83d7 0xb66255889e856b 0x78645f81e11135)))) (q (q (q (w 0x3d1456f8ce31b99 0x42aa174c1dd067a 0x93441343098632 0x1b1418a80e50dbe) (w 0x25cc3018e6512f2 0x936374852d0262 0xc545f286c517a5 0x33e446681d70846)) (q (w 0x25ac12689851abe 0x25d424f84070612 0x4c44b986030d9a 0x2a8c35e82f6849b) (w 0xc5436f882705ef 0x260c30184070d82 0x260c126852d0262 0x88484b424d92e6))) (q (q (w 0xfc23a8a4d0f9e 0x14c429b8cd90816 0x127c34e86930556 0x19140358cd2807f) (w 0x6ec0cd819716fe 0xea0ddc095040e 0x2dc0df816d1fee 0x494103806b0142)) (q (w 0x166c7bd81bb012a 0x38d20ddc8f116f2 0x88609281bf840e 0x65c110816b1089) (w 0x81c47881bb0c8a 0x2de42cd8f7b012a 0x5b40c587648377 0xec56681c71a22))))))) (q (q (q (q (q (q (w 0x81c47890fd0376 0x48e050806b0246 0x18545ed80951615 0x2a5c01d88eb00b2) (w 0x1ac1038b790376 0x23c40918faf0142 0x18547d74059a1fa 0x211404180f7011e)) (q (w 0x43f40dd829d0076 0x16610388f100b2 0x3dea035c43d02f9 0x3b62041c5630aa6) (w 0x1c5c44b40a18e3a 0x5f682c86d28247 0x3dda0c5c6270075 0xec351826b0c26))) (q (q (w 0x88636582728377 0x882139c6d71069 0x1ad449442218d92 0xc2627088330c22) (w 0x23d418489031c71 0x2054892826b102a 0x3dda135c8152266 0x4c40dd43098c4e)) (q (w 0x2484184803a8377 0x9ae1358833222e 0x2c02184c1252255 0x11144294319879e) (w 0x9ac21f843b102a 0x13602681bc8663 0x9aa0dec4c103c9 0x1432741e58022)))) (q (q (q (w 0xd3e0148ffe84d7 0xa4a1b6c5070a35 0x1c742c641eb83d6 0x12e082804a8527) (w 0x3a12082c55b0d4d 0x1664694438b8622 0xe8e27f83a28753 0xb821d5c5030ad5)) (q (w 0xe3c4a142e1871e 0xec60148dba875b 0x398a1d9c31f1d99 0xc03b43bd83aa) (w 0xf0e013861a80ef 0x3a0a1e4c0291aa5 0x141c23e43f78c02 0x100e0fa8b7687fb))) (q (q (w 0x87a1c6c38d12b5 0xed426c421f8262 0xb7e10082de876b 0x4d2202c311129d) (w 0x1c4446b413583ea 0xc963008324881f 0xb0220fc2010ad9 0xc741c340a98152)) (q (w 0xe1e0f78b648583 0xea218c0e32011 0xb9401d42e385c6 0xb9e173803a85cb) (w 0xea176c2ed0075 0x183401d42ef85de 0x1186311803a887b 0xea23cc6190075))))) (q (q (q (q (w 0xb7401d42f185e2 0xb6e16d803a85bb 0xea12cc2590075 0x22401d4087810e) (w 0x1f603e803a8113 0xea03cc0790075 0x8fc01d406d80da 0x206040803a847f)) (q (w 0xea12bc2570075 0x98c01d425f84be 0x98e094848a8077 0x38e223ec53319c9) (w 0x2712241c8af0f62 0x120c1fc44878d6e 0x111421d83cb1066 0x399a1fcc6cb087e))) (q (q (w 0xfe4243443b821e 0x141c044842c87f3 0x11163668834887f 0x5438f82ef1631) (w 0xcc41a0834b1002 0x35a445740159066 0x38e41e588330d96 0x6ec419890b0c2e)) (q (w 0x3bf42ea41bb9066 0x1b9a241c3cf0c02 0xa40c588af0246 0x48e41981bb138a) (w 0x22bc091850904e5 0x48e0dd89c50052 0xfe435b82211389 0xf2c2f241bb8b8e)))) (q (q (q (w 0x209441986751aca 0x11ac0618a1e8443 0x294c55180e5079e 0x221c18988448187) (w 0x3af420942738246 0x994404805b08d6 0x1f1c11587e50797 0xf3c06182a11c92)) (q (w 0xbbc12a87310bea 0x199c5e785391002 0x48c44380e50662 0xa445788330316) (w 0xfe63978ab28663 0x1f5c139833111ee 0x2714419818b0376 0xd0462941bba226))) (q (q (w 0x6ee0dd912684e7 0x88641986170441 0x1114198c1bb2215 0x20d40148fc88827) (w 0xcc441a8f890662 0x121e4e28969088b 0x83c65c448ba226 0xc8c0f78d588937)) (q (w 0x126e178849a8957 0x1e406044d9811e 0x68a273c09105ca 0x28ac45f8fc7068a) (w 0xd9404b41a39136 0x40c0d98f91036e 0xddc60c9088812f 0x2a8c67641b3862e)))))) (q (q (q (q (q (w 0xca41d081b78f72 0x113c3e1877502d2 0x16ac2d8852508da 0xf406b41698a76) (w 0x50c19482a7050e 0x1f043b883a1074e 0x37c0b488031bc6 0x28ac4cf80c50a76)) (q (w 0x6455540d79386 0x1ad44d040df803a 0x13ca1b2c25502d3 0x265a227c12515f6) (w 0x13c6014889300aa 0x13ce17382dd04fd 0x7cc092859d2045 0x149624a90f08a37))) (q (q (w 0x29a2295c3411d95 0x28ec1ec841b15f2 0xc4459f90c487b3 0xd9e2c383668837) (w 0x30f42d782a908e1 0x3ec2154c1ad19e2 0x1e042d782a9092a 0x1dc44018cf10ece)) (q (w 0x68a154c1d7027a 0x68e45f89c30a8a 0x3f1c0f083171865 0x42dc5e244718262) (w 0x2f22a9c9db10de 0x1f465440bd85b6 0x8ce01182328ad7 0x3d7a0b2c27702c9)))) (q (q (q (w 0x3c4245456d867a 0x16368208e708b07 0x16346e885510d3d 0x5c406645518a16) (w 0x33427986ac819b 0x19d44b082210c2e 0xde45df41718df2 0x1c5c0c586e68b37)) (q (w 0x174636c89768b43 0x5922b4c5690851 0xbc413a41658006 0x17561788d2684eb) (w 0xace13282b302b5 0x121a173c2e704c9 0x71c0b5816d014e 0x24403b40a78386))) (q (q (w 0x24621e85e880ef 0xc022efc06d1b85 0x340f245ed81a6 0x1b0c2f941e5800e) (w 0x185c11a8fd88be7 0x184630e90388c1b 0x2400780130915 0x15362ac854d0c27)) (q (w 0x1ac22acc5871381 0xb742f586ab16de 0x17ae30b82350cf2 0x244a98459137d) (w 0x7fc70a8d9d0b76 0x15347b685030dca 0x437a30ac58910be 0x1ba40f280c9008e))))) (q (q (q (q (w 0x18661a384de83cb 0x7fc2668077082d 0x140c7d683ab1c2a 0x1de2c48df7048a) (w 0x111210cc2190bb1 0x21ec0048013001e 0x184a004c3ab048a 0xbbc6a08b7d095e)) (q (w 0x3e33a8e570c2e 0x322420090a30c25 0x118c309401389ee 0x13fc56785270b8a) (w 0x9dc03e8444848b 0x3c3402780b684ef 0xb94132803b0532 0x93444042998bf6))) (q (q (w 0x1b744bb89711302 0x10063a590648757 0x1082226c3eb0899 0x1e6c21b44218646) (w 0x1fe269807e895f 0xd361c183850699 0x2e604780790171 0x1621c1cb671031)) (q (w 0x22ac42c88cd0106 0x7740f481f10f22 0x205c30940599266 0x18d45174083886a) (w 0x149e1e68da689a7 0x447a2ecc07d0915 0x217426e461b8922 0x2612311c7a917de)))) (q (q (q (w 0x11fc2e042f785ee 0x1c4c37d91150aba 0x17640af46278b12 0x140c07c820b1e4a) (w 0x18a616d827e8bb3 0x122a315c0a50c25 0x1e0088007001a 0x361718d0b0775)) (q (w 0x1c5458c83630412 0xedc1638fd28023 0x1dc419083d68c5b 0x18c64178aaf1062) (w 0x18ce44e8cf910ed 0xedc171822f0fb9 0x25c231ac39103ee 0x341e0463b8d9e))) (q (q (w 0x1906390821106b6 0xedc1638cb51091 0xb7c03c83308c8b 0x107c0c8818f0bbe) (w 0x64610682ed076e 0x14cc29e86eb0c6d 0x107e1048b4e8663 0x1e440c987d50c25)) (q (w 0x12546e646378e22 0xba425783a68c9f 0x1f3c832837d06e6 0x20c43e08ef90c9e) (w 0x20bc5578cf1078a 0x19ce1698ba28ccf 0x1d1434688fd0f29 0xf142188cf30226)))))))) (q (q (q (q (q (q (w 0x19fe072828314aa 0x59a0dec1bd0f99 0x6960d681a50ae6 0x184a333c1dd0ccd) (w 0x7ee0fd90e70b3e 0xb9a16bc79d05ad 0xf445f942e78d12 0x331465988aa8b3f)) (q (w 0x10bc2a7891e8d07 0x130c0438f59041e 0x184a217c4ff000e 0x1c2ad854f13a2) (w 0x162438e8e6f09fe 0x156e10588fe8a9f 0x48a346d03310d5 0x15c15946958242))) (q (q (w 0x14b4311405782b6 0x1af44138aa3130a 0x56e18a8f931102 0x188e47181d71139) (w 0x43ac3278cf10361 0x2abc418877103ae 0x1f7c5f741b1905e 0x6c44668cf9130a)) (q (w 0x25e4440812f0b3e 0xf144be89771f26 0x209c529883117c2 0x3f8a0d8c3150dbe) (w 0x21c132459f85da 0xd6c31a469f85da 0x29743ef86ec8c6b 0x8bc88246a38a72)))) (q (q (q (w 0x3642117c211077e 0x165c10e43bf822a 0x1ac46558613098a 0x19f47368adb16fa) (w 0xf1c488827b06d6 0xd6c1ae80050e3e 0xfc1fb421d86b2 0x20740978cd90116)) (q (w 0x20b45f08ba1155e 0x3b244188827105e 0x25dc4bc8bd3063e 0x25c44be896b1302) (w 0x1164264403f878a 0x24c0608f0d0546 0x4be35e89848117 0xc7c764882711ca))) (q (q (w 0x26044bb9099007e 0xb0a01fc97112d6 0x13c2f385e907fe 0xfe367803e809f) (w 0x185213dc6cf0755 0x82c5a742a38e26 0x9dc4c28f0b1156 0x140c2c481ff18fe)) (q (w 0x3c7c36787370546 0x1b3c84c403f807e 0xe4c7e086128587 0x4c427682f686b3) (w 0xc7c36f86cf104e 0x3a3c25a803f0586 0x9dc0ae403f8dba 0x10fc1ed817a85ef))))) (q (q (q (q (w 0x9441fa84790112 0x2f3c32e417b8c16 0x3c7c1aec6bd1ad6 0x2bac2f0417b82f6) (w 0x141c6e883a906d7 0xe4e1fa84790112 0x43427a43a99e3e 0x7bc3259085078f)) (q (w 0x25f44c089770cce 0xc7c36f80e507ea 0x1b3c4d343db8d9e 0x1be40bd83a907b6) (w 0x389439b803f096a 0xfc45a8e2482f7 0x122a01fc17b0e6e 0xf343098f9702e6))) (q (q (w 0xbfc26a8d270456 0x2aec2fd82f1040e 0x210441d885917c2 0x1fe437880cf1ada) (w 0x22ac29688e517a2 0x3c2c18f897112ee 0x430c6b586cf0682 0x1cdc01f86bd0c0e)) (q (w 0x79c30941739e3e 0x1c4441881af0f82 0x261436f80590f22 0x185c33a89b312ee) (w 0x9d40f340598e6e 0x6bc11d861316fa 0x1620bdc7910e22 0x5ea02cc31f0d9e)))) (q (q (q (w 0x224444e86011622 0x185c33a80591112 0x2e0a02cc31f0e6e 0x1ba44bb8bd30a5a) (w 0x1641a086cf02f7 0x192a02cc03f02e6 0x1c4438286df0c62 0x26144d9897112ee)) (q (w 0x19d44be86f9078a 0x6720b9c31f0d9e 0x1641ae8173179e 0x16625a8737007e) (w 0x1620b9cb1d12ed 0x389439b803f1a92 0x67625d861280b3 0xfc02c84531c49))) (q (q (w 0x744582403f8e6e 0x41e445585b5119a 0x261424f801119f2 0x26044b88bd31102) (w 0x25c4126803f000e 0x261435e86dd1302 0xbe46e3401192ee 0x14e44bc817b07ee)) (q (w 0x8f202cc9711302 0x20641c18aa305f6 0x79e37e86ff0c8a 0x31b40f3800d1631) (w 0x82439b80070d02 0x1394275815c801b 0x79e1db82590e1a 0x1fe453085271c31)))))) (q (q (q (q (q (w 0xe4411c829900ce 0x10f410485391a16 0x31b40f340678e6e 0x8242f385e5046a) (w 0x31b431686de83cf 0x19c0f38681001a 0x22ac1048059087a 0x42641d5849f1692)) (q (w 0x1cdc003898112e2 0x360088539007e 0x222444c8e651121 0x1b3c00689768023) (w 0x4bc4d381b0801b 0x3420389050726 0x1663678737007e 0x33bc46682630441))) (q (q (w 0x21640eb82ed00f6 0xc0c81985b10456 0x1fa45518be10ff2 0x94436f823d0d22) (w 0x1f7c199860b02b6 0x22044558bef165e 0x241437c86dd1f26 0xc543ff86e9080e)) (q (w 0x1cdc1c9803f08f2 0x3402c86cf0a72 0x184a006ce250cba 0x19d438f81af1dba) (w 0x1c7c5be8e2500b3 0x3417786170cea 0x1da006c03f0e6e 0x19e390800f0726)))) (q (q (q (w 0x1b7c31e8805104d 0x417c06486f717a6 0x38842a686bd12f2 0x42203bc7212026) (w 0x17840cf8079163e 0x178c25e8093016e 0x21640328f3680f7 0xb8c1af804f00f6)) (q (w 0x3a9c685839119de 0x10f476e85e30e12 0x209c3b883e512f2 0x42644b886df1062) (w 0x1ffc45582110746 0x3e4c4408077130a 0x1c8400780070df2 0x389403383150b12))) (q (q (w 0x1b3c39b803f001a 0x290201fc227001b 0x25dc3ef8bd30a5a 0x265203bc6c50dd2) (w 0x1da097c98d1cca 0x1b7a03bc03f001a 0x1b144d387df164e 0x25ac4bb84210a5a)) (q (w 0xfc03b83930dd2 0x80a03bc00d0e6e 0xccc662848301f2 0x14b4362817b12f2) (w 0x35244b5897712e2 0x3403b86c110ae 0x369c413415b8e6e 0x1b144d98bd30dbe))))) (q (q (w 0x35244b589770842 0x1dc360885702b6 0x30203bc00d0e6e 0x56e0fa809305ca) (w 0x185c16e82350075 0x3894367807682f7 0x1dc002827a80ef 0xf3472041af801a)) (q (w 0x29045e58133010e 0x209c81986df10b2 0x269c3ef86a314c2 0x1b1436785391102) (w 0x11e41fa8905007e 0x1dc00281af080e 0x99c737001a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805979735667294212),(2,12953264180),(3,163),(4,631418941572174998429397884981),(5,5172628524015820398903995317010484),(6,1148534461332889653),(7,9445881516150925041857),(8,594280135008082811167705833496),(9,9445818456958974992544),(10,631398387176599618456985772085),(13,94294716664885927666412012944408753800644194486960145),(16,1315106069726666765),(18,139103321989175),(19,123709488275657),(20,2040039),(21,381133200089176662834775445725604055498756),(23,116561655931021),(25,136904297742360),(26,18135916674775919785852948),(27,343039356096065238184764990541848325955637),(28,631425893744305124420301193336),(29,127555161342088),(31,1148534461534511189),(32,4685909879624235917343),(34,84627500849881825581146119),(35,76472860120872193237770402),(36,126455515504777),(37,8043753310768690602117),(38,113262516691087),(39,8560329699926480240783),(40,67102725648525156399890567),(41,574474001738252496559116836999),(42,16711688345),(43,1044961570743156872),(44,77077913376038259464437953),(51,9408879932815282020505),(52,136905372664001),(53,626459623230327427493937692812),(54,9731907719),(55,14227923028),(56,314474552489378214395135647773),(57,7969898769481171411079),(58,84931650928313030515466272),(59,9408848400469520752725),(60,9731907717),(61,1471364104500573205507802627010985283549483533392059416629),(62,10268778629),(63,17678402926233532644006181446561602998717124935318933508104196),(64,13490004101),(65,77076548127786584186790038),(66,240188175866946180767973294100),(67,13490069641),(68,13490135177),(69,326708294684930341953505692676495208751240),(70,16712016073),(72,127008962560166),(75,631407152220891777286089515060),(76,65894057934701073666195510),(77,41210530509533317509903960959219826808),(78,108312969576589),(80,77077913344507014826090704),(83,36889930966756450204000665196936855672),(84,42207857213995476752897974104795373703),(89,126458064961591),(90,34156139369260889183625233),(92,7674566196924947480709),(93,4219248806174810695723536633364614),(94,7674633752569565028492),(97,8458074320866134392080423404871705),(99,77380144799411770892738717),(100,77078356133921527313391817),(101,614087172869493162724177911881),(102,842259452048605331),(107,185593171259553455371316780602849397089811107699417101),(111,227799103071303192964608630789),(115,262473513872351470606270898180),(119,84122639949876),(121,86321663205428),(124,86321931657268),(126,136353737015396),(128,309519165776233357734404456468),(129,86321663090740),(130,8302034751047588880529),(131,5756068781163868618805),(132,7822104116319625445429),(133,16710942820),(139,7969961819875954598036),(141,4612068855185596981273),(142,212945636025492529259076435972),(143,136905304825968),(145,84122438516868),(150,1148548761762930849),(151,564561111289226873199542313024),(153,631421963849830553447153016917),(154,5172564143275981133106339327909940),(155,86871620378757),(156,77380661330763833635692744),(157,227806659411078104409348145160),(162,140754200223945),(163,1121514518138265747),(165,999917328065110169),(167,14020088505352818434077),(168,17047691318),(169,534855084593270819324681027638),(173,7674624744820420255880),(177,2150128559605231334346751075393563),(178,7969961830873352577159),(180,136902083575872),(184,23295369906022628412236832506496938878458766983300),(185,67705454271614328515248181),(187,62644372528641823097257367925462081544),(188,64987622022591356651765892),(189,132506654728328),(190,14020088499305101885472),(192,152464114477142015958780081212701322723377),(195,67102393467518591308046478),(196,9408875425917187055816),(197,16712081641),(200,36890438078998485700271514122775044149),(201,77380661434344975730475165),(202,12986944727637813354513),(204,999920078253678749),(206,1085491219885859022),(209,41209232301602419438904131539012427832),(210,389329885011952274136308944037612114558990),(217,67958505452747866653790152214800703496),(218,557121078272726585324201902213),(219,1445708812404367385),(220,57123774357347710670127124),(221,9187446902900583858229),(222,68010194902618253036880031),(223,707149264204210309),(224,17614096554156082378927485722017472516),(226,77077212143019243320066193),(230,138555177050236),(240,9150287705672744706081),(242,9408979020254092648649),(245,1008889889078911009),(253,631411082262823192958776557713),(255,8855437073259546484868),(258,9408852908468805836959),(266,8302007694811181654068),(268,77380661308229888955785268),(270,5172611206155225509463817572335668),(271,299615644354983537675883167761),(273,9150553418602596302968),(274,1040449724912705683),(276,77380661330765482903134408),(279,9445746381771072880797),(280,1315079681447600132),(281,1315106069726666773),(282,15503581351),(283,5030587293579843824550280906702968),(284,15369347237),(287,15369281669),(288,96718677547956825695363104),(289,631422264937465707556729274528),(290,77379997225455333127299232),(291,136903425777748),(293,32040297616812779986280454),(295,103364361756724),(296,15503515783),(297,139654688473160),(298,136902150586440),(299,11208532105),(301,1117019159009239113),(302,1008893188150665249),(303,127555161342116),(304,711654509541597217),(306,127555161325704),(307,8194885799887981708993058002346016),(308,6247229765882245932744864742653958),(309,106111194005528),(310,8032775134194596046447699812532256),(311,311992928758686608703401328670),(312,1008892088639037473),(313,314474552304843221314440699936),(315,84122438541365),(316,1135012671898640437),(318,14228070484),(319,102266259734690),(321,792374714829082662683344633876),(322,1711436584655921197),(324,940931148534436962450360606752),(325,170157800778038081394164535987384625602564),(326,15385147558008480768045),(327,37782510891631169438613533),(328,105016045478050),(329,9408924968811891384480),(330,139654620708967),(334,8191345248066774179987),(336,31133566511757490439618580),(337,77078356133924826183819417),(338,11437233557518913232918),(340,692767311949644913792713245431690262156911163588374347796),(343,74961592138833777457561672),(344,12987070831176628543513),(345,1044961568394117254),(346,9150296712871999447073),(347,116556286443604),(348,126456656355462),(349,1116958682648092697),(351,1080985420899664029),(352,38385793119739175319576596),(353,131954818097257),(358,136904230830164),(359,41875225651923098187490784342059417740),(360,136904298790984),(363,14315177831297999798288),(364,139654688079896),(365,11879702673),(367,4462608014786254088084278891085960),(368,1148550409084174511),(369,12953460909),(370,11879686289),(371,1085495065156059188),(372,32154296157679423470220414865566514355998795612191),(373,1148554808607121567),(374,12953460881),(375,16174817457),(376,16174686353),(377,9445818439364976550033),(378,136904230862944),(379,7969714099905612628021),(386,1693419987928686648),(387,7969952819276588228761),(388,1148536115768320153),(389,103365100077108),(394,83571004350517),(396,15385039467770274029593),(402,812125239503877955159625072648),(406,614066621905435571060833452081),(408,4103507276490550193379988303330092996650025004),(412,1139543211641413805),(419,1026935627428962436),(420,37783101291044110783127597),(422,2515281253486273311524908765011996),(423,1157562001888428096),(424,1116980129031184504),(425,240188176051413634149855207444),(426,851275997957562420),(428,42540468506029793045370190432574890141),(429,106115556941876),(434,1121464484452958272),(435,9150598493086072537208),(436,9298023808194401632309),(437,594281344598273487363777282184),(438,968387732828315801),(442,2576128492272046993798201755557932),(447,36573843258877928788131872),(451,240180014953567493364711079956),(452,309514329408669447832150990873),(453,11363577191111229612061),(454,477901982886594815883943747725),(457,9408920468510463303833),(462,139653413404744),(465,9445881507353758081184),(468,77077876478037715384737816),(470,140203907358895),(471,16711843924),(472,9445881520549575508174),(473,11363739320697680535572),(474,5213094309532466412485082046595124),(478,11806208971389683359769),(479,693275741587137333050879500313),(481,626470506219336878835113705648),(482,67),(483,122060220710935),(484,77078319199900433626169534),(485,38824794912303859213349429914801790344666483859524),(489,1531279404347588613),(491,58491711151697928791387780509860093977),(492,77078171490804116369670264),(494,17047691319),(495,1031444175261311109),(496,8449599696438547390597),(497,1026937276964864197),(498,1878056575655550996),(499,66498890031626076663390340),(500,1026937276964839556),(502,99135754595081671299113028),(503,6653437518339196800118881595760708),(505,1878069770600488980),(508,1121528813937500375),(510,532374972757682964120619630737),(512,3568273057008357710966122218747228185696452612),(513,544757999522153730336105742449),(514,210469454010727376716709494813),(516,1029991805052620599113290031121),(519,631425893486037195491114459298),(521,657599221734514741),(522,633900261816934025358023565432),(523,9445881505703014006946),(524,16913318012),(525,8194373286363085913980289862074388),(526,38385793119740276307656724),(527,7969862720892540354693),(528,864774699459551289),(529,36573843403009610880581664),(530,123709756268701),(535,70125999572398989697589393),(536,1531270604227944453),(537,12839492374438441771036),(538,9408771827179080376470),(539,15053020595190753755202),(540,139654084739184),(541,119988581118641326698717193),(542,15638257893),(543,8560257634635324358809),(544,1121520016971981000),(545,37782510914143669815861273),(546,80273342496821),(547,16175145189),(548,3925101313739088668212658934113614508121653279),(550,12101960385860158988361),(551,549710364511139938023779254344),(552,299612925157333125248449970207),(553,1148550411634614487),(557,139653413044252),(558,12987016787981905403921),(560,15638241481),(562,5111761501465224958596606862622853),(565,13134568225872584286281),(567,8296317647994327530687072294838290),(568,5030423855269040475974830789959702),(570,13577312604388730724423),(572,15638257865),(574,12987070831177366765599),(579,80273342496888),(580,65968618546274667738533336743011336213),(581,9798992004),(582,557140118928181498678174949518),(588,12986944723789791436832),(589,8892344039765556953224),(595,277323052425788736680382013444),(596,5030582340612753309935096401281144),(597,36573843402994766131363865),(599,2292174755704676234238833057022001),(611,7822320286348798533641),(615,139653413011480),(617,1711506409751666741),(620,8892344039765556920453),(621,7933059331129169125523),(625,66498779238544706425299091),(627,936843840987472005),(632,136896043286552),(633,132503634845858),(645,1148536116775346377),(646,9445746394416463192209),(647,1013427027905290373),(648,1967621538213623217330177058218004),(649,959377231817392261),(650,977398225181523992),(651,15503720512),(652,4462664967283202742408972254486662),(653,631421964071191470239590359193),(654,25692182676224067458203656),(656,9408812373319756275844),(658,106389641527147772424486943),(659,1878109354898235477),(660,1148557009375445055),(661,11363757335096324431892),(662,1135023660840230966),(666,2535563671855448907461402672087084),(671,12986944719391476154397),(675,65289927296000907242143879),(676,1121515609998917656),(679,9408924968811555791005),(680,631415616694129672019758039197),(681,6653244428708837631189820144926745),(682,5030515478852723785504544193970192),(684,77380144799410672119767247),(685,8302007697010741805108),(690,7969961819875954598024),(691,13318932063474063417350),(692,41875225674211459761850737610986848392),(693,1013427027099984005),(694,96718234826099056733233197),(696,122408425186410819356295234),(698,37782510914146418796437529),(699,76166496054799190748373046),(703,2555846082063747991168796903096350),(704,9298199461219823001693),(705,959350843269759108),(706,16711147622),(710,7969952819826344042629),(711,2039935),(712,42540427928838137373727211241558245496),(717,19647258425753687946420244),(719,869299194304897169),(720,140204444623064),(729,9408807857625299656851),(731,343040685466027991641699281211697637982344),(732,623994323171292798251346698293),(737,1032479775533247784055673954340),(742,309519165776233375327597371445),(744,15033229408),(745,13134590746619634556964),(746,8892253969423082332296),(747,9335137996365679403184),(748,68010268676051859934429236),(751,6493974577307047788679),(752,131956026753228),(757,633898146417930431326113570884),(758,11363464596172608577555),(761,9298194958170220077161),(763,1080990369707925609),(765,10268844169),(766,14942245541958624911366),(772,16711122998),(774,16175128751),(775,37782326446710079747432477),(776,9445818463005617758384),(777,14631420108),(779,16175145191),(780,564567156804165031434153787524),(781,12986944727638216351775),(782,16175145161),(783,38386973855492673059938324),(784,96718234826097957221376017),(785,9297870665461944557601),(787,631425893449107672498221351069),(788,837766849014022289),(789,981896879624298639),(791,12987079838376689000465),(793,77076953969662604282675224),(794,9408708761391067275316),(795,631425893485933593455546876061),(796,72543740499637508886487197),(797,13422764104),(800,9408852893621438849076),(801,7969714102104837243013),(803,84627500849889521692753925),(804,1950149352387682324),(805,1004420922859765790),(806,307042076661112988414421516332),(807,12987016787981033013279),(808,77380144830940816776732848),(810,123709488226505),(812,716156463324733575),(813,309517654212968340239942066196),(814,15033376864),(815,1148557009375518910),(816,633897843965317322347839201425),(820,8117414155484079988869),(824,160950945671164970507236982804),(825,111225344864159682557124625),(827,11074052148),(831,2084433416142897909742993993735724590442824603023100272649),(833,940910597939471890891475001398),(834,68010194893611054184792209),(835,972865490711134343),(836,11611185204),(838,871579306204706810774376120345),(839,139653413601376),(842,968358042658717828),(843,9335137992517187469517),(847,1044945627421900945),(848,5192928284428313656703392140247197),(850,12581422609389813669961),(852,125732454690528032190963780),(861,65968618546274667738533336743011303429),(864,2072628),(866,1876020),(867,1744948),(880,2292169798806215334396043133657105),(881,792374714829082662683344609305),(882,1139534415212847257),(887,309519165702374330993159348249),(889,8560320689428623818916),(913,1139543210634780829),(914,37782068079683264107937804),(915,105556941905945),(923,1884281),(927,1080973871396167761),(929,1769950938648330244),(930,14647012049144898576388),(931,8855464086055177527368),(932,1751958533056086060),(933,1823994134176776196),(934,1842008532686258180),(935,62870636653085369849487502),(937,968361341596360756),(938,77379554490087315307241629),(940,1148541614467752086),(941,968358592548855860),(942,1319590975911280644),(944,59847953106111429574983815),(945,7932969233844632977544),(949,3449113),(951,3514649),(952,3547417),(955,3318043),(957,309519165702374326594508857369),(958,3514653),(959,3547421),(960,3383583),(961,3547423),(963,3252517),(967,37783101291044113199308873),(968,1148557009375387855),(969,14352044320389790793794),(970,1783483730447679532),(972,1819512527466643500),(975,18610672720312785016853349397329739785),(976,1878034033720860692),(977,4612172453920146628637),(978,544758907139040309621623595156),(981,15033172055),(983,3547447),(985,1040453574143320214),(986,37782326334112942036033556),(992,3547457),(996,12138466567739165966416),(997,3481929),(998,68010194889103605864071327),(999,14942340130748496445506),(1000,8264825944947502260245),(1001,14610298737421724516418),(1004,702645110458195989),(1006,77075441242078467832651828),(1007,1080989263283986486),(1008,229254349103124),(1011,562996686222499865),(1013,37782326356634788933599264),(1017,9187455935386055524416),(1018,136899399024664),(1021,96718677547953526690521113),(1027,3449189),(1028,3481957),(1032,12987079838376621940768),(1033,13134550210373489336356),(1037,5111711971772292256281481385705525),(1038,3481969),(1039,972865490711134341),(1045,125732454672496590512660497),(1049,131951194325124),(1051,186926976696405),(1052,76171477175631088907124789),(1057,38387453493361538668937248),(1059,136899398893592),(1060,111225344864159682557190192),(1062,725163654659670032),(1064,9408924968811891458255),(1084,11437274089914821238809),(1090,37783101291044113534853193),(1094,122406174453910658544091140),(1105,14362280022),(1106,1117012568181407864),(1108,84627500849890621204365319),(1114,1148544913673740489),(1122,9445881515600766492873),(1125,68010268680586249578455185),(1138,126035128817739416312676405),(1145,1878069770868924493),(1150,11806208971939372064785),(1152,11806208974138932191257),(1155,1134992872098414645),(1156,37782510824072227158482973),(1158,631424382328659081766752018552),(1160,9408924951215812640820),(1162,37783101241484723672686624),(1164,309519165702374330993159118865),(1165,38387564029689350561570836),(1166,3925101313739088702876491449669232917922283552),(1169,1117003217701371920),(1170,15385147538217069944852),(1171,9150490364358582894712),(1192,12986944728737325260817),(1196,631417430045956568927079374981),(1198,9408956492909435781240),(1199,999917328669073543),(1204,2039860),(1207,9371972920119111884869),(1215,37783101282034715055530057),(1220,96717644530288698296041501),(1221,2576145827361679770914531582656537),(1229,693272114366997164340728242193),(1234,1139542661952815261),(1236,8486502191785355886792),(1238,139654621610104),(1239,1080989268317249641),(1240,96717644530288698296041503),(1241,1026930674324283446),(1242,968384431541919879),(1245,9445881515601102069975),(1251,38385793097221177249865748),(1252,76473450434700800018800841),(1253,84931208287541496396652561),(1254,1878069771674361916),(1269,30528070422134866594439173),(1277,2150098845719631791801134525636612),(1278,1013430327178879111),(1295,15384967396431199903769),(1300,19647332230746031970844692),(1302,1315079681447600149),(1304,1531279404348022804),(1313,96716463916146683877253149),(1315,2892057),(1316,25691887528330433447272470),(1318,123314344747336099095494722),(1319,309519165702428384634584989728),(1320,1148524020670759074),(1322,93090424349585392206782489),(1324,3383607),(1325,10367349423391681855510),(1326,3416445),(1327,11363649243757330726917),(1329,37782916796577929578946591),(1330,16979525686),(1331,1148557009174143198),(1332,1148536666664984729),(1334,4612194980716792684617),(1336,1080981019094589574),(1338,11363757330148387692569),(1340,869299742987010207),(1341,7969862721992052097160),(1342,9150310206077084893214),(1343,227799103182078234648912281620),(1344,3121473),(1345,1157565308677881920),(1347,37783101282028116576018457),(1350,37782916742518789185642525),(1353,1148536666664984726),(1354,34155733495837677100400657),(1356,1148550410560610463),(1357,1153061706769375391),(1358,1157494381789249600),(1361,3416405),(1363,1873550777474744352),(1364,34155881083312061513474077),(1367,3514721),(1368,2892097),(1370,17047617648),(1371,309519165702428384634585186336),(1378,1711436585461653564),(1384,77380144799410672321093833),(1385,8322482228),(1386,1010191112170186327141122588703),(1387,139104864895060),(1388,16979525716),(1391,262470492037476332793191841836),(1394,7933005284632488460420),(1397,8560262140434176327816),(1398,3416373),(1399,9445872508949925167261),(1400,29318849450111458238210070),(1401,2793781),(1402,3136252768095167610900),(1406,2924885),(1407,7969952819276588228755),(1409,9408979018054733668509),(1410,29319845709414273399390228),(1411,3514709),(1412,13134644792563942072388),(1417,1013428126947205273),(1418,4612231007312170688537),(1420,77380661164105355031191705),(1421,72846562326919316090921136),(1423,999920078253432979),(1424,1896074823731028036),(1426,1878069771674361948),(1429,623994323171112632275012427829),(1431,4612100382582213353492),(1432,4612122898381125427225),(1434,169882935853116),(1435,37782326334113491791937556),(1438,7969952819276588228756),(1440,5172611206156221633643797888123037),(1441,7969898769480768733329),(1442,37783101282014371540017172),(1443,4612172464368527114300),(1444,68725181423645),(1445,9482747966750613733440),(1446,19647332235249631598215188),(1447,7969714102104837128325),(1449,9445881520548568817864),(1453,711652310518341665),(1454,37782916796570231319560221),(1455,3449161),(1456,138555176222816),(1457,257520848090801439051752808456),(1460,194072191664188),(1461,4612122918174146920480),(1462,37783101322569309785497660),(1464,12581147876616525348872),(1468,1139531116677685405),(1469,37783101282031965672218649),(1470,9445818464106941358256),(1471,1139514621251829917),(1472,229254349103172),(1475,12987016787981905764384),(1477,8412616123095850721344),(1478,84628386370167902683971601),(1483,18135953568264067204956180),(1484,1531292598487195668),(1488,3514697),(1490,17047691348),(1491,37783101282034714451451936),(1492,9445602257235269116061),(1496,77077212197062438848536726),(1499,1531279404817883209),(1501,16644882552),(1504,37781330218940710730891296),(1505,77380661164111952100982929),(1507,37782326446708430479990809),(1511,4612122914324849532953),(1512,4612100385330992422932),(1513,1026930671908069430),(1514,11806713380046446723104),(1515,4612100396326712680473),(1519,11363577185613537116185),(1520,3547445),(1521,1711436585461653596),(1523,99136086627470547662479430),(1525,34155733486841473699938324),(1526,99136086640987943144570948),(1532,15301861476),(1533,240188175608732309326825422865),(1534,279807698323500492044639010848),(1537,15348159487672958091272),(1539,1531292598890307652),(1541,2695449),(1543,1148538865956675741),(1544,10330793705214771929108),(1547,19647332235249631598346260),(1551,240188175866946180767973277704),(1552,186930197864468),(1553,1265562078530797588),(1558,279796514173050885457527865361),(1559,139654889177191),(1560,176480005619772),(1561,27808430049848174638710804),(1562,45640344274198570702413844),(1563,154487558414356),(1564,1711436585461260333),(1568,472918787079029052231194509337),(1572,1040455223477985487),(1577,314474552304843223513531080736),(1578,37783101264017566357487648),(1579,84626873647068671813681157),(1582,2109568691251538389290972765929480),(1584,1148548761762881695),(1586,1927573629621936148),(1587,39881383643390443131807643919503704200),(1588,34155733486830477845659665),(1590,869298643609600157),(1591,4868332964281059952614886513688712),(1592,29319845709414272392757277),(1593,2081016),(1598,11363577188362450542617),(1599,1148541614467260563),(1607,7969898751339095335045),(1609,2031743),(1610,77379665039883584414122000),(1618,99136086640974748669124625),(1626,140202632265839),(1627,19647258430257288647573536),(1631,2535581005434108737882547497992209),(1633,106389641527147772022104089),(1636,1445724207446794300),(1638,77380661294708645384437919),(1639,9298185943824139460677),(1640,111225344855152483302383633),(1643,102762421323924269040902169),(1645,227806659411186194648897060872),(1648,14647012062339038109700),(1649,123314603042287727034376258),(1655,869299739899117598),(1656,12986944727088862855199),(1657,84627943571735746252578835),(1659,227806658968459833280643145748),(1660,1148557007630377119),(1662,1148536666665377993),(1663,17047535742),(1664,9150589481488032718968),(1670,1148557008100139198),(1673,12987016787981905797152),(1682,9150553421901131186296),(1683,72845344589573134576918664),(1686,1148557009375576286),(1693,84627943571735745849860101),(1698,12986944720490987782175),(1700,1148550411634532553),(1702,96718677547955176494858271),(1703,99135754568056224505602065),(1704,1531274456545304595),(1706,1040449725718405270),(1708,36573843258876829008003104),(1711,2080889),(1712,72845418376549429549342860),(1713,8043748802220925706402),(1717,16912449657),(1718,12986944727637813633041),(1720,860284847150874779),(1721,9408924967160811716770),(1722,2109568691251464602314677927723016),(1724,1040453574143418569),(1725,41209272787183186882486129329675902996),(1727,9150670547930928717944),(1732,139654620708919),(1733,37782916652445147639250976),(1734,8228216247351033626654),(1735,8228216240753963761694),(1737,111225787599528250737033264),(1738,96718751551107551914565649),(1742,9445872500154771898583),(1744,240188780329855988082560630792),(1748,1121520017173307590),(1749,139654889177143),(1751,17047683192),(1756,1080995317645164735),(1757,9445881515601102094542),(1764,871608923411475773052359835680),(1765,96718677547953526489161745),(1769,107605171312670934074556420),(1771,12544240884268098854917),(1776,12986944728737324933137),(1777,106691098164737344025075717),(1780,37782916828106975731023932),(1787,1966243),(1790,309519165813126863475016474677),(1792,37782658519637950900740149),(1795,1878056576125411401),(1798,4612122919271846379549),(1802,123709487833241),(1803,36574175444404036694376480),(1806,1148536666665394383),(1809,1589824000480419869),(1810,1753209),(1813,1148554810352271576),(1821,77380661294719090073788573),(1825,8301958157964865118341),(1827,77380144848956865694474416),(1828,12544240884268099248148),(1832,1531276106215890964),(1833,574473095154568256077478568134),(1834,227806659411186194648897077268),(1835,1148550411634614491),(1839,84628386334138555909193748),(1842,4612194980717128228937),(1843,14647043593583743614985),(1844,986374640124461203),(1845,1535760462040702996),(1848,8117540287063193264261),(1849,9335137992517186986129),(1852,96718677692073663508422681),(1853,1148536116774953113),(1855,1148544913472086175),(1861,7969952812676565639318),(1863,2031830),(1865,96718234970215894479208465),(1866,1148538315798208669),(1869,1148544913069760719),(1872,76170148956014583069737013),(1873,711654512695975969),(1875,77077323035185856701276317),(1882,96717644530285399425548319),(1883,93091900179186579986096153),(1884,1148541614467588255),(1885,1040453574142976135),(1887,16979525732),(1890,1693419987324641333),(1897,96718751334932021088870425),(1901,8302007728900203028615),(1902,1148545463832207567),(1904,1148541614803345562),(1906,37782916828106974120386613),(1909,12987070831176427577376),(1911,131957436235919),(1916,12987016787981436035104),(1920,169880721203220),(1921,72846340893926240267346056),(1926,7637744768020833730696),(1928,841887784256970507512711421961),(1930,1116958682648092725),(1931,9150292209824074612856),(1932,25692072022796618007052313),(1935,10201538584),(1936,954848886466486293),(1937,8744747577974843482260),(1938,67103352950413652806238343),(1942,990909029500002437),(1945,1148550411634647206),(1946,972865490711109768),(1947,84626873547985631385362440),(1948,1531332181376016404),(1951,968391028141875336),(1954,15089914069593136472110),(1956,1711436585126027349),(1962,12544348975607361216585),(1963,462799306878925532512718438117670727499780),(1964,68010268698602296885616785),(1965,1711436585126060123),(1966,1711436585125765173),(1968,96718677764131257546375213),(1974,1148557008301646014),(1975,14610298723676822274079),(1976,66498484090646673965162644),(1977,9408979015306290380975),(1980,14905446628856175190060),(1986,77380661164111952772087968),(1992,1148522919883980959),(1996,14020088505352482988085),(1997,14905446628856040955950),(2003,53199193144132843315757192),(2004,84626873552489231146950663),(2007,626464157218677831915835392145),(2010,62569032400989367489888392),(2015,126454038732824),(2019,9150287705672744869909),(2022,9408961005855583166665),(2029,9150598491985956544632),(2030,9150598490336890331256),(2034,1121528813937500376),(2037,3023169),(2044,1884247),(2049,18777576763039185704515063686598361120),(2057,1148557008704381135),(2060,7969700589106596290696),(2061,12581062299976127127581),(2070,139653413339200),(2073,12987016787981905371153),(2074,16644038776),(2077,1116958682111189017),(2089,6896781868043797128414516916461588),(2091,9150666049822886010953),(2097,1148541614534877382),(2098,8194885795656482901275589967519776),(2100,1148538315932745878),(2101,84627500890423567606513681),(2102,12544276920213017632788),(2103,9335169525954070257737),(2104,84627205701971148200394772),(2111,136354877866039),(2114,36573843218329037118291988),(2115,8412417925680926089244),(2117,792310943992125014241544708113),(2118,66498779238544706290983045),(2124,1080973869852729398),(2125,70125999545369695016329352),(2127,76473450434700800018342033),(2128,1116998264529788953),(2130,67132504472680230207845412227055452185),(2131,84627500890423567606530065),(2132,8191345273908451582099),(2135,75264524615086170844102863),(2137,11363464595622852763668),(2138,16107118704),(2139,9150485859658302169097),(2141,1143997876692000821),(2143,77078356066364783855329440),(2144,1148541614534877319),(2149,123615100264518088329838596),(2150,15089733919008555704326),(2154,15053466460350761779266),(2157,33853833920188962826453008),(2158,15385147562959034818633),(2165,84627943571747291191779350),(2172,138553901154359),(2175,4685909879623765975069),(2177,139652204650580),(2184,299612925157292575807024316436),(2202,208923115102268),(2204,12987016787981905420305),(2205,106390084249001693230407705),(2207,122416283436329225825755142)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722931 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19d430b8b7d00b1 0x197202cc2ef0e3e 0x1cdc03b80590266 0x3436240779c4a) (w 0x1b409587608267 0x17620d7c3ff04a2 0x1e4a0d8c58918fe 0x8c43c28f11064a)) (q (w 0x2a8c1f28ba10046 0x209c41783430b86 0x108444086df168e 0x1a0c37685430362) (w 0x25e4590883b1e92 0x25ac5e989710fbe 0x1b044d7897d078a 0x1dc0068133116a))) (q (q (w 0x3894367803f0e6e 0x8c2298e8e8047 0x8e03b87370dba 0x2774667831b0dc1) (w 0x28dc4c288e310e2 0x25e201fc9af04d6 0x22044b888ab150e 0x1b1401f86cf1302)) (q (w 0x3ae410c88b50d82 0x1c843208e25001e 0x3403b8023000a 0x12ba006c737000e) (w 0xdcc291857b0a7a 0x114470b84231ab2 0x8e0ee849f0c06 0x8ca01fc08b04fd)))) (q (q (q (w 0x1e1c17f8301158a 0x754144837f1ede 0x2f843e086030682 0xc144138a5d1062) (w 0xb6c16240778642 0x1a0411a83950146 0x140c10a81fe8117 0x36006827c8267)) (q (w 0x42a483483ff0915 0x3bac22441b18bc2 0x79e29e8d1283ab 0x4d62cb816f0269) (w 0x33c424c8d450f9d 0x80e19d86f082df 0x1d2c2fe81111cbd 0x11343e94215878a))) (q (q (w 0x886086874509ea 0x1d3a113c0650f3d 0x29423f8f9105ca 0x37dc6dd87090e0a) (w 0x1b403c88328463 0x8ee40e83308467 0x17da11ec6bf0019 0x5ac222424d8d86)) (q (w 0x2540368079032e 0x9661788d270abe 0x2f840bb85ed044d 0x3c32113c4911062) (w 0x1b644c04263811e 0x432c888426b9442 0x79c23e8221086e 0x193c208801f170e))))) (q (q (q (q (w 0x233424f8bed03ae 0x2abc5d0897d12ee 0xf1419086df105e 0x9ee1068c6e84eb) (w 0x9f64bb8b151155 0x5040f380d30381 0x75c888847d0c9e 0x1dc4323882f155e)) (q (w 0x70619086df1062 0x100c119809905bd 0x2334094812b1d2a 0x25dc5c688590382) (w 0x1b7c418877112fa 0xafc08683c50642 0x98a04cc007001a 0x882094c2ed0466))) (q (q (w 0x11f45c3817700c6 0x2abc5d081d70382 0x127c19086df105e 0x2e3409488588257) (w 0x16cc21a8833021a 0x2334677895f03ee 0x25f44bb827d0256 0x1b7c41887710df2)) (q (w 0x4a623483c50642 0x22ac4b580dd0765 0xc7c1a080228257 0x25f44c2896b119a) (w 0x18ec85a86cf078a 0x1cdc6bc8e7b0cba 0x9a2011c23d001a 0x17c13785ed158a)))) (q (q (q (w 0x12ac14481770596 0x1dc73c834103de 0x25c44c2896b093e 0x1f041e286f91302) (w 0x35e478f883117c2 0x29742698737001a 0x8c18a86df104e 0xb0c32e86cf047a)) (q (w 0x8e00687371af2 0x1f7c455890716b9 0x35e439f86cf130a 0x72c20f86c30d7e) (w 0x3fc03e815f0426 0x3427e873703fe 0x100a0bbc0230cba 0x216413a808b18da))) (q (q (w 0xffc208806500be 0x26415f84f507d6 0x261424f812904fa 0x35e44c089711102) (w 0x3439b80230d7e 0xc5436f882f1742 0x1974367800702ee 0x3439b8d790586)) (q (w 0x1f7c77289788047 0xf34367898512d6 0x1b0c2f0854b09be 0x1afc0ff850f01fe) (w 0x1cdc27b8c4900ce 0x4aa04cc00d0046 0x2164466852112b2 0x43428b821f00ee)))))) (q (q (q (q (q (w 0x1afc4c2897d0eb2 0x1de003800d09ee 0x1c843aa8a751155 0xc144188be100ee) (w 0x26044b88881130a 0x1cdc27b86bf1af2 0x26418a800d0046 0x1b0c4d740238d9e)) (q (w 0x3439b8d790046 0x1de35f889c8047 0x2da04cc28903a9 0x8c363412985ca) (w 0x2bfc6b14023801a 0x13e42c6855115ca 0x262095c0070a16 0xdf43e08a5d155e))) (q (q (w 0x20c4413882f06e6 0xd040ee8ec508a2 0x25c44b588cd063e 0x1b3c04cc3c512fa) (w 0x8c02c86bf1ad6 0x1cdc32e800d1af2 0x3435f8d6a82ef 0x1e4c4a882d68383)) (q (w 0x3bac15382270afe 0x7bc73c84ab02fa 0x25c44b588810682 0xf1434586f909c2) (w 0x20bc55788310f82 0x1b7c4138a5d09a6 0x3401186bf062a 0x35e402c81c10d9e)))) (q (q (q (w 0xa040068e7b0342 0x183433a8c6104fe 0x1c39b802302ee 0x5de00686c70cba) (w 0x4ac58a90871175 0x75636189b282fb 0x3439b8d7902ee 0xbf40a141778d9e)) (q (w 0x114c38e813883cf 0x5dc10fc4f7004e 0x1d52011c00d0046 0x385c4c041778e42) (w 0x57c07f81228443 0x75c11041239e7e 0x25dc84c80988443 0x75404c42278d9e))) (q (q (w 0x3404cc6cf12ee 0x101c011859d0b12 0x48420941d58382 0x38344558e8b0096) (w 0x25dc2c985990ade 0x3427e80230b12 0x17ec0258152847b 0x76c0e888591156)) (q (w 0x220427e8165047a 0x3437c89770c96 0x8c2c985990b12 0x1a520a9c1d50382) (w 0x70627e8e8b0096 0x72c75185fb0245 0x1b3c0a9412389fa 0x25dc110864a82a7))))) (q (q (q (q (w 0x8c2c4856f0df2 0x54e0a983210d9e 0x7540a980590e6d 0x220a0a9c00d0d8e) (w 0x1afc4ee41d584ba 0x1afc18389dc8443 0x54c110800c847b 0x88600680770726)) (q (w 0x1cdc110859d044d 0x1cdc1d480230b12 0x18740448f028443 0x1dc4ee84fd044f) (w 0x5c427585e484bb 0x3ec26f845508be 0x164c309855f0096 0x19d430b84fd0b32))) (q (q (w 0x162404c4171800e 0x184c27e82270b3a 0x3401185990b26 0x109c1fa8fbe8133) (w 0x187427c83d5096e 0x1afc12e80991112 0x164c309800d0442 0x2660a980230b32)) (q (w 0x144c79684eb0ad1 0xf5404481790443 0x13f411e86bf13ba 0x184c2c4800d00ee) (w 0x54c01185990b26 0x22c42b78e0c80ef 0x164c27e81650382 0x54c00680230b32)))) (q (q (q (w 0x3cfc110844482f3 0x7040bc83d50112 0x162400684fd02ca 0x8c2cc85930c26) (w 0x26403b8f1f0dd2 0x22b40e888ce80ef 0x7744c6409984c2 0xc1c0ea41799b1e)) (q (w 0x26604c817909f2 0x13f40b281c10245 0x12e4095842882f3 0xf544258875010e) (w 0x22240ed81d109f2 0x264309817910ee 0x162400686f900ee 0x16642c986130b3a))) (q (q (w 0x3436381530046 0x2660a9863a80ef 0x42140868d550e6d 0x16ac29784df019e) (w 0x15bc36f882f155e 0x184c1ea84f900ee 0x3401185990b26 0xf9c28c810682f3)) (q (w 0x109c029808108ae 0x13e41fa8d55085a 0x109a029c00707aa 0x12dc36185f302fa) (w 0x5e42f78053049a 0x26427c86bf07aa 0x16642c98613001a 0x1dc19081310046))))))) (q (q (q (q (q (q (w 0x26622386508103 0x2cf428c84b90a8d 0x13e41ea855f0256 0x75c6c788a1109e) (w 0x167437c81e303da 0x1c2cc85930c26 0x5e404086c682f3 0x54c011800d00ee)) (q (w 0x20623c805280ef 0x8c2c480770cb9 0x6ac06281668047 0x2fa03bc09f035a) (w 0x2fe0fa8d270c56 0x12cc309415385e2 0x5e61788d27017e 0xeda0bec6d512f9))) (q (q (w 0x8fc2ed41ab8412 0x14e453289848383 0x368421d82a883ab 0xb2c25787950af6) (w 0x7bc24f85370a62 0x1dac55783d68443 0x882113c7bb0f7e 0x28a411383a50ada)) (q (w 0x262a110c0e503de 0x19ca11ec5790cd6 0x43aa126ce931fd6 0x1dc45f08aa30cfe) (w 0x368440187f90f82 0x9760f780e50b5e 0x2f8410a82831ef1 0x18c130c7c10ee2)))) (q (q (q (w 0x16bc6d0880300be 0x98e0f780e50622 0x1f043b8821520c9 0x200c02f806304d3) (w 0xc4424f85af1b42 0xfa137c1ef01ca 0x8cc19680310146 0x177c0b5816d090e)) (q (w 0x254163819f0336 0x11a423b88a52006 0x2de40fa826f0afe 0xccc00d88e110de) (w 0x168c2708b4d0442 0x28ac0f780e50622 0xf1420381d50d6a 0x1c29785310a6e))) (q (q (w 0x2e5c08684ee8063 0x85201fc3110736 0x22a40a18f9b00c6 0x208c3e08771074e) (w 0x15fc23b803f1092 0xddc1bc82630ade 0x1ad4515851f0062 0x138409880e503de)) (q (w 0x14dc29884d10b46 0x754188849f078a 0x4940ae4031880e 0x14240a382f6807f) (w 0x3eba0cfc1f3024a 0xcb42ef80a31e2e 0x35c2110c007058e 0x6bc2ef851b05ca))))) (q (q (q (q (w 0xccc334819b002a 0x56003859d053a 0x167414e8221182e 0x24c7c880a684c7) (w 0x1fa137c007011e 0x1efc5518b5f155e 0x1fe07587b90f76 0x88400a8263073e)) (q (w 0x1674092829d04de 0x6c470886f109a 0xc440bf852f09c2 0x1ad444d8a2b147a) (w 0x5601883c503aa 0x1ddc633878300ed 0x11a42bd85fb1006 0x12bc43782e90f32))) (q (q (w 0x168c16382d30596 0xcf40ee8a2b02fe 0x193c518864c8037 0x2a8c40e8aaf0d3a) (w 0x3ad43dc87bd0f7e 0x28a45a6833d0036 0x774188849f080e 0xe8419a801a80ef)) (q (w 0x77403b807f074a 0x14dc29886e9002a 0x1ad444d8a2b0622 0xc41e2840703aa) (w 0x26c75d8f16802b 0x2ec421a8b7f04fe 0x7cc092851b1cfe 0xdbc1bc88e10b3a)))) (q (q (q (w 0x1ad451e889b002a 0x1c29781d50062 0x12bc3329002802b 0x6e1e2897d12f6) (w 0x12bc56f866d2005 0x260c014801a8063 0x8f451480311236 0x7bc1cc8727078a)) (q (w 0xc6014897a8037 0x6c1bd86d11306 0x7cc01f401b81ca 0x15f40ee8842807f) (w 0x199413b803f119a 0x22044bd8509028e 0x101c36a89830052 0x14c429b801b093e))) (q (q (w 0x22040cf88cc807f 0xfc1bd83811306 0x14c400a817d0036 0x288200ac4070a6e) (w 0x28d400dc0290db2 0x5600a803f9302 0x2543e08bd50181 0x21bc40181f50972)) (q (w 0x1de54a85af1246 0x66c060816d0c51 0x7d425c809502b6 0x11dc126892310de) (w 0x11a424a88a500ee 0x2a8c2184077800e 0xe1c0d987b919c2 0x1f4c2578adf20ca)))))) (q (q (q (q (q (w 0x14dc2988a4d0f9e 0x3c6419e80e51452 0x2de403b407f83de 0x5f62bd825c80ef) (w 0x1fc24a807711c2 0x7bc2978f190666 0x338203bc9db1456 0x2a8c0a190eb0862)) (q (w 0x1a6c41188190ee2 0x39419e839b0f2a 0x67e1b8837703de 0x50c00f801d15e9) (w 0x44408c876f0e96 0x31f4524841b0f4e 0x760f780e5033e 0x7e3e78f450835))) (q (q (w 0x198c00e849519c6 0xde4470859d0e1a 0x28ac03b836f06ee 0x3940f786b5147a) (w 0x14dc29883990e4e 0x41fa00eca65078a 0x276c44d80778726 0x299400e86b5147a)) (q (w 0x1ad481a4015802a 0xa0a00ac03f002a 0x5e200ec7c117c2 0x41fa01fc05b03ea) (w 0xf3c5778b7f0bd6 0x64c50c89db114a 0x1af438887910c6e 0xe644c186d5147a)))) (q (q (q (w 0x5600380150d6a 0x41ac0a1803f10dd 0x103c33c8a22807f 0x194c57785f516fe) (w 0x1e440c98a19114a 0x1c2f786bd0e22 0xe6400a89831b12 0x260c31b8d88833f)) (q (w 0x1c0cf89db0732 0x248c0a9886e833f 0x41bc4ed41539afe 0x397a0d9c015033e) (w 0x17a412483c714b6 0x12540be88e10b3a 0xfd444d80e500fe 0xc4436c8a230726))) (q (q (w 0x270c51580150bde 0x6cc203819f146a 0x7c526417d9306 0x1d2a00fc5370a62) (w 0x44408c8b0707a6 0x31f4524841b0f4e 0x3382110c0e50622 0x1dc45f090eb14be)) (q (w 0x41b434c423d81ca 0x1e5411e87e91046 0x3afc110833d0736 0x394331801f092a) (w 0xf642ce889b0e1a 0xc441bc837111c2 0x28d44e18a2b0dd2 0x540be898306de))))) (q (q (q (q (w 0x1a6200fc1b3033e 0x1fc2e584950cde 0x207444d8a1917be 0x1ef41c986bd15da) (w 0x1b641d28a230f72 0x28ac00a831106ee 0x7c16581b31386 0x36bc4c1819f146a)) (q (w 0x2de41b6836a803f 0x23841a883fd0a0e 0x774491886f1136 0x6cc00f81f103de) (w 0x1c00a85ef033e 0x7e36c8892802b 0x260a00ac6b50029 0x29c47d7407f8db2))) (q (q (w 0x1c2ce808b1d76 0x5600a8ad882fb 0x67e06e833f0b35 0x6ce51185f101f9) (w 0x5445f853b15b1 0x66402540158d6a 0x183427783970446 0x14540b883c91d36)) (q (w 0x2eec270889b1cf6 0x27bc45f85a30732 0xc7424486708097 0x43c35d874482e3) (w 0x2abc6a287d302e2 0x39e43dd87bf0ed6 0x5c618e81ef0682 0x15442548b3d1149)))) (q (q (q (w 0x1c27c890d19fa 0x8861bc89828333 0x9364e18a2b02e2 0x173c6e4425d93b6) (w 0x33846c587d30b96 0x2abc12f8249061e 0x1efc1158a5916be 0x9045e087b70f76)) (q (w 0x7bc18e89eb0682 0x98c1b783c884c7 0x28ac2d183991306 0x286430b8a3b1386) (w 0x167463084f30d86 0x2eec33a825d11c2 0x28f4025819913b6 0x27bc299853d0a5e))) (q (q (w 0x28ec2a088bf0a72 0x12e81a8007002a 0x23841bc81dd0481 0x81c0ab81251306) (w 0x2064668886f0bf6 0x415c31f89cd0f72 0x145407d86c31432 0x28d41a084e11136)) (q (w 0x27bc4ed824d04bb 0x1b0c5b68a18849b 0x12ba131c70b0cc6 0x364c2d7869308ee) (w 0x2074557863f1eba 0x1efc50c905714ba 0x90436187b90f7a 0x270c515826306de)))))))) (q (q (q (q (q (q (q (w 0x7bc51a849f0682 0x260c2ce89db04ba 0x3f631f80fc84c7 0x93447082631b5d) (w 0x166c4c1424d93de 0x229459e80cf04c7 0x77451e8cfd0aa2 0x10600384f90082)) (q (w 0x34942ce8d551359 0x39c402088e10c72 0x12c39e824d09f2 0x14f429989ef117e) (w 0x28ec29c85410682 0x542d183990a5e 0x12e36c852c8083 0x10435c8539056e))) (q (q (w 0x33f46dd424d802a 0x106a13ac5050052 0x3941888a49111a 0x289436c81d484fb) (w 0x1ae412689f10052 0x9f200ac0150082 0x1061888a490232 0x18da0eac0290831)) (q (w 0x167473f424d800e 0x19640df848a84fb 0x1cbc5688440837f 0xfe44f1419d833a) (w 0xa660c586b90513 0x16242dd8e1d0761 0x1b444f9829d8e32 0x1ae415b89e30a02)))) (q (q (q (w 0x5429782998532 0xc744e5899a854f 0xb0e2e88a088553 0x28c0c342c58052) (w 0x2ec440d827f1f22 0xb120c3c00703ea 0x12f430942c5802a 0x62c7f242d78962)) (q (w 0xa72174c50105bb 0x1dec50e429d8a02 0x28e444f831d0d6e 0xba6174858f053a) (w 0x323c4da8f350915 0x3dc0dd42f78112 0x9dc0ae815f024e 0xba410582f7028e))) (q (q (w 0x1ad45b082c50a02 0x6ee00a852f054e 0x1514153c6b516c1 0x42bc0ce42c5916e) (w 0x1c642c4829d0b76 0x151422d419d8a02 0xb140ce82a7053b 0xa400a852f0532)) (q (w 0x440c15b41bb8376 0xa9e0dd8ad68533 0xcb2162c1bb2069 0x23c13c82e98156) (w 0x1e946078b1f0d3a 0x1a147ee848f068e 0x188443788cb041e 0x18fc4e687b91032))))) (q (q (q (q (w 0x137c3618a1920ae 0x430410f8a71146a 0xd041628a3d0b12 0x13dc4ed82a71476) (w 0xe6429789ef004e 0x226c18e8015141e 0xc6420442a78376 0x2643088a1913b6)) (q (w 0x14341ab886f09e6 0x229457786530976 0x1ca418e8d9d0ab2 0xad46084099800e) (w 0xbc42c583671a4e 0x266c4378e73041e 0xbde44d80e5063a 0x1dbc3df8d951305))) (q (q (w 0x329217cc86f1336 0xbee18e899b1816 0x2e4692848d0915 0x83c05280a90173) (w 0x424273827e8153 0x3ebc0cd816b02da 0x184c04a80bd16fe 0x83c5bc8fdd0152)) (q (w 0x162c05c40a9800e 0x56c13f40b983f2 0x66c0b5816d0466 0x2945bf8613012a) (w 0x6bc7ee80b90146 0xbe40038b7903f2 0x28e4ed8a35063a 0x184a05cc4c10f99)))) (q (q (q (w 0x7e4149871d018e 0x404c7b98358818f 0x16243138f6d0e26 0x42600381f9084a) (w 0x34941ef913508cd 0x30842ed416d8c26 0x5b40c382390cae 0x1e9c5f08b071082)) (q (w 0x184c04a89831d6e 0x21bc21e8fdd1dba 0xc741cc8bbb185a 0x1bbc50c834101ca) (w 0x28d40fc81bd13b6 0x109406381091476 0xa9c297889b0b12 0x6ec50782c5147a))) (q (q (w 0x114c5dd4095802a 0x123c2ee83ee818f 0x170431387c50866 0x399c10787430fde) (w 0x33cc437806300be 0x1da43e382fb0a3a 0x286482b8319079e 0x32435e871313b6)) (q (w 0x5fc4e184e10dd2 0x162444d80e5063a 0x238415a80c7146a 0xa9c1628a3d012a) (w 0x6ec2978015141e 0x28ec1a08262818f 0x25447082b5018e 0x6ec44d82a701ca)))))) (q (q (q (q (q (w 0x16fc25d8366812b 0x1752063c7290b22 0x33c0ac40c98bf6 0x21bc0ec8f15169a) (w 0x390c1c082230192 0x140c2c48367147a 0x5b61a088e10416 0x5b42df871d1b5d)) (q (w 0x82c28180c71476 0x5450780951c2a 0x36ba0b6c1bb0a5e 0x6ec00a8a0f0b12) (w 0xda40558128830f 0x7fc334808f04f2 0x3f7477089fd02ea 0x82c85f85bd0d0a))) (q (q (w 0x4a663f82770a06 0x22d421e8edd0999 0x1b645628a231432 0x297479284871c86) (w 0xe942cd87b9019e 0x4a443781d905a6 0x31fc85f8a3b0682 0xc441628379147a)) (q (w 0x28d40c385bd1306 0x82c70a88e102da 0xe6429780950a06 0x25600a81bb141e) (w 0x162c51e82c111c1 0x226c06e833f0b12 0x15643094129917e 0x5b639486971b3a)))) (q (q (q (w 0x27bc10f82c51479 0x22fc0b68a3b0a8a 0x5450780950252 0x3b4a0b6c52f0376) (w 0xc7419f8a1f0f72 0x3db41b78f1882eb 0x427c4708175147a 0x287c3b4899b10de)) (q (w 0x27bc4ed85451476 0xcfc0b684f709fe 0x22fc44d831d03c2 0x5450780950252) (w 0x260a094c52f0376 0x226c06e81e1138e 0x5b60dd8095117e 0x1afc7b68c4113dd))) (q (q (w 0x28620bac31d067e 0x15144f786c3168a 0x5b451e81751476 0xc7406e8129146a) (w 0x54507889b03c2 0x6ec04a88bf067e 0x5b616384048253 0x12ec3098e570311)) (q (w 0x28605088510982 0x418c15184851b71 0x2842c48a671eda 0x332450c41878a06) (w 0x73c1bc82410313 0x88c470898307c2 0x15144f787591cf6 0x28451a81871476))))) (q (q (q (q (w 0x4a428182c5147a 0x283c04a88bf067e 0x5629780150376 0x263c4c985391341) (w 0x4a616d8fa6812b 0x61e512853913cd 0x97c132806d0571 0x2f7c199822b0b3e)) (q (w 0x1db2036c2ed18fa 0xd409e833b0476 0x12c0c340358626 0xb0c35a80290d72) (w 0x61e81a804b8052 0x208c57690530d25 0xefc11e87690fd2 0x1c143e989830cc6))) (q (q (w 0x28ac2b785a50af6 0x39429b85311386 0x22fc581863d1d7e 0x66e0eb852f0a76) (w 0x10c19382ad0495 0xd340d681a9061e 0x29645ef822d0db2 0x1da43b38aed0f02)) (q (w 0x75c08a83bf1492 0x28d44c183130336 0x14ec75f86e91456 0x25746b94043933e) (w 0x10c00383390e46 0x28f454e8cf911c2 0x27bc29d88bf030e 0x283c29786e90d7e)))) (q (q (q (w 0x12c44d8015133e 0x399c67081408087 0x23c03c82de8337 0x6a600381f7211a) (w 0x5ac271838d032d 0x3d600381f701ea 0x276c43790b716c5 0x65e27c8e7082d7)) (q (w 0x11cc82b87c90aa5 0x6a42bf89db08ee 0x28ac27081a10c72 0x15bc3618a351386) (w 0x8340dc908c835b 0x317402f90b7219a 0x260c09b84f507d6 0x40ec203889b1386))) (q (q (w 0x6e6361889b20ae 0x21bc0f68cb517f9 0x16741c881a9035a 0x415c51a849f147a) (w 0x6b6361819713b6 0x10dc3e987450371 0x270c515856f0af6 0x65c4ed849f002e)) (q (w 0x226c47081d7146a 0xb54056816a8373 0x1d2456f879d08ea 0x3d746c982ab050a) (w 0x1fe43fe8a5d103a 0x75c0dc8bfd0b5e 0x544cf81ad11c2 0x14f444d89c31456))))))) (q (q (q (q (q (q (w 0x286431f81870a66 0x276c82b8a35093e 0x150445f86c3032e 0x10c51d853913de) (w 0x2b6297804b141e 0x3494245805109e9 0x16741c885b303ee 0x5ae36189ee80a3)) (q (w 0x364c34982ab0891 0x20744018c391eba 0x1da43b6877114ba 0x59a0cbc63f093e) (w 0x1e0c52e81a71eba 0x9ec40187f9013e 0x1dd4234857b0c9e 0xbb48668001086e))) (q (q (w 0x21bc02d805f01a6 0x65c5c68141027a 0x286482b863f13d6 0x270c515840702d6) (w 0x75c51d8a35117e 0x238408a8313141e 0x10a424780348003 0x6cc49380cf0692)) (q (w 0x136c59e83d51446 0x154450c88a50102 0x1b0c27c812b0a16 0x14f44e1800113b6) (w 0xc4c0eb8a350a66 0x238444d8983022a 0x61c51e80ad00a2 0x14e44f78541117e)))) (q (q (q (w 0x267c50780431476 0x6003804b002a 0x28f400080591775 0x12c00a899f030e) (w 0x9601289828003 0x4dc36181070c31 0x13dc3ac82050b76 0x22fc2a289ef004e)) (q (w 0x16240128a3b0a5e 0x400a899f0e42 0x133422a86f2806b 0xd7c11c804f00f6) (w 0x1c24528839105c6 0x162483f843d1dba 0x260c39082110746 0xd7c03d4043800e))) (q (q (w 0x1c248348417009a 0xfac1768fdd0962 0x1f1c652840b10de 0x286482b83cf07ca) (w 0x13dc4f780e50086 0xe8c2df848f13b6 0x1c8401a82111d4e 0x226c2978daf0b12)) (q (w 0x28d40008015133e 0x30c6014035800e 0x2eea021c3cf0bea 0x439a8daf001e) (w 0xd601a8015133e 0x36a42dd847b1351 0xa62025c5010052 0xf3c415404f853a))))) (q (q (q (q (w 0x2884085886b07ca 0x19402140518052 0x1b4450e88732176 0xe7435b80e500a2) (w 0x17142478299099e 0x184c027850d0422 0x11042f7804b0b0e 0x1ae40a286e7039a)) (q (w 0x140401487330d6a 0x14bc0008035033a 0x6740148015205a 0xb742978001006a) (w 0x600080350a02 0x2a7458c82e31f09 0xd8c81a8035947a 0x2b6429d88bf0412))) (q (q (w 0x544cf8a0f1476 0xd2021c0070002 0x267c1048a3b06c6 0x1f41114035800e) (w 0x56409082768097 0x824027c00102be 0x27bc45f851501f6 0x283c02185390a82)) (q (w 0x267c000813109c2 0x15ac2c14043802a 0x1a1a028c50302ca 0x22fc07b8f170446) (w 0x13c02889ef0a8a 0x1b9451d82170a06 0x544cf80010086 0x1ae435a80948087)))) (q (q (q (w 0x40218055002a 0x4c436884f0809f 0x154297819d1346 0x540008043009e) (w 0x238467b89ee8003 0x451e8cf90d7e 0x1b5418980dd03c6 0x56507889b117e)) (q (w 0x10e42080fd029d 0x29d42ba8be113de 0xc4c00a8a3b0696 0x226c45f8a0f146a) (w 0x2f8402140159306 0x10e1a580dd2166 0x349404780791f69 0xbb40fb80a5038e))) (q (q (w 0x33e41a988e0809f 0x418986d5147a 0x1afc4f780e5141e 0xa2a028c9831136) (w 0x1654029407b9bc6 0x1f66bc84791a02 0x6a469280f50915 0x349403c8554812b)) (q (w 0x29402784f514f2 0x157c15f8d0107f6 0x7dc43781af012a 0x1ec5c3404f800e) (w 0x293c3b881e680f7 0x40cc50c8803156e 0x13c36189db00ca 0x28d444d800100fa)))))) (q (q (q (q (q (w 0xc3c15681a4809f 0x399c3b98795070a 0x297414681410406 0x34c3d787710f06) (w 0x2e1c04288030ff2 0x19608a8313093e 0x11e42a8805312b9 0x1944ed84f91af2)) (q (w 0x28ac000804f11c2 0xc4c0bf8a351386 0x1ea027c0071136 0x14e189849f174e) (w 0x39461a859d0f65 0x39402989db1af6 0x28d4000804f13de 0x13e51e889b0626))) (q (q (w 0x16741c885b30321 0x75c0f688e110de 0x1b5451e907f009e 0x14451d80151136) (w 0x564c18007141e 0x2eec027c0591b5d 0x42cc4c14015802a 0x307a028c84117c2)) (q (w 0x276c43790b70942 0x15442af861280a7 0x1c27c81990a16 0x1da406f8c5680cb) (w 0x37419f87e10082 0x1f635f8a3a80f7 0x403d89ef0086 0x226c0f789c31456)))) (q (q (q (w 0x3de48324043946a 0x22a408880630e96 0x7bc042801d0286 0x200c3b887c1093e) (w 0xc34853407b9986 0x200c3b8886f18d2 0x428451a89db1986 0x5f45dd4095933e)) (q (w 0xb2c015409f8ac2 0xae1de88790db2 0x1b5451e809f0129 0x384069802b11c2) (w 0x200c3e087af0ee2 0x3944f781ef1986 0x428451a89db00f6 0x28ac4e18a0f133e))) (q (q (w 0xd0462a402b8002 0x44ed802b1476 0x283c4cf8a3503de 0x1b640408a228057) (w 0x28f428585510c26 0x1afc51d834118a6 0x7bc850800109f2 0x283c00a899f1136)) (q (w 0x464130407b800e 0x40cc04288031bc6 0x3940f78c69094a 0x56c05e827e8103) (w 0x16c41378bb1091e 0x167400b8de31a4a 0x9a200bc00703ea 0x394461987e90232))))) (q (q (q (q (w 0x16ac2d884950afe 0x21607281ef1df2 0x419487581190429 0x21440187c10ee2) (w 0x3384619408583de 0xdc41bb833d0f2a 0x68400b80850082 0x3940f789c309c2)) (q (w 0x28d4040886f147a 0x248c6bd80011456 0x27bc07286d50102 0x10c45f802b00f6) (w 0x7bc8508a2b0002 0x544cf8a351136 0x2a8c7ab4017941e 0x260a015c7f91bc6))) (q (q (w 0x1ed451d4017802e 0x267c19f80010d7e 0x10644d88bf01ba 0x1df40c180d70309) (w 0x11c41c581150f4e 0x4284000804113de 0x3744cf833f03de 0xdd2020c89b117e)) (q (w 0x1b8c4c485ab0a7e 0x1dc457687bf1006 0xcfc0f787690ede 0x4740628a7e8087) (w 0x50c01e806300f7 0x7bc87f804320e2 0x1f2021c0dd067e 0x1ea03ec769124a)))) (q (q (q (w 0x1ee4e1800109c2 0x16ac29f861b15a9 0x744fd89888103 0x1d3404088030f82) (w 0xf4031807b021e 0x403e90710286 0xcfc0f789c31456 0x1ee850899f01ba)) (q (w 0x3c6451e856f0a51 0x427080430b56 0x388c0f789c31456 0x27bc5e78a3b067e) (w 0x428445f804100f6 0x283c44d8015133e 0xfa020c9db002e 0x166c3b488e11d2a))) (q (q (w 0x358201fc3410f42 0x1e43098d2504de 0x3a540fa80bf04b2 0x15cc0b8404385e2) (w 0x123c02188e106f2 0x16c4775886f0ade 0x28ac0008d6d0b56 0x1afc51d81ef1386)) (q (w 0xd0401f80cf16d2 0x1b5451e86bf1476 0x267c0f790a10002 0x12fc350403f941e) (w 0x64c452865315de 0x1b5451e87110f22 0x3945e780531476 0x4284000803f13de))))))))) (q (q (q (q (q (q (q (q (w 0x276c507899f03de 0x5c0208983000e 0x28f201fc89b002a 0x2bc420e810d1526) (w 0x238406e833f09f2 0xe2a020c1ef033e 0x402089ef1e02 0x1064c180dd133e)) (q (w 0x10445f80651b5d 0x15c40c090a48087 0x16c4408862f0896 0xa0c52a84dd0b56) (w 0x2bb455187bf1006 0x7bc3b4876f0ee2 0x15c4852405381ca 0x127405887c1003a))) (q (q (w 0x35442d585b10fd2 0x174030811d0056 0x54c02990eb0286 0x427081a116f2) (w 0x1a2c0f789c31456 0x2f3c51d80e5080e 0x187c470401d8daa 0x28ec1268a3d003a)) (q (w 0x10c4f780e5179e 0x267c0f790a10002 0x5c01f8041117e 0x5600a8a0f1136) (w 0x286431f80510de9 0x37451a80010d86 0x28ec45f834b1136 0x22fa00bc015004a)))) (q (q (q (w 0x540128a3b0fce 0x5e44d801713de 0x40d451e858902ed 0x7600b801509ee) (w 0xae43790b71e6d 0x2ac4dd80030361 0x3f7425e804d1fb6 0x16c06085551f6a)) (q (w 0x21bc0498c37027e 0x238408a8cf703a6 0x29441c7839105c6 0x1c844c183130e12) (w 0x27bc0728daf0b12 0x84444d8001003a 0x1c00a899f002e 0x5e0728c368007))) (q (q (w 0x9fa00ec00714a1 0x1c53c403f800e 0x10e0038ba88083 0xd52026c00716fd) (w 0x1c6364051800e 0x1760038ccc80a7 0x2442030c0071785 0x1c6b14065800e)) (q (w 0x1ee0038e3a80f3 0x2d0203ec0070fb9 0x1c7d74081800e 0x2560038290810b) (w 0xed204fc0070a41 0x1c02340a5800e 0x2ae0038242808f 0x18d2053c007014d))))) (q (q (q (q (w 0x1c11740ad800e 0x2f6003821c8163 0x86205fc00709e5 0x1c04b40c3800e) (w 0x1e0038134812f 0x22fc06e834b0f69 0x267c0128a3b0002 0x126a062c89b002a)) (q (w 0x454049813f00b6 0x2ac00b88e10056 0xccc36a8a3d1532 0x4c4f780e5165e) (w 0x28ec00080c50422 0xbbc00a8735004a 0x226c189899f0006 0xc4c3d140139306))) (q (q (w 0x9451d889b1306 0x22fc31e802713de 0x187472382450422 0x4c260873505de) (w 0xe00a899f0006 0x99c1808af3227d 0x4e18e87e10f72 0x17c00981751479)) (q (w 0x27bc3f087690286 0x270c51580010d7e 0x28d44ed831d002a 0xcfc44d80dd03c2) (w 0x2cda009c003117e 0xca43ca87870042 0x6143fd83a10596 0x24543be87b90306)))) (q (q (q (w 0x4c51d8c650f42 0xc7451580010b8e 0x226c06e81e1146a 0x4e00188bf067e) (w 0x456c8e6b19ad 0x226c06e89db063a 0x286400188bf067e 0x28ec31f865a802f)) (q (w 0xcfc0098a19002e 0xc7400088bf01ba 0x4e51a889b0006 0x2a433282a910dd) (w 0x162c0518a2304b6 0x4c2ae89db1136 0xc37c84d1002a 0x18c2004017946a))) (q (q (w 0x336c3e08113021e 0xad43f483811caa 0xf3c00b84dd11c2 0x435f89ef01ca) (w 0xc18e89c31456 0x286451a89db1136 0x33dc4c140178d7a 0x27bc47082b501ca)) (q (w 0x5c51e86bf0212 0xc18e80150002 0x27ba00bc0131136 0xba2010c31d178e) (w 0x3b8434e8279031e 0x123c3d290a9084a 0x4144658a710c26 0x1a1439c85892182)))))) (q (q (q (q (q (w 0x1884437820f0cc2 0x210441e87c1103a 0x286482b863f1f32 0x8427b85570d86) (w 0x4c00b8a3b0682 0xe6400a8001146a 0x276c44d8003063a 0x28f42c4821e8027)) (q (w 0x8400bc015206a 0x226c00086bd1476 0x335a015c0030026 0x226c4ed831d2036) (w 0x17c00b89ee80bf 0x445f802b1432 0x8200bc0130006 0x435e8a3b0d86))) (q (q (w 0xbda015c89b0006 0x27bc07283cf1846 0x5444d80010d7e 0x2846d7405f8006) (w 0x8400a84f70aae 0xac50c805f1476 0xc0008013002e 0x28f2009c9db1136)) (q (w 0x4c4c186d503ca 0x1e41e14017802a 0x13fc3948d9d0bae 0x27240238e528043) (w 0x84178821b0b16 0x130430e85910d7a 0xc1cc80170e52 0x5400984ff004e)))) (q (q (q (w 0x8408d8a3a8043 0x5401389ef117e 0x4c001889b063a 0x10a41e685cc8043) (w 0x3f6c23083f11432 0x22d47ac842f1446 0x130c20a87390b12 0x18844378923041e)) (q (w 0x28ec1a087a10f72 0xe640008a35002e 0x39427f8003063a 0x54009802713de) (w 0x26200bc0211136 0x13fc001889b0aba 0x54009802713de 0x2e2015c0170042))) (q (q (w 0x3b4c7ed88e103f2 0x1bc442087c10caa 0x28f40158a3b0682 0x401080170a9e) (w 0x540098003063a 0x52c1e040039136 0x343400e82e306c2 0x23840e885a90ade)) (q (w 0x1b5451e8a9d19f2 0x1f2c3fc8be707d6 0x286472487e51546 0x2b6407489830d7a) (w 0x267c45f80030002 0x283c51a89db093e 0x3c413b40138dd2 0x560928a7b022e))))) (q (q (q (q (w 0x9dc07f812d02bd 0x15bc27781210446 0x2abc34985ad0cc6 0x53c41e883f103a) (w 0x1b0c50c90570c7e 0x23840918071147a 0x138428a8165002a 0x22fc00181310002)) (q (w 0x283c51d89db093e 0x2d2451d4015946a 0x22fc4cf801513de 0x74403840138026) (w 0x11e479c843e802b 0x2a8c3688a2307ea 0x2b6400085ad0ff2 0x2242b288e10afa))) (q (q (w 0x88a00bc0030a0e 0x2d0c060815f005a 0x1294437821305da 0x860448507091e) (w 0x28f44c180770005 0x2b640748021002e 0x2242b288e103a2 0x267c5078a35117e)) (q (w 0x5e00180130a0e 0x7f4039881f0915 0x4b2015c507024a 0x16b4349856f0cc6) (w 0x27340af87f91032 0x122c50c80ff0c7e 0x59436181b31e7e 0xb601080890a0e)))) (q (q (q (w 0xacc11f822309dd 0x2242838407055e 0x192402b404788c2 0x25742d68aeb1006) (w 0x423080470ade 0x28d401080890a0e 0xaac0b140478006 0x60c6c986930a4a)) (q (w 0xf443bf881d155e 0x8b4420883d107e 0x17c4080814f1bd2 0x3a40238a190c7e) (w 0x5451e802d13de 0x842b288e103a2 0x270c51580010112 0xd2c0018507133e))) (q (q (w 0xb645f8a23146a 0xac51e801511c1 0x267c51a83930042 0x28ec0168003044a) (w 0x283c45f8013002e 0x1b0c0c48a428027 0x39ec51d801591c2 0x28f463889ef15b2)) (q (w 0xc00083110daa 0x4c45f833f03d2 0x283c51a89db093e 0x2a047cc40179306) (w 0x28ec470863f1486 0x1b4451e86bf1cf6 0x28d400086c31432 0xc445118003067e))))))) (q (q (q (q (q (q (w 0x3bbc0b081c88043 0x4942ce870d0306 0x1e9c470836f0efa 0xe2c2cd8b4d147a) (w 0x844f780e90daa 0x7a400180010622 0x283c0098983067e 0x34042274021917e)) (q (w 0x2bac51e90ff11c2 0x138404484790726 0xfd40018507080e 0x283c00980170042) (w 0x2414a4013917e 0x3622004c0031446 0x260c00bc00300ce 0x52004c99f0012))) (q (q (w 0x10f40e040159cf6 0xf341e7863d1432 0x544f7860f151a 0x162415181ff1476) (w 0x28d40009035147a 0xcfc4ed80030a06 0x2eec00489830622 0xe8a004c8bf0026)) (q (w 0x5c51140158e42 0x5451e89830da2 0x56001899f042e 0x1b4451e81e51071) (w 0x2400a80270622 0x290c47040178026 0x5c51183f51626 0xc441c58aed0f72)))) (q (q (q (w 0xcfc01389ef0006 0x22fc0098009002a 0x1646c440099306 0x260c5dd899f0012) (w 0x5618888388027 0x2df200bc49107d9 0x27bc01c836f02da 0x1c4435f86750cbe)) (q (w 0x7a45dd80091b12 0x8600988bf141e 0xc73d890911c1 0x28ec36a8a3d0622) (w 0x8400a88bf141e 0x2430b89830026 0x114c6d740139776 0x2600480131776))) (q (q (w 0x9da009c0410775 0x560ae815901da 0x4841118277083d 0xc0048209002a) (w 0x12840f88b6a8043 0x7cc09280148057 0x267a00ac0090006 0x140c76d40218042)) (q (w 0xd0459a852a805b 0xb47ed80c71476 0x40ab80cf1e2e 0xc004820b0a06) (w 0x1062ae80c6805b 0x17ec26c82230059 0x413981d910de 0x28ec01089830622))))) (q (q (q (q (w 0xc281820b0082 0x6aa016ca3d0012 0x3dc0c680a705c6 0x16cc0e182770ec6) (w 0x24104859d0722 0xffc27a40418006 0x17e0488a18808f 0x944023856f12fe)) (q (w 0x39a4452404787fe 0xfc79185da80cf 0x1c621e823504ae 0x1a040298f71007d) (w 0x1c621e80710bce 0x8e42f38681007d 0x1c423185db04ae 0x286421e8edd00ce))) (q (q (w 0x6543fc90dd0a4e 0x9dc2fd80cd10de 0x23840238f1702aa 0x8245dd80010082) (w 0x8427e89ef133e 0x276c6d786f9006a 0x28d450780030012 0xbc02982ce8083)) (q (w 0x8fc2f284650d02 0x88c27480cb087a 0x1ba40208149029a 0x27bc6d786f9006a) (w 0x267c010820909fa 0x2eec00480030002 0xc22010ca3513b6 0xf3c02f402f87fe)))) (q (q (q (w 0xbc47081dd160a 0x33c78b83ff04a2 0x27bc5078a35093e 0x3c54634402f89fa) (w 0x24001820710de 0x7cc47082210002 0x269201ac0090006 0x56c17280b70902)) (q (w 0x2ec401f826f010a 0x10d42b1809a8083 0x17ec02040538106 0x260c1888c6910de) (w 0x13401f805306de 0x413e859d1762 0x283c5dd80090006 0xbc0aa4041946a))) (q (q (w 0xd400180091776 0x283c51a80211b5e 0x3ad2026c00113b6 0x260c16980538622) (w 0x1f0402685fb10de 0x23840ee85b11006 0x24000802f0082 0xc6d7849f1776)) (q (w 0x283c51a8021006a 0x115c11b402f93b6 0x56c78684c9006e 0xde78b82e504de) (w 0x31a455b80e7196d 0xc441a081f105a6 0x21bc2fd80368083 0xc445e880eb0082)))))) (q (q (q (q (q (w 0x167402e89830502 0x24515800104fa 0xe6439e80351b5e 0xbc51d80470042) (w 0x28d400184fd13de 0xd65dd89db141e 0xd447081dd16d5 0x40178a3b0682)) (q (w 0x844ed8a35093e 0x190c04f402f941e 0x14c4c1403583e6 0x42d888030f82) (w 0x97451d403783ba 0xc09889ef15b2 0x55a020ca0f0012 0x2a8c2fd8207106e))) (q (q (w 0x16c416987f910de 0x23840ee8041006e 0x46d7802f006a 0x28d424f80090006) (w 0xbe507802113b6 0x304786806b0991 0x3ad412082c71476 0x21bc3e08207011e)) (q (w 0xde42d88c691006 0x260c78b81dd0622 0x49c11188e104ee 0x8401781250242) (w 0xc0008a35093e 0x8650789db0012 0xbe5dd804f133d 0x159a015c3410055)))) (q (q (q (w 0x102c2068605007a 0x171c3d687c7061e 0x9241e683e30a4e 0x123c79985db07d6) (w 0x2864834829f052e 0x17ec0bc85b702b6 0x9bc0fd836f1c02 0x33c015886f0192)) (q (w 0x2fc01f8a3b17a2 0x16745d8860d1a5a 0x40f98daf0cea 0x1a2c2ee80091386) (w 0x283c01783110c2e 0x2eec010898313b6 0xae00184fd13de 0xe4577809516f9))) (q (q (w 0xd633a865f0e22 0x28ec47287b90481 0x7741bc8d89006a 0x13f44f7802b11c2) (w 0xbc18886170012 0xc0108983141e 0xde43f5402b9776 0x28ec470834103ba)) (q (w 0xac6d78035002a 0xc4430b80090002 0x844c18a0f005e 0x30c412040159776) (w 0x362401a8a3b0682 0x49447081dd06f2 0x185c4c1802f002a 0x2400180010042))))) (q (q (q (q (w 0xa00aca0f1776 0x2d3c0ff40219c2a 0x28f463f858904ee 0x241058503206a) (w 0xb2004c0150006 0x844708bbb08a6 0x36ba004c0150012 0x2eec00480030726)) (q (w 0xc6a48dae8007 0x4a001c0091776 0x2602181f705c6 0xa009c6b50005) (w 0xc0148cff0b1e 0x865b884dc802b 0x7bc46a8a9b131d 0x834030402b83ae))) (q (q (w 0xccc1a0898f1696 0x131c49287a11166 0x1be45c38c1f0ff2 0x2d2c03d402d893e) (w 0x3634459802f931e 0x75c0f181ef11aa 0x25ca016c6f9005a 0x1ad44f8802d0626)) (q (w 0xd65f5802d93da 0x3254311888511b9 0xa438d8a9b0d6e 0xe636c896a806f) (w 0x7b40f78037132e 0xa45f581d703c6 0xc27d8015005a 0x260201bc0130002)))) (q (q (q (w 0xc4c4c0403d877e 0x2a6c46f803d807a 0x285c72487e90ee2 0xdc2dc871b0d6e) (w 0x13ec000802d0026 0x2ada01bc0150006 0x2792020ca4f05fa 0x10607280410d6e)) (q (w 0x7bc46a8d8d005d 0x1ad44f8804103ae 0xdc79080e513da 0x1be400184fb0002) (w 0xd8c030402f802a 0x76c0e8884b10ea 0x1c3c37481cb0c66 0x7ac2ce8230806f))) (q (q (w 0xdc441827116b6 0xde0e580290e1e 0x2a8c5db87f50005 0x127c00085b10ff2) (w 0x22143fa40439132 0x15240218037113a 0x138401788931132 0x5400185010052)) (q (w 0x234c1c48970805f 0x3a8459783330012 0x3944ee8bcf131a 0xc4c4b84009939e) (w 0x263438d88890012 0x4c4ee8009979e 0x40178889139e 0x5600a800309f6)))))))) (q (w 0xf3c26e8afd1611 0x1ad450882f5005f 0x278c5048a0d0fa2 0xa4000801513a6) (w 0x56001850109f6 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,118205553811509),(1,136353871233077),(2,12953264180),(3,77077101390495557019115572),(4,23295492577812746169388362686858960286835494264857),(5,5172628524015820398903995317010484),(6,17114497145),(7,9445881516150925041857),(8,594280135008082811167705833496),(9,139102650302517),(10,72543556032189621676736565),(11,99135754595091017147949124),(13,136905304703031),(14,140200686117036),(15,126454038192152),(16,257519336601517054287587475464),(17,17114521721),(18,1139547060267655288),(19,123709488275657),(20,2040039),(21,633902377068169901506300223513),(22,23295459114445281868306034066978605189617833680916),(23,309519165776233375328738287636),(24,16710942774),(25,136904297742360),(26,190836401065535749065163070692281443267941556577050644),(28,12885745728),(29,127555161342088),(30,693318961681497400101587640345),(31,12483674284),(32,338956464530724014105336014180904228560917),(34,84627500849881825581146119),(36,126455515504777),(37,9150553418602596343928),(40,103915527053364),(42,16711688345),(43,1044961570743156872),(44,1148550411634532545),(50,1148550409083945012),(52,136905372664001),(54,51179983926258062829336967718071869465),(55,14227923028),(58,84931650928313030515466272),(62,9408623198495705374772),(63,16643981415),(64,631422266376491898638158921885),(67,13490069641),(68,13490135177),(69,1148544910317838481),(70,16712016073),(75,77076068372827429485453364),(78,108312969576589),(79,1148536666664984708),(82,636364051456599902217600827444),(86,1148524018523152436),(88,1153045212618539165),(89,126458064961591),(90,34156139369260889183625233),(93,4219248806174810695723536633364614),(94,631422266376370301448219918388),(97,9445881507352281227316),(102,842259452048605331),(119,84122639949876),(121,86321663205428),(124,86321931657268),(129,86321663090740),(143,136905304825968),(148,6457081089159628685448),(151,564561111289226873199542313024),(153,72543851211628244825677876),(156,77380661330763833635692744),(157,227806659411078104409348145160),(162,140754200223945),(163,1121514518138265747),(168,17047691318),(173,7674624744820420255880),(180,136902083575872),(183,8215247431306696700396243467370527),(185,67705454271614328515248181),(189,132506654728328),(197,16712081641),(205,65968618546274667738542343942266044420),(209,41209232301602419438904131539012427832),(215,1040449722094067847),(218,557121078272726585324201902213),(219,1445708812404367385),(223,48060594296453870786855057),(226,77077212143019243320066193),(234,16913473660),(240,9150287705672744706081),(266,8215069165220513699564082417418244),(273,9150553418602596302968),(275,6510915955380102107651694827659289),(276,77380661330765482903134408),(281,131951194415241),(282,15503581351),(291,136903425777748),(295,103364361756724),(296,15503515783),(297,139654688473160),(298,136902150586440),(303,127555161342116),(306,127555161325704),(309,16108011632),(310,8032775134194596046447699812532256),(311,5172564142671518223296825515942008),(313,314474552304843221314440699936),(314,77380661416342122563035337),(315,84122438541365),(324,75264524646607519407145044),(327,37782510891631169438613533),(336,31133566511757490439618580),(337,77078356133924826183819417),(338,11437233557518913232918),(344,12987070831176628543513),(346,9150296712871999447073),(347,116556286443604),(349,1116958682648092697),(358,136904230830164),(360,136904298790984),(363,123709689569425),(364,139654688079896),(368,1148550409084174511),(369,12953460909),(371,1085495065156059188),(373,1148554808607121567),(374,12953460881),(375,16174817457),(376,16174686353),(377,9445818439364976550033),(389,103365100077108),(423,1157562001888428096),(429,106115556941876),(434,1121464484452958272),(452,309514329408669447832150990873),(453,11363577191111229612061),(457,9408920468510463303833),(470,140203907358895),(471,16711843924),(478,11806208971389683359769),(482,67),(484,77078319199900433626169534),(485,38824794912303859213349429914801790344666483859524),(491,58491711151697928791387780509860093977),(494,17047691319),(498,1878056575655550996),(500,1026937276964839556),(505,1878069770600488980),(530,123709756268701),(540,139654084739184),(543,8560257634635324358809),(545,37782510914143669815861273),(553,1148550411634614487),(558,12987016787981905403921),(565,13134568225872584286281),(567,8296317647994327530687072294838290),(572,15638257865),(581,9798992004),(595,277323052425788736680382013444),(599,2292174755704676234238833057022001),(615,139653413011480),(632,136896043286552),(648,1967621538213623217330177058218004),(661,11363757335096324431892),(666,2535563671855448907461402672087084),(685,8302007697010741805108),(699,76166496054799190748373046),(703,2555846082063747991168796903096350),(704,9298199461219823001693),(706,16711147622),(719,869299194304897169),(720,140204444623064),(732,623994323171292798251346698293),(737,1032479775533247784055673954340),(742,309519165776233375327597371445),(745,13134590746619634556964),(765,10268844169),(772,16711122998),(774,16175128751),(777,14631420108),(779,16175145191),(782,16175145161),(784,96718234826097957221376017),(827,11074052148),(836,11611185204),(838,871579306204706810774376120345),(839,139653413601376),(847,1044945627421900945),(850,12581422609389813669961),(852,125732454690528032190963780),(864,2072628),(866,1876020),(867,1744948),(914,37782068079683264107937804),(923,1884281),(931,8855464086055177527368),(937,968361341596360756),(941,968358592548855860),(942,1319590975911280644),(949,3449113),(951,3514649),(952,3547417),(967,37783101291044113199308873),(970,1783483730447679532),(972,1819512527466643500),(976,1878034033720860692),(981,15033172055),(983,3547447),(992,3547457),(997,3481929),(1000,8264825944947502260245),(1004,702645110458195989),(1017,9187455935386055524416),(1021,96718677547953526690521113),(1027,3449189),(1028,3481957),(1033,13134550210373489336356),(1038,3481969),(1059,136899398893592),(1084,11437274089914821238809),(1105,14362280022),(1114,1148544913673740489),(1122,9445881515600766492873),(1145,1878069770868924493),(1150,11806208971939372064785),(1152,11806208974138932191257),(1156,37782510824072227158482973),(1164,309519165702374330993159118865),(1166,3925101313739088702876491449669232917922283552),(1169,1117003217701371920),(1204,2039860),(1207,9371972920119111884869),(1220,96717644530288698296041501),(1240,96717644530288698296041503),(1254,1878069771674361916),(1302,1315079681447600149),(1315,2892057),(1324,3383607),(1326,3416445),(1329,37782916796577929578946591),(1332,1148536666664984729),(1334,4612194980716792684617),(1342,9150310206077084893214),(1345,1157565308677881920),(1347,37783101282028116576018457),(1356,1148550410560610463),(1357,1153061706769375391),(1361,3416405),(1363,1873550777474744352),(1364,34155881083312061513474077),(1367,3514721),(1368,2892097),(1370,17047617648),(1385,8322482228),(1391,262470492037476332793191841836),(1411,3514709),(1412,13134644792563942072388),(1421,72846562326919316090921136),(1426,1878069771674361948),(1429,623994323171112632275012427829),(1432,4612122898381125427225),(1445,9482747966750613733440),(1449,9445881520548568817864),(1456,138555176222816),(1469,37783101282031965672218649),(1472,229254349103172),(1477,8412616123095850721344),(1478,84628386370167902683971601),(1484,1531292598487195668),(1490,17047691348),(1491,37783101282034714451451936),(1511,4612122914324849532953),(1515,4612100396326712680473),(1520,3547445),(1521,1711436585461653596),(1532,15301861476),(1533,240188175608732309326825422865),(1539,1531292598890307652),(1559,139654889177191),(1593,2081016),(1609,2031743),(1631,2535581005434108737882547497992209),(1633,106389641527147772022104089),(1640,111225344855152483302383633),(1648,14647012062339038109700),(1656,12986944727088862855199),(1682,9150553421901131186296),(1693,84627943571735745849860101),(1700,1148550411634532553),(1702,96718677547955176494858271),(1703,99135754568056224505602065),(1711,2080889),(1718,12986944727637813633041),(1722,2109568691251464602314677927723016),(1724,1040453574143418569),(1749,139654889177143),(1765,96718677547953526489161745),(1769,107605171312670934074556420),(1771,12544240884268098854917),(1776,12986944728737324933137),(1790,309519165813126863475016474677),(1792,37782658519637950900740149),(1795,1878056576125411401),(1802,123709487833241),(1813,1148554810352271576),(1828,12544240884268099248148),(1842,4612194980717128228937),(1843,14647043593583743614985),(1863,2031830),(1883,93091900179186579986096153),(1909,12987070831176427577376),(1916,12987016787981436035104),(1962,12544348975607361216585),(1965,1711436585126060123),(1968,96718677764131257546375213),(1996,14020088505352482988085),(2004,84626873552489231146950663),(2019,9150287705672744869909),(2022,9408961005855583166665),(2044,1884247),(2060,7969700589106596290696),(2070,139653413339200),(2073,12987016787981905371153),(2091,9150666049822886010953),(2111,136354877866039),(2117,792310943992125014241544708113),(2125,70125999545369695016329352),(2131,84627500890423567606530065),(2139,9150485859658302169097),(2154,15053466460350761779266),(2157,33853833920188962826453008),(2158,15385147562959034818633),(2172,138553901154359),(2177,139652204650580),(2204,12987016787981905420305),(2205,106390084249001693230407705),(2207,122416283436329225825755142)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2722931 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x289a01bc6d11439 0x10e00180290b0a 0x30bc7328bf91439 0x1ad45d28043156a) (w 0x16e2021c0030d6e 0x1adc00140478d72 0x2a8c26b802c809b 0xb624f85a70ff2)) (q (w 0x3944f8802b0081 0x1ae409c856f005a 0xc01480010e36 0xae0098043002a) (w 0xb62fc85ff1429 0x13e4d0812f131d 0xd4072804113e1 0xac35c804f03de))) (q (q (w 0x10c0018001009a 0x1dc401e402b8026 0x237c0728e490fd2 0x1c6c35c8a9b13da) (w 0xac35b8a17008e 0xc02180010026 0x13400888468057 0xc0158013113a)) (q (w 0x4412980028023 0x1ae400489ce8057 0x401586b513ba 0x2600880031112) (w 0x464f187d11c91 0x279a015c6b90005 0xba01aca1514da 0x1b444f98a1d01ca)))) (q (q (q (w 0x2d8401486b7006a 0x4c0148001099e 0x10e401580030012 0x278a01ac0030052) (w 0x1f44017403d97ae 0xbe50489e3140e 0xbc020c7190451 0x2832017c0290d6e)) (q (w 0xac01a802f0082 0xa4000801316c2 0x5600480150006 0xc00a82d113a5) (w 0x399450a40098012 0x25ca00aca2513ce 0x5436c89790aee 0x5635a86b70052))) (q (q (w 0x1ae400a801b1301 0x2d843c782cc802b 0x545048a0d140e 0x1adc01480010d6a) (w 0xf3c6fe40158006 0x6e01689e7142a 0x28744f9896f0b99 0x10e4816801b0da2)) (q (w 0x2d8435b80550052 0x10435c86b50b46 0x14240148001002a 0x406200ac0090006) (w 0xe2c29588b1019e 0x218435c89cf12e2 0x274c5f0881d19a2 0x3e640198841107a))))) (q (q (q (q (w 0x17c435a89dd0e8e 0x275c4ec898d13aa 0x435b8277002a 0x51c02a85090052) (w 0x2600481310006 0x2f84557806d0d19 0x279c5f18841107e 0x22ec35b86b9142a)) (q (w 0x265c51283131662 0x1b64046802909e2 0x56014868f0d6a 0x1b4444f8b7b1439) (w 0x1adc0188c2f2206 0x5600a86b50d72 0x51200dc73b0289 0xa400a902d0e66))) (q (q (w 0xa436a8a26802b 0x27ca016c6d90006 0x6a017ca3f179e 0x2400a83990026) (w 0x426a009c0010006 0x6e43983cd010e 0x1ad42d18bd716c1 0x1062038032806b)) (q (w 0x6a01ac035048d 0x28743dc85cd0c42 0x27cc07286b70f42 0x10418e8035144e) (w 0x9c35a8b610682 0x400a80130b46 0xc04685050052 0x47c00140138012)))) (q (q (q (w 0x512009c0131472 0x2a0c0a240159696 0x9d436c834e8037 0x512013c6f90b3a) (w 0xe2446740358e36 0x220c4c98313004e 0x1be401580150036 0x2400980351f9a)) (q (w 0x2f3c05940278006 0x1ae435a802921f2 0xac01e8a108057 0x7c35c86b51f9a) (w 0x4c00080270052 0x265200fc0030012 0x1ae435b801516f6 0xd437c801b1106))) (q (q (w 0x1ae403789e6802b 0x6e3048029179e 0x182400d8bd70599 0x7c00a88811f9a) (w 0xc00480130002 0x283435c8b2a802b 0x1ad401a8015133a 0xc00480131f9a)) (q (w 0x101c019873a8027 0x1ad40a280550262 0x8ac02b843e802b 0x22458485d3079a) (w 0xe4278401b8c7e 0x75200fc0550262 0x1b644bc40278d6a 0xde44d8402b942a)))))) (q (q (q (q (q (w 0x6c4bd88dd0622 0x210441d87c1100e 0xd04015863f1f32 0x202441e8f988057) (w 0x2824503801b0c7e 0x7c013826b0056 0x23400a8fcd14d2 0x4c28280290d6e)) (q (w 0x2600180010012 0xa4009c6b51449 0x8ac3e583ca802b 0xf3c72482a10fca) (w 0x227c4f9801b81ca 0x1ae401b85f50da2 0x1a2c17782550e62 0xb4018896b0316))) (q (q (w 0x400180090d6e 0x27c42fa801a803f 0x1adc35a889d1436 0x5a438b818b05de) (w 0x1ae43458365002a 0xf3c0728510802b 0x28544f388dd0626 0x236a00dc02909e2)) (q (w 0x9e44889e50886 0xae12f804904c9 0x11bc33d90d50995 0xa6c25086ab0d66) (w 0xbcc7aa801d1096 0x20458380170772 0x36440587c7112a 0x204c70380e50fb2)))) (q (q (q (w 0xf3c015822b0542 0x6c01385f5075e 0x168c38b8029078a 0x95417780150d72) (w 0xbac1d686b70d16 0x8ac15040158316 0x25e44b9802b01ca 0xeb400a888112f6)) (q (w 0xa417782550d6e 0x560c586b90d16 0x994247805b0041 0x216c31e82f10d66) (w 0x1f2c4048d4f08d6 0x392415087e50456 0x1adc4ca8b8b0bea 0x220c4cb898f01ca))) (q (q (w 0x1ae40148015131a 0xaa00ac7170316 0xeb400885f50d4a 0x14045038a0913c6) (w 0xbbc03482550d6e 0x62c35c868b0052 0x1fcc1148992802f 0x7c38b8015002e)) (q (w 0xc014800109c2 0x2f3c00940158012 0x2612009c02913ce 0x4a00bc97302e6) (w 0x1ae435a802f0da2 0x2f5c0c582888027 0x1ae435a8b610037 0xc00082d90026))))) (q (q (q (q (w 0x2892009c0150012 0x5a013c9e7179e 0x1ad401385a30db2 0xc00a86b90052) (w 0xb638b8b52804f 0x1fa45f08eb712ed 0x278c50389d30022 0x1ae435a8b61005a)) (q (w 0x5400080270d6e 0x4600180090026 0x224435a8e011139 0x1ae444588890d6e) (w 0xc00080150022 0x2f3c13989f28023 0x1ad46d581ef063a 0x1ad42d186b9002e))) (q (q (w 0x2d8435c801a8027 0x400f86b50026 0xa426780030012 0x18942828e2b0006) (w 0x600480030022 0x14242d083dd02a1 0x600180090002 0x291c6f040039d1e)) (q (w 0x7b47d44009971a 0x4e171801c8023 0x5651d8025133d 0xa47fc80011145) (w 0x12b430940018006 0x5e36780008007 0x5c4c386c90001 0x6e0118e8e802f)))) (q (q (q (w 0x600086dd002e 0x5e4fa80231425 0x27ca001c4b90005 0xbbc58d401f801a) (w 0x9600086c68047 0x30a013c0010d89 0x2b7a014c0010e42 0x1d46a68a59054a)) (q (w 0x89c67883a50ece 0xc5c08a837907ae 0x3bac2d5913b08da 0x2a8c5cc402d83de) (w 0xc60008968805f 0xce18b82271201 0x3ba01ac0010615 0x436040378002))) (q (q (w 0xf60008ad28073 0x1d4a020c00100a1 0x403240438002 0x126000875a808f) (w 0x374a026c00100f9 0x4052404f8002 0x14e00080f280a3 0xd6a02ac00101f1)) (q (w 0x408140578002 0x16000800480b7 0x2a02ec0010ced 0x4344400b8002) (w 0x186000824e80bf 0x2b2032c0010ab5 0x405e40678002 0x1ae00082e680d3))))))) (q (q (q (q (q (q (w 0x25a036c0011459 0x4099406f8002 0x6000800680e3 0x97a003c05b0915) (w 0xbbc011802b057a 0x7e00f89ee8047 0x56200bc017141d 0x15410580650096)) (q (w 0x4a4026404b8a06 0x8cc16b826f02b6 0x6d40e2405b83f2 0x16c0ad8d25009a) (w 0x10c2c4823305ae 0xf0202dc42503f2 0x15c10880b10026 0x1eac00b40138e42))) (q (q (w 0x49402181be80cb 0x7740f888e110de 0x17c01f404380aa 0xdc0248035065e) (w 0x1a01bc0610916 0xc4649400780a6 0x14018899e8093 0xf3c09d40059136)) (q (w 0x4c44f78fc70a8a 0xc8c15d4053917e 0x1fc2ee873680e7 0xcdc1b883a080eb) (w 0x301c2e48f5a80ef 0x23cc52e8aa30afe 0xddc84540798092 0x44ec24b807880f7)))) (q (q (q (w 0x443b888030b56 0x2a8c6eb913f19c2 0x1ec3ca87990a72 0x1e66e581ef00ee) (w 0x34ec10a8ce10021 0x1e643ca80790ed2 0x7bc6e5807700f6 0x6423684a68023)) (q (w 0xac42d58287015e 0x1da43fc87fb0286 0xfcc39281b70346 0xd140988fc703c2) (w 0x12400f88bf0a8a 0x22c0ad804c8033 0x357a001c0870006 0x33401f401b8036))) (q (q (w 0x88c245805f0c1a 0x28f40058061006a 0x12444d80551402 0x17ec6b6886e8017) (w 0x1045c0817b0ff2 0xadc2c083cf0016 0x35244ed8a19004a 0x114c03280391136)) (q (w 0x1d45118a3d1402 0xda005c0270092 0xfc1e482510656 0xbc40bd806b0076) (w 0x16ac437856f0bf6 0xf3c5c087f91ada 0x7a42a08025056e 0xe451d800b117e))))) (q (q (q (q (w 0x114c6a4806513b6 0x288c50c83990c2e 0x226c5008a3d00ea 0x2a9a005c0270092) (w 0x10c51d858121ba 0x28d424f8a190072 0x2c1c989db056e 0x28f450080751446)) (q (w 0xd601380491136 0xadc01a8aa9117d 0x276c51a8a19004a 0x280403a8a230726) (w 0x6c005889b147a 0x32fa01ac049004e 0x21bc1bc81cf068a 0x1c44708a3b0a8a))) (q (q (w 0x385415182b7117e 0x5c012804b0b12 0x226c0058a35006a 0x288c4c18a3d1432) (w 0x12400d8a0100ea 0x372c48e400b804e 0x1efc40188fd00ee 0x15cc2bd876f0ee2)) (q (w 0x4540f78009214e 0x29740cd826c8013 0x1fe416487c10ee2 0xa3c06d80d11006) (w 0x7bc2508bfb1ada 0xddc86d40358a82 0xd144c48077074e 0x1ebc15290da806f)))) (q (q (q (w 0xcdc1a18803077a 0xcc01682270012 0x1bc2774009822a 0x23842ce809f0792) (w 0x35244ed851f0012 0x260c51583c50732 0x28ec34580730262 0x942c0800b056e)) (q (w 0x288c01c8453002e 0x6c51e8a0100ea 0xa1c01b40098092 0x6dc01a8725074e) (w 0x22fc00c8fc7068a 0x28ec01282b70012 0x114c00b803903de 0x260c51583c50d16))) (q (q (w 0x280451e80751446 0x2c03981310036 0x6c01e40098092 0x3be447987f8805b) (w 0x1dc25783bc8067 0x2c943dc403583de 0x298c2b9857b006a 0x2d201ac5390c7e)) (q (w 0x4629c863f0022 0xc0d780070001 0x40cc55880108003 0xd4470800110de) (w 0xf1401685390066 0x288c4c18a191456 0xadc0398a01147a 0x2451a81ef00ea)))))) (q (q (q (q (q (w 0x12400580250036 0x2e9c01e4001804e 0x28640f7800113b6 0xadc0048a350016) (w 0x9c03a801b004a 0xb2c29a8a6c8003 0xf9406a8e668007 0xc24986a91aea)) (q (w 0xef47b082cb0f2a 0x4541e7863f00ee 0x1143ae400386f2 0xd0c07180d500da) (w 0xf942e1876b10f2 0x1ee43dd8a59139a 0x238415a80030f6e 0x415c48c886f00b6))) (q (q (w 0xe445a8a3b13b6 0x9415b8001002e 0x28f450c8a2b078a 0x280403a8a231306) (w 0x28d400580730262 0x124013801b0012 0x276c6bc80188003 0x20fc2ce8aaf1986)) (q (w 0x150448486f511c2 0xd1450c863f147a 0xe0248027117e 0x944ed8a87056d) (w 0xb40018017116a 0x2451a8001117e 0x2864500800b00e6 0x6c5118983147a)))) (q (q (q (w 0x1b6c013804900ea 0x6018801b1306 0xe0248025003d 0x72003c051076d) (w 0xee4015800980be 0x16430e806905c2 0x344cf82ef0e3e 0x4639800309a2)) (q (w 0x14e45928a188017 0x34507802d146a 0x9c639800309a2 0x304049801c8023) (w 0x123c176820d0b3e 0x44e42d8886f1246 0x23840eb80110ff2 0x144cf806700ae))) (q (q (w 0xb451a85390002 0xc268800d141e 0x2ec1f4401198e6 0x17404e8251046a) (w 0x11e434f803b0856 0x344cf82ed07ea 0x4639800309a2 0x123c0d0907f004e)) (q (w 0x1174491886f0562 0x4c47e3802f0ff2 0xb400080050a72 0x134400688bf141e) (w 0x1a00bcc730006 0x23841c88a9b0402 0x21bc49182ed002e 0x1fe4158845d091e))))) (q (q (q (q (w 0x447e388bf005e 0xb429c800b146a 0x283c4c1899f0262 0x31cc268800d000a) (w 0x353a003c0030002 0xbcc5c0886f0f8e 0x28641e78a0f00ae 0x5bc3c4400b804e)) (q (w 0x2a8c40487f9009e 0x14c72480630fca 0x17d408a800b1f8e 0x72c51188e10a72) (w 0x1c7c02c8a991476 0x270c5158039008e 0x14507899f0262 0x3450c83cf0002))) (q (q (w 0x9c0018c7309a2 0x28d4732803c8017 0x286400389db0016 0x13440068a0f1306) (w 0x3a3c013800318e6 0x8c00483b8800f 0xbbc30e84c100d2 0x267c0038721001e)) (q (w 0x400184d1001a 0x42dc029400998e6 0x29f408a800913b6 0x168c4c18a19008e) (w 0xa443781df002a 0x1c00988bf000a 0x13440068001133e 0x260138c730006)))) (q (q (w 0x244cf87211189 0xc268800d000e 0x2e747800118e6 0xf3c82b84a30041) (w 0x28d400589db216e 0x3f1c45f85450012 0xa400a801310de 0x140988a19000e)) (q (w 0xc268800d133e 0xc4013800118e6 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h44 h58 h59 h64 h91 h92 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2722931 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3763,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z811,Z4130,Z811,Z811⟩,Z1813,Z2661⟩,⟨⟨Z183,(R Z3924 u91 91),Z183,Z183⟩,Z1076,(R u101 Z1988 101),Z2850⟩,⟨⟨Z501,Z3995,Z501,Z501⟩,(R (R Z1311 u25 25) u58 58),Z2255,Z3247⟩,⟨⟨Z678,(R Z4061 u91 91),Z678,Z678⟩,Z1563,Z2409,Z3460⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3831,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z830,Z4150,Z830,Z830⟩,Z1856,Z2688⟩,⟨⟨Z331,Z3940,Z331,Z331⟩,(R u85 Z1112 85),Z2029,Z2891⟩,⟨⟨Z542,Z4012,Z542,Z542⟩,Z1410,Z2276,Z3300⟩,⟨⟨Z724,Z4077,Z724,Z724⟩,(R Z1629 u64 64),Z2432,Z3564⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3879,(R u1 Z99 1),(R u1 Z99 1)⟩,Z926,(R u101 Z1895 101),Z2765⟩,⟨⟨Z405,Z3959,Z405,Z405⟩,(R u85 Z1170 85),Z2054,(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨(R Z590 u44 44),(R Z4028 u20 20),(R Z590 u44 44),(R Z590 u44 44)⟩,Z1513,Z2345,Z3318⟩,⟨⟨Z772,Z4096,Z772,Z772⟩,(R Z1658 u92 92),Z2485,Z3619⟩⟩,⟨⟨⟨Z152,Z3906,Z152,Z152⟩,(R Z1039 u92 92),(R u101 Z1938 101),Z2804⟩,⟨⟨Z473,Z3978,Z473,Z473⟩,Z1217,Z2170,(R u122 Z3090 122)⟩,⟨⟨Z618,Z4044,Z618,Z618⟩,Z1541,Z2374,Z3359⟩,⟨⟨Z789,Z4114,Z789,Z789⟩,Z1758,Z2630,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3780,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z815,Z4134,Z815,Z815⟩,Z1831,Z2675⟩,⟨⟨Z187,Z3928,Z187,Z187⟩,(R u21 Z1080 21),(R u101 Z1998 101),Z2856⟩,⟨⟨Z509,Z3999,Z509,Z509⟩,Z1331,Z2259,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z700,Z4065,Z700,Z700⟩,Z1582,Z2414,Z3495⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3860,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4155,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1866,Z2692⟩,⟨⟨Z344,Z3944,Z344,Z344⟩,(R u21 Z1132 21),Z2042,Z2906⟩,⟨⟨Z551,Z4016,Z551,Z551⟩,(R u21 Z1461 21),(R u101 Z2311 101),Z3304⟩,⟨⟨Z747,Z4081,Z747,Z747⟩,Z1635,(R Z2457 u44 44),Z3570⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3886,(R u65 Z117 65),(R u65 Z117 65)⟩,Z936,Z1905,Z2770⟩,⟨⟨(R u65 Z437 65),(R Z3963 u20 20),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1190,Z2058,(R u59 (R u57 Z3000 57) 59)⟩,⟨⟨Z595,(R Z4032 u20 20),Z595,Z595⟩,Z1518,Z2354,Z3323⟩,⟨⟨Z776,Z4100,Z776,Z776⟩,(R u101 (R u65 Z1692 65) 101),Z2553,Z3654⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3910,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u21 Z1046 21),Z1958,Z2813⟩,⟨⟨Z478,(R Z3982 u20 20),Z478,Z478⟩,Z1222,Z2205,Z3158⟩,⟨⟨(R Z644 u5 5),Z4049,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1548,Z2379,Z3433⟩,⟨⟨Z793,Z4118,Z793,Z793⟩,Z1763,(R (R Z2644 u113 113) u123 123),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3816,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z819,Z4139,Z819,Z819⟩,(R Z1843 u44 44),Z2679⟩,⟨⟨Z285,Z3932,Z285,Z285⟩,(R u85 Z1104 85),Z2016,Z2871⟩,⟨⟨Z515,Z4003,Z515,Z515⟩,Z1395,Z2263,Z3292⟩,⟨⟨Z707,Z4069,Z707,Z707⟩,Z1589,Z2418,Z3517⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3864,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z904 u20 20),Z4159,(R Z904 u20 20),(R Z904 u20 20)⟩,Z1870,Z2696⟩,⟨⟨Z372,Z3949,Z372,Z372⟩,(R u21 Z1145 21),Z2046,Z2910⟩,⟨⟨Z565,(R Z4020 u20 20),Z565,Z565⟩,(R (R Z1496 u89 89) u125 125),Z2330,Z3308⟩,⟨⟨Z753,Z4085,Z753,Z753⟩,Z1646,(R (R Z2461 u44 44) u64 64),Z3602⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3898,(R u65 Z127 65),(R u65 Z127 65)⟩,Z972,(R u37 Z1910 37),Z2791⟩,⟨⟨Z460,Z3968,Z460,Z460⟩,Z1197,Z2117,(R u59 (R u57 Z3010 57) 59)⟩,⟨⟨Z604,Z4036,Z604,Z604⟩,Z1529,Z2362,Z3331⟩,⟨⟨Z781,Z4104,Z781,Z781⟩,Z1729,(R (R Z2562 u49 49) u58 58),Z3663⟩⟩,⟨⟨⟨Z175,Z3916,Z175,Z175⟩,(R u85 Z1060 85),(R u37 Z1962 37),Z2829⟩,⟨⟨Z489,(R Z3986 u91 91),Z489,Z489⟩,Z1227,(R (R Z2220 u105 105) u123 123),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z650,(R Z4053 u91 91),Z650,Z650⟩,Z1554,Z2385,Z3439⟩,⟨⟨Z797,Z4122,Z797,Z797⟩,Z1796,Z2648,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3827,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z823,Z4145,Z823,Z823⟩,Z1850,Z2683⟩,⟨⟨Z291,Z3936,Z291,Z291⟩,(R u85 Z1108 85),Z2022,(R Z2883 u64 64)⟩,⟨⟨Z520,Z4008,Z520,Z520⟩,Z1401,Z2267,Z3296⟩,⟨⟨Z720,Z4073,Z720,Z720⟩,Z1606,Z2425,Z3524⟩⟩,⟨⟨⟨Z88,Z3875,Z88,Z88⟩,⟨Z922,Z4164,Z922,Z922⟩,(R u101 Z1889 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z401,Z3953,Z401,Z401⟩,(R u85 Z1166 85),Z2050,(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z586,(R Z4024 u20 20),Z586,Z586⟩,Z1506,Z2341,Z3312⟩,⟨⟨Z764,Z4089,Z764,Z764⟩,(R Z1654 u92 92),Z2481,Z3615⟩⟩,⟨⟨⟨Z139,(R Z3902 u91 91),Z139,Z139⟩,Z1021,(R u101 Z1934 101),Z2799⟩,⟨⟨Z469,Z3972,Z469,Z469⟩,Z1213,(R (R (R Z2141 u41 41) u44 44) u58 58),(R u59 (R u57 Z3014 57) 59)⟩,⟨⟨(R Z614 u92 92),Z4040,(R Z614 u92 92),(R Z614 u92 92)⟩,Z1537,Z2369,Z3339⟩,⟨⟨Z785,Z4110,Z785,Z785⟩,Z1753,(R Z2567 u58 58),Z3670⟩⟩,⟨⟨⟨Z179,Z3920,Z179,Z179⟩,(R u85 Z1066 85),(R u37 Z1974 37),Z2839⟩,⟨⟨Z497,Z3991,Z497,Z497⟩,Z1299,Z2251,Z3211⟩,⟨⟨(R Z666 u69 69),(R Z4057 u91 91),(R Z666 u69 69),(R Z666 u69 69)⟩,Z1559,Z2390,Z3449⟩,⟨⟨Z807,Z4126,Z807,Z807⟩,Z1801,Z2653,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3764,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z812,Z4131,Z812,Z812⟩,Z1814,Z2664⟩,⟨⟨Z184,Z3925,Z184,Z184⟩,(R u21 Z1077 21),(R u101 Z1995 101),Z2852⟩,⟨⟨Z502,Z3996,Z502,Z502⟩,(R (R Z1312 u25 25) u58 58),Z2256,Z3257⟩,⟨⟨Z694,(R Z4062 u91 91),Z694,Z694⟩,Z1565,Z2411,Z3467⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3832,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4151,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1857,Z2689⟩,⟨⟨Z334,Z3941,Z334,Z334⟩,Z1128,Z2030,Z2892⟩,⟨⟨Z543,Z4013,Z543,Z543⟩,Z1413,(R u37 Z2278 37),Z3301⟩,⟨⟨Z736,Z4078,Z736,Z736⟩,(R Z1630 u64 64),Z2435,Z3566⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3880,(R u1 Z100 1),(R u1 Z100 1)⟩,Z927,(R u101 Z1896 101),Z2766⟩,⟨⟨Z406,Z3960,Z406,Z406⟩,(R u85 Z1171 85),Z2055,(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨(R Z591 u44 44),(R Z4029 u20 20),(R Z591 u44 44),(R Z591 u44 44)⟩,Z1515,Z2346,Z3319⟩,⟨⟨Z773,Z4097,Z773,Z773⟩,Z1659,Z2486,Z3620⟩⟩,⟨⟨⟨Z156,Z3907,Z156,Z156⟩,(R Z1040 u92 92),(R u101 Z1939 101),Z2806⟩,⟨⟨Z474,Z3979,Z474,Z474⟩,Z1219,(R (R Z2192 u41 41) u44 44),(R u122 Z3092 122)⟩,⟨⟨Z621,Z4046,Z621,Z621⟩,Z1542,Z2375,Z3380⟩,⟨⟨Z790,Z4115,Z790,Z790⟩,Z1759,Z2639,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3782,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z816,Z4136,Z816,Z816⟩,(R Z1839 u44 44),Z2676⟩,⟨⟨Z247,Z3929,Z247,Z247⟩,(R u21 Z1081 21),(R u101 Z2000 101),Z2859⟩,⟨⟨Z510,Z4000,Z510,Z510⟩,(R (R Z1335 u89 89) u92 92),Z2260,(R Z3262 u123 123)⟩,⟨⟨Z702,Z4066,Z702,Z702⟩,Z1583,Z2415,Z3496⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3861,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z883,Z4156,Z883,Z883⟩,Z1867,Z2693⟩,⟨⟨(R Z352 u69 69),(R Z3945 u91 91),(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1133 21),Z2043,Z2907⟩,⟨⟨Z556,(R Z4017 u20 20),Z556,Z556⟩,(R u85 Z1475 85),(R u101 Z2317 101),Z3305⟩,⟨⟨Z748,Z4082,Z748,Z748⟩,Z1636,(R (R Z2458 u44 44) u64 64),Z3572⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3895,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z959 u20 20),(R u37 Z1906 37),Z2771⟩,⟨⟨(R u65 Z443 65),Z3964,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1191,Z2059,(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨Z598,(R Z4033 u20 20),Z598,Z598⟩,Z1519,Z2356,Z3325⟩,⟨⟨Z777,Z4101,Z777,Z777⟩,(R u101 (R u65 Z1698 65) 101),Z2554,Z3656⟩⟩,⟨⟨⟨Z172,Z3911,Z172,Z172⟩,(R u21 Z1050 21),(R u37 Z1959 37),Z2814⟩,⟨⟨Z479,Z3983,Z479,Z479⟩,Z1223,Z2214,Z3178⟩,⟨⟨Z645,(R Z4050 u91 91),Z645,Z645⟩,Z1550,Z2380,Z3434⟩,⟨⟨Z794,Z4119,Z794,Z794⟩,Z1765,(R Z2645 u123 123),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3820,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z820,Z4140,Z820,Z820⟩,(R Z1844 u44 44),Z2680⟩,⟨⟨Z287,Z3933,Z287,Z287⟩,(R u85 Z1105 85),Z2017,(R Z2880 u64 64)⟩,⟨⟨Z517,Z4004,Z517,Z517⟩,Z1397,Z2264,Z3293⟩,⟨⟨Z710,Z4070,Z710,Z710⟩,Z1595,Z2420,Z3519⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3866,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z906 u20 20),Z4161,(R Z906 u20 20),(R Z906 u20 20)⟩,(R u37 Z1873 37),Z2699⟩,⟨⟨Z391,Z3950,Z391,Z391⟩,(R u85 Z1156 85),Z2047,Z2911⟩,⟨⟨Z577,(R Z4021 u20 20),Z577,Z577⟩,Z1500,Z2332,Z3309⟩,⟨⟨Z756,Z4086,Z756,Z756⟩,Z1647,Z2469,Z3610⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3899,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z983 u91 91),(R u37 Z1913 37),Z2793⟩,⟨⟨Z462,Z3969,Z462,Z462⟩,Z1202,Z2135,(R u59 (R u57 Z3011 57) 59)⟩,⟨⟨Z609,Z4037,Z609,Z609⟩,Z1530,Z2365,Z3333⟩,⟨⟨Z782,Z4105,Z782,Z782⟩,Z1732,(R (R Z2563 u49 49) u58 58),Z3665⟩⟩,⟨⟨⟨Z176,Z3917,Z176,Z176⟩,(R u85 Z1061 85),(R u37 Z1969 37),Z2832⟩,⟨⟨Z491,Z3987,Z491,Z491⟩,Z1228,(R Z2221 u123 123),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z651,(R Z4054 u91 91),Z651,Z651⟩,Z1556,Z2386,Z3445⟩,⟨⟨Z804,Z4123,Z804,Z804⟩,Z1797,Z2649,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3828,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z824,Z4146,Z824,Z824⟩,Z1851,Z2685⟩,⟨⟨Z293,Z3937,Z293,Z293⟩,(R u85 Z1109 85),Z2025,(R Z2884 u64 64)⟩,⟨⟨Z522,Z4009,Z522,Z522⟩,Z1404,Z2268,Z3297⟩,⟨⟨Z721,Z4074,Z721,Z721⟩,Z1608,Z2426,Z3525⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3876,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z923,Z4165,Z923,Z923⟩,(R u101 Z1890 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z402,Z3954,Z402,Z402⟩,(R u85 Z1167 85),Z2051,(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨(R Z587 u44 44),(R Z4025 u20 20),(R Z587 u44 44),(R Z587 u44 44)⟩,Z1507,Z2342,Z3314⟩,⟨⟨Z766,Z4090,Z766,Z766⟩,(R Z1655 u92 92),Z2482,Z3616⟩⟩,⟨⟨⟨Z141,Z3903,Z141,Z141⟩,Z1027,(R u101 Z1935 101),Z2801⟩,⟨⟨Z470,Z3973,Z470,Z470⟩,Z1214,(R (R Z2142 u41 41) u58 58),(R u59 (R u57 Z3015 57) 59)⟩,⟨⟨(R Z615 u92 92),Z4041,(R Z615 u92 92),(R Z615 u92 92)⟩,Z1538,Z2370,Z3341⟩,⟨⟨Z786,Z4111,Z786,Z786⟩,Z1754,(R Z2590 u113 113),Z3689⟩⟩,⟨⟨⟨Z180,Z3921,Z180,Z180⟩,(R u85 Z1068 85),(R u101 Z1985 101),Z2840⟩,⟨⟨Z498,Z3992,Z498,Z498⟩,Z1300,Z2252,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R Z668 u69 69),(R Z4058 u91 91),(R Z668 u69 69),(R Z668 u69 69)⟩,Z1560,Z2391,Z3454⟩,⟨⟨Z808,Z4127,Z808,Z808⟩,Z1808,Z2655,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3776,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z813,Z4132,Z813,Z813⟩,Z1817,(R Z2669 u20 20)⟩,⟨⟨Z185,Z3926,Z185,Z185⟩,(R u21 Z1078 21),(R u101 Z1996 101),Z2854⟩,⟨⟨Z503,Z3997,Z503,Z503⟩,(R (R Z1313 u25 25) u58 58),Z2257,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z697,(R Z4063 u91 91),Z697,Z697⟩,Z1570,Z2412,Z3488⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3854,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4152,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1862,Z2690⟩,⟨⟨Z335,Z3942,Z335,Z335⟩,(R u21 Z1130 21),Z2031,Z2893⟩,⟨⟨Z545,Z4014,Z545,Z545⟩,(R u21 Z1449 21),(R u37 Z2291 37),Z3302⟩,⟨⟨Z745,Z4079,Z745,Z745⟩,(R Z1631 u64 64),Z2437,Z3568⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3881,(R u1 Z102 1),(R u1 Z102 1)⟩,Z932,(R u101 Z1898 101),Z2767⟩,⟨⟨(R u1 Z417 1),Z3961,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1180,Z2056,(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z592,(R Z4030 u20 20),Z592,Z592⟩,Z1516,Z2348,Z3321⟩,⟨⟨Z774,Z4098,Z774,Z774⟩,(R u37 (R u1 Z1666 1) 37),Z2487,Z3644⟩⟩,⟨⟨⟨Z159,Z3908,Z159,Z159⟩,(R Z1041 u92 92),(R u101 Z1941 101),Z2811⟩,⟨⟨Z475,Z3980,Z475,Z475⟩,Z1220,Z2201,Z3095⟩,⟨⟨Z622,Z4047,Z622,Z622⟩,Z1543,Z2376,Z3427⟩,⟨⟨Z791,Z4116,Z791,Z791⟩,Z1760,(R (R Z2641 u113 113) u123 123),Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3783,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z817,Z4137,Z817,Z817⟩,(R Z1840 u44 44),Z2677⟩,⟨⟨(R Z270 u5 5),Z3930,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1083 21),Z2009,Z2862⟩,⟨⟨Z512,Z4001,Z512,Z512⟩,(R u59 Z1360 59),Z2261,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z703,Z4067,Z703,Z703⟩,Z1587,Z2416,Z3500⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3862,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z901,Z4157,Z901,Z901⟩,Z1868,Z2694⟩,⟨⟨Z353,Z3946,Z353,Z353⟩,(R u21 Z1141 21),Z2044,Z2908⟩,⟨⟨(R Z559 u91 91),(R (R Z4018 u20 20) u91 91),(R Z559 u91 91),(R Z559 u91 91)⟩,(R u85 Z1481 85),(R (R Z2325 u105 105) u125 125),Z3306⟩,⟨⟨Z749,Z4083,Z749,Z749⟩,Z1641,(R Z2459 u64 64),Z3574⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3896,(R u65 Z125 65),(R u65 Z125 65)⟩,Z968,(R u37 Z1907 37),Z2778⟩,⟨⟨(R (R Z455 u89 89) u105 105),(R Z3965 u91 91),(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,Z1192,Z2060,(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨Z600,(R Z4034 u91 91),Z600,Z600⟩,Z1524,Z2358,Z3327⟩,⟨⟨Z778,Z4102,Z778,Z778⟩,Z1712,Z2557,Z3658⟩⟩,⟨⟨⟨Z173,Z3914,Z173,Z173⟩,(R u21 Z1052 21),(R u37 Z1960 37),Z2815⟩,⟨⟨Z486,Z3984,Z486,Z486⟩,Z1225,(R (R Z2217 u105 105) u123 123),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z647,(R Z4051 u91 91),Z647,Z647⟩,Z1551,Z2381,Z3436⟩,⟨⟨Z795,Z4120,Z795,Z795⟩,Z1771,(R (R Z2646 u113 113) u123 123),Z3742⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3823,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z821,Z4141,Z821,Z821⟩,Z1845,Z2681⟩,⟨⟨Z288,Z3934,Z288,Z288⟩,(R u85 Z1106 85),Z2019,(R Z2881 u64 64)⟩,⟨⟨Z518,Z4006,Z518,Z518⟩,Z1398,Z2265,Z3294⟩,⟨⟨Z718,Z4071,Z718,Z718⟩,Z1599,Z2421,Z3521⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3868,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z920,Z4162,Z920,Z920⟩,(R u37 Z1879 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z398,Z3951,Z398,Z398⟩,(R u85 Z1157 85),Z2048,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z579,(R Z4022 u20 20),Z579,Z579⟩,Z1501,Z2335,Z3310⟩,⟨⟨Z761,Z4087,Z761,Z761⟩,Z1648,Z2471,Z3613⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3900 u20 20),(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z988 u91 91),(R u101 Z1932 101),Z2794⟩,⟨⟨Z463,Z3970,Z463,Z463⟩,(R Z1203 u20 20),(R (R (R Z2138 u41 41) u44 44) u58 58),(R u59 (R u57 Z3012 57) 59)⟩,⟨⟨(R Z612 u92 92),Z4038,(R Z612 u92 92),(R Z612 u92 92)⟩,Z1532,Z2366,Z3335⟩,⟨⟨Z783,Z4106,Z783,Z783⟩,Z1749,(R (R Z2565 u49 49) u58 58),Z3666⟩⟩,⟨⟨⟨Z177,Z3918,Z177,Z177⟩,(R u85 Z1062 85),(R u37 Z1970 37),Z2837⟩,⟨⟨Z492,Z3988,Z492,Z492⟩,Z1232,(R (R Z2222 u105 105) u123 123),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z654,(R Z4055 u91 91),Z654,Z654⟩,Z1557,Z2388,Z3446⟩,⟨⟨Z805,Z4124,Z805,Z805⟩,Z1799,Z2650,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3829,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z825,Z4147,Z825,Z825⟩,Z1853,Z2686⟩,⟨⟨(R Z298 u69 69),Z3938,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1110 85),Z2026,(R Z2885 u64 64)⟩,⟨⟨Z538,Z4010,Z538,Z538⟩,Z1406,Z2269,Z3298⟩,⟨⟨Z722,Z4075,Z722,Z722⟩,Z1627,Z2427,Z3545⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3877,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z924,Z4166,Z924,Z924⟩,(R u101 Z1891 101),Z2753⟩,⟨⟨Z403,Z3957,Z403,Z403⟩,(R u85 Z1168 85),Z2052,(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨(R Z588 u44 44),(R Z4026 u20 20),(R Z588 u44 44),(R Z588 u44 44)⟩,Z1511,Z2343,Z3316⟩,⟨⟨Z767,Z4093,Z767,Z767⟩,Z1656,Z2483,Z3617⟩⟩,⟨⟨⟨Z146,Z3904,Z146,Z146⟩,(R Z1036 u92 92),(R u101 Z1936 101),Z2802⟩,⟨⟨Z471,Z3974,Z471,Z471⟩,Z1215,(R (R Z2143 u44 44) u58 58),Z3052⟩,⟨⟨(R Z616 u92 92),Z4042,(R Z616 u92 92),(R Z616 u92 92)⟩,Z1539,Z2371,Z3351⟩,⟨⟨Z787,Z4112,Z787,Z787⟩,Z1756,Z2594,Z3696⟩⟩,⟨⟨⟨Z181,(R Z3922 u20 20),Z181,Z181⟩,(R u85 Z1069 85),(R u101 Z1986 101),Z2841⟩,⟨⟨Z499,Z3993,Z499,Z499⟩,Z1305,Z2253,Z3245⟩,⟨⟨(R Z670 u69 69),(R Z4059 u91 91),(R Z670 u69 69),(R Z670 u69 69)⟩,Z1561,Z2392,Z3456⟩,⟨⟨Z809,Z4128,Z809,Z809⟩,Z1809,Z2658,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3778,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z814,Z4133,Z814,Z814⟩,Z1818,Z2674⟩,⟨⟨Z186,Z3927,Z186,Z186⟩,(R u21 Z1079 21),(R u101 Z1997 101),Z2855⟩,⟨⟨Z506,Z3998,Z506,Z506⟩,(R Z1314 u58 58),Z2258,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z698,(R Z4064 u91 91),Z698,Z698⟩,Z1579,Z2413,Z3491⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3859,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u85 (R u65 Z862 65) 85),Z4153,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1865,Z2691⟩,⟨⟨Z343,(R Z3943 u20 20),Z343,Z343⟩,(R u21 Z1131 21),Z2034,Z2895⟩,⟨⟨Z547,Z4015,Z547,Z547⟩,(R u21 Z1455 21),(R u101 Z2304 101),Z3303⟩,⟨⟨Z746,Z4080,Z746,Z746⟩,(R Z1632 u64 64),(R (R Z2456 u44 44) u64 64),Z3569⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3885,(R u65 Z116 65),(R u65 Z116 65)⟩,Z934,(R u101 (R Z1904 u69 69) 101),Z2768⟩,⟨⟨(R u65 Z434 65),Z3962,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1182,Z2057,(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z593,(R Z4031 u20 20),Z593,Z593⟩,Z1517,Z2353,Z3322⟩,⟨⟨Z775,Z4099,Z775,Z775⟩,(R u37 (R u1 Z1672 1) 37),Z2541,Z3653⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3909,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u21 Z1044 21),Z1957,Z2812⟩,⟨⟨Z476,(R Z3981 u20 20),Z476,Z476⟩,Z1221,Z2203,(R (R Z3103 u92 92) u123 123)⟩,⟨⟨(R Z643 u5 5),Z4048,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1546,Z2378,Z3432⟩,⟨⟨Z792,Z4117,Z792,Z792⟩,Z1761,(R (R Z2642 u113 113) u123 123),Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3800,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z818,Z4138,Z818,Z818⟩,(R Z1842 u44 44),Z2678⟩,⟨⟨Z284,Z3931,Z284,Z284⟩,(R u85 Z1103 85),Z2011,Z2865⟩,⟨⟨Z513,Z4002,Z513,Z513⟩,(R Z1362 u25 25),Z2262,Z3291⟩,⟨⟨Z705,Z4068,Z705,Z705⟩,Z1588,Z2417,Z3505⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3863,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z903,Z4158,Z903,Z903⟩,Z1869,Z2695⟩,⟨⟨Z365,Z3948,Z365,Z365⟩,(R u21 Z1144 21),Z2045,Z2909⟩,⟨⟨(R Z564 u91 91),(R Z4019 u20 20),(R Z564 u91 91),(R Z564 u91 91)⟩,(R u85 Z1487 85),Z2329,Z3307⟩,⟨⟨Z751,Z4084,Z751,Z751⟩,Z1642,(R (R Z2460 u44 44) u64 64),Z3579⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3897,(R u65 Z126 65),(R u65 Z126 65)⟩,Z969,(R u37 Z1909 37),Z2790⟩,⟨⟨Z459,Z3966,Z459,Z459⟩,Z1196,Z2061,(R u59 (R u57 Z3003 57) 59)⟩,⟨⟨Z602,Z4035,Z602,Z602⟩,Z1527,Z2359,Z3328⟩,⟨⟨Z780,Z4103,Z780,Z780⟩,Z1726,Z2560,Z3661⟩⟩,⟨⟨⟨Z174,Z3915,Z174,Z174⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1961 37),Z2816⟩,⟨⟨Z488,(R Z3985 u91 91),Z488,Z488⟩,Z1226,(R (R Z2219 u105 105) u123 123),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z648,(R Z4052 u91 91),Z648,Z648⟩,Z1553,Z2382,Z3437⟩,⟨⟨Z796,Z4121,Z796,Z796⟩,Z1791,Z2647,Z3745⟩⟩⟩,⟨⟨⟨⟨Z35,Z3825,Z35,Z35⟩,⟨Z822,Z4144,Z822,Z822⟩,Z1849,Z2682⟩,⟨⟨Z290,Z3935,Z290,Z290⟩,(R u85 Z1107 85),Z2020,Z2882⟩,⟨⟨Z519,Z4007,Z519,Z519⟩,Z1400,Z2266,Z3295⟩,⟨⟨Z719,Z4072,Z719,Z719⟩,(R Z1600 u91 91),Z2424,Z3522⟩⟩,⟨⟨⟨Z87,Z3874,Z87,Z87⟩,⟨Z921,Z4163,Z921,Z921⟩,(R u37 (R Z1888 u5 5) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z400,Z3952,Z400,Z400⟩,(R u85 Z1159 85),Z2049,(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z582,(R Z4023 u20 20),Z582,Z582⟩,Z1504,Z2340,Z3311⟩,⟨⟨Z762,Z4088,Z762,Z762⟩,(R Z1653 u92 92),Z2472,Z3614⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3901,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1018,(R u101 Z1933 101),Z2798⟩,⟨⟨Z465,Z3971,Z465,Z465⟩,(R Z1205 u20 20),(R (R (R Z2140 u41 41) u44 44) u58 58),(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨Z613,Z4039,Z613,Z613⟩,Z1536,Z2368,Z3337⟩,⟨⟨Z784,Z4107,Z784,Z784⟩,Z1751,(R (R Z2566 u49 49) u58 58),Z3668⟩⟩,⟨⟨⟨Z178,Z3919,Z178,Z178⟩,(R u85 Z1065 85),(R u37 Z1972 37),Z2838⟩,⟨⟨Z496,Z3990,Z496,Z496⟩,Z1288,Z2250,(R Z3208 u125 125)⟩,⟨⟨(R Z665 u69 69),(R Z4056 u91 91),(R Z665 u69 69),(R Z665 u69 69)⟩,Z1558,Z2389,Z3447⟩,⟨⟨Z806,Z4125,Z806,Z806⟩,Z1800,Z2652,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3830,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z828,Z4149,Z828,Z828⟩,Z1854,Z2687⟩,⟨⟨Z300,Z3939,Z300,Z300⟩,(R u85 Z1111 85),Z2028,Z2888⟩,⟨⟨Z539,Z4011,Z539,Z539⟩,Z1407,Z2275,Z3299⟩,⟨⟨Z723,Z4076,Z723,Z723⟩,(R Z1628 u64 64),Z2428,Z3546⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3878,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z925,Z4167,Z925,Z925⟩,(R u101 Z1894 101),Z2764⟩,⟨⟨Z404,Z3958,Z404,Z404⟩,(R u85 Z1169 85),Z2053,(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨(R Z589 u44 44),(R Z4027 u20 20),(R Z589 u44 44),(R Z589 u44 44)⟩,Z1512,Z2344,Z3317⟩,⟨⟨Z771,Z4095,Z771,Z771⟩,(R Z1657 u92 92),Z2484,Z3618⟩⟩,⟨⟨⟨Z150,Z3905,Z150,Z150⟩,(R Z1037 u92 92),(R u101 Z1937 101),Z2803⟩,⟨⟨Z472,Z3977,Z472,Z472⟩,Z1216,(R Z2165 u105 105),(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨⟨(R Z617 u92 92),Z4043,(R Z617 u92 92),(R Z617 u92 92)⟩,Z1540,Z2373,Z3352⟩,⟨⟨Z788,Z4113,Z788,Z788⟩,Z1757,Z2626,Z3707⟩⟩,⟨⟨⟨Z182,Z3923,Z182,Z182⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1987 101),Z2849⟩,⟨⟨Z500,Z3994,Z500,Z500⟩,(R (R Z1310 u25 25) u58 58),Z2254,Z3246⟩,⟨⟨Z671,(R Z4060 u91 91),Z671,Z671⟩,Z1562,Z2408,Z3458⟩,⟨⟨Z810,Z4129,Z810,Z810⟩,Z1811,Z2659,Z3762⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
